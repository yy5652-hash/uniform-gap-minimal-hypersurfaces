// Exhaustive interval certificate. All mathematical operations use integer endpoints.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <iomanip>
#include <limits>
#include <sstream>
#include <chrono>
#include <charconv>
#include <string_view>
#include <stdexcept>
#include <vector>
using I64 = std::int64_t;
// Endpoints are integers in units of 2^-22. box() bounds their magnitude by 2^31,
// so a product of endpoints fits in signed 64 bits. All divisors below are positive.
constexpr I64 scale = I64(1) << 22;
struct I {
    I64 lo, hi;
    I() : lo(0), hi(0) {}
    I(int k) : lo(scale*k), hi(scale*k) {}
    static I box(I64 low, I64 high) {
        if(low>high || low<=-(I64(1)<<31) || high>=(I64(1)<<31))
            throw std::runtime_error("invalid or oversized interval");
        I v; v.lo=low; v.hi=high; return v;
    }
};
I64 down(I64 n,I64 d) { return n/d-(n%d<0); }
I64 up(I64 n,I64 d) { return n/d+(n%d>0); }
I rat(int a,int b) { return I::box(down(a*scale,b),up(a*scale,b)); }
I operator+(I a,I b){return I::box(a.lo+b.lo,a.hi+b.hi);}
I operator-(I a,I b){return I::box(a.lo-b.hi,a.hi-b.lo);}
I operator*(I a,I b){
    I64 p=a.lo*b.lo,q=a.lo*b.hi,r=a.hi*b.lo,s=a.hi*b.hi;
    return I::box(down(std::min({p,q,r,s}),scale),up(std::max({p,q,r,s}),scale));
}
I operator/(I a,I b){
    if(b.lo<=0) throw std::runtime_error("nonpositive interval divisor");
    return I::box(down(a.lo*scale,a.lo<0?b.lo:b.hi),up(a.hi*scale,a.hi<0?b.hi:b.lo));
}
I sq(I a){
    I64 p=a.lo*a.lo,q=a.hi*a.hi;
    return I::box(a.lo<=0 && a.hi>=0?0:down(std::min(p,q),scale),up(std::max(p,q),scale));
}
I pos(I a){return I::box(std::max<I64>(0,a.lo),std::max<I64>(0,a.hi));}
I minI(I a,I b){return I::box(std::min(a.lo,b.lo),std::min(a.hi,b.hi));}
// sqrt supplies an initial guess only. The two integer loops certify its floor.
I root(I a){
    auto isqrt=[](I64 n){I64 j=static_cast<I64>(std::sqrt(static_cast<double>(n)));
        while(j*j>n)--j;
        while((j+1)*(j+1)<=n)++j;
        return j;};
    I64 low=std::max<I64>(0,a.lo)*scale, high=std::max<I64>(0,a.hi)*scale;
    I64 k=isqrt(high);
    return I::box(isqrt(low),k+(k*k<high));
}
bool tighten(I& a,I b){a.lo=std::max(a.lo,b.lo);a.hi=std::min(a.hi,b.hi);return a.lo<=a.hi;}
I interval(int a,int b){return I::box(a*scale,b*scale);}
using Box=std::array<I,4>; // m, p, h=m4, tau
const I k=rat(7,5), half=rat(1,2), threehalves=rat(3,2);
struct Choice { I L,alpha,beta,chi,J,eta,zeta,K{}, H{}; };
I t;
std::vector<Choice> choices, local_choices;
Choice best_choice;
bool local_search=false;
bool quick_menu=false;
bool tensor_metric=true,sharp_enabled=true,additional_filters=true,finite_trace=false;
int odd_branch=0;
I odd_cut,odd_share;
int finite_n=0;
int switch_depth=19,finite_strength=0,signed_max=0;
bool breadcrumb=false;
std::uint64_t medium_wins=0;
bool deep_moments=false;
// Contract affine moment matrices against dyadic vectors. Jacobi rotations choose
// directions only. Every update below follows from a fixed rational square.
using Moments = std::array<I,11>;
bool full_hankel(Moments& s, I neg, I plus) {
    for(int round=0;round<2;++round)for(int mode=0;mode<4;++mode){
        int n=mode==0?4:3;
        std::array<I,3> w{};
        int degree=0;
        if(mode==0)w[0]=1;
        if(mode==1){w[0]=neg;w[1]=1;degree=1;}
        if(mode==2){w[0]=plus;w[1]=-1;degree=1;}
        if(mode==3){w[0]=plus*neg;w[1]=plus-neg;w[2]=-1;degree=2;}
        for(int target=5;target<=2+2*(n-1)+degree;++target)for(int side:{-1,1}){
            double a[4][4]={},vec[4][4]={};
            double unit=std::max(.10, double(std::max(neg.hi,plus.hi))/scale);
            for(int i=0;i<n;++i){
                vec[i][i]=1;
                for(int j=0;j<n;++j)for(int l=0;l<=degree;++l){
                    int z=2+i+j+l;
                    double moment=z==target?double(side<0?s[z].lo:s[z].hi)/scale:
                        double(s[z].lo+s[z].hi)/(2*scale);
                    a[i][j]+=double(w[l].lo+w[l].hi)/(2*scale)*moment/std::pow(unit,i+j);
                }
            }
            for(int sweep=0;sweep<6;++sweep)for(int i=0;i<n;++i)for(int j=i+1;j<n;++j){
                if(std::abs(a[i][j])<1e-15)continue;
                double theta=.5*std::atan2(2*a[i][j],a[j][j]-a[i][i]);
                double c=std::cos(theta),v=std::sin(theta);
                for(int r=0;r<n;++r){
                    double u=a[r][i],b=a[r][j];a[r][i]=c*u-v*b;a[r][j]=v*u+c*b;
                    u=vec[r][i];b=vec[r][j];vec[r][i]=c*u-v*b;vec[r][j]=v*u+c*b;
                }
                for(int r=0;r<n;++r){
                    double u=a[i][r],b=a[j][r];a[i][r]=c*u-v*b;a[j][r]=v*u+c*b;
                }
            }
            int col=0;
            for(int j=1;j<n;++j)if(a[j][j]<a[col][col])col=j;
            double peak=0;
            for(int i=0;i<n;++i){vec[i][col]/=std::pow(unit,i);peak=std::max(peak,std::abs(vec[i][col]));}
            if(!(peak>0))continue;
            std::array<I,4> v{};
            for(int i=0;i<n;++i){
                I64 u=std::llround(8*4096*vec[i][col]/peak)*(scale/4096);v[i]=I::box(u,u);
            }
            // Accumulate v_i*v_j exactly in a larger integer type, then apply
            // the support coefficients without the generic interval size cap.
            std::array<__int128,9> low{},high{};
            for(int i=0;i<n;++i)for(int j=0;j<n;++j)for(int l=0;l<=degree;++l){
                __int128 c=(__int128)v[i].lo*v[j].lo;
                low[2+i+j+l]+=c*(c<0?w[l].hi:w[l].lo);
                high[2+i+j+l]+=c*(c<0?w[l].lo:w[l].hi);
            }
            __int128 rest=0;
            for(int j=2;j<=8;++j)if(j!=target){
                rest+=std::max({low[j]*s[j].lo,low[j]*s[j].hi,high[j]*s[j].lo,high[j]*s[j].hi});
            }
            // Intersect with each sign half-line for the remaining moment.
            I64 lo=s[target].lo,hi=s[target].hi;
            auto feasible=[&](I64 x){return rest+(x<0?low[target]:high[target])*x>=0;};
            if(!feasible(lo) && !feasible(hi))return false; // convex piecewise-linear upper
            if(!feasible(lo)){
                I64 left=lo,right=hi;while(right-left>1){I64 mid=left+(right-left)/2;if(feasible(mid))right=mid;else left=mid;}lo=left;
            }else if(!feasible(hi)){
                I64 left=lo,right=hi;while(right-left>1){I64 mid=left+(right-left)/2;if(feasible(mid))left=mid;else right=mid;}hi=right;
            }
            s[target]=I::box(lo,hi);
        }
    }
    return true;
}

struct Third {bool known=false; I x,A,B,C,P,N;};
struct Spectrum { I m,p,h,tau,R,rest,hrest,prest,v,w,W,cross,distinct_mass,phi_g,g_norm,phi2x; bool conditioned=false; I second, tail2,tail3,tail4,cap; I cross_g{},cost_g{},x_g2{},poscap{},negcap{}; Moments tail{}; Third third{}; };
// Compress the dimension coordinate to the hull of reciprocal integers in the box.
bool reciprocal_hull(I& tau){
    if(tau.hi==0)return true;
    I64 first=std::max<I64>(3,up(scale,tau.hi));
    if(tau.lo>0){
        I64 last=scale/tau.lo;
        if(last<first)return false;
        tau.lo=down(scale,last);
    }
    tau.hi=up(scale,first);
    return true;
}
// Given nonnegative numbers <= cap with total mass A, their squared sum
// is largest by filling as many entries to cap as possible and one remainder.
I packed_square_upper(I A,I cap){
    I plain=minI(sq(A),cap*A);
    if(cap.hi<=0 || A.hi<=0)return plain;
    I64 K=A.hi/cap.hi,rem=A.hi%cap.hi;
    I c=I::box(cap.hi,cap.hi),r=I::box(rem,rem);
    // Nondecreasing in true A and true cap, so their upper endpoints suffice.
    I64 upper=up(K*c.hi*c.hi+r.hi*r.hi,scale);
    plain.hi=std::min(plain.hi,upper);plain.lo=std::min(plain.lo,plain.hi);
    return plain;
}
// Localizing two-by-two Gram matrices on the unweighted counting measure.
bool bounded_tail(int q,I first,I A,I& B,I& C,I P,I N){
    if(!additional_filters)return true;
    if(!tighten(C,I::box(0,std::max<I64>(0,packed_square_upper(pos(A),sq(I::box(0,std::max(P.hi,N.hi)))).hi))))return false;
    if(q<=0)return true;
    for(int sign:{-1,1}){
        I edge=sign>0?N:P,mass=q*edge+sign*first,nu=edge*first+sign*A;
        if(mass.hi<0)return false;
        if(mass.hi>0){
            I64 lower=down(sq(nu).lo*scale,mass.hi)-(edge*A).hi;
            if(sign>0)B.lo=std::max(B.lo,lower);else B.hi=std::min(B.hi,-lower);
            if(B.lo>B.hi)return false;
        }
    }
    I sum=P+N,diff=P-N,prod=P*N;
    I mass=q*prod+diff*first-A,nu=prod*first+diff*A-B;
    if(mass.hi<0)return false;
    I upper=prod*A+diff*B;
    if(mass.hi>0)upper.hi-=down(sq(nu).lo*scale,mass.hi);
    C.hi=std::min(C.hi,upper.hi);
    // For z_i=(x_i+N)/(P+N), sum z_i(1-z_i) >= frac(s)(1-frac(s)).
    if(sum.lo>scale/32){
        I frac=(first+q*N)/sum;
        I64 h=down(frac.lo,scale);
        if(h>=0 && frac.hi<=(h+1)*scale){
            I a=I::box(frac.lo-h*scale,frac.lo-h*scale),b=I::box(frac.hi-h*scale,frac.hi-h*scale);
            if((sq(sum)*minI(a*(1-a),b*(1-b))).lo>mass.hi)return false;
        }
    }
    return C.lo<=C.hi;
}

// Gram matrix of the centered tail columns x,x^2, scaled by 1-count_removed*tau.
bool residual_covariance(I tau,int removed,I sum,I A,I B,I C){
    I mass=1-removed*tau;
    I aa=mass*A-tau*sq(sum),bb=mass*C-tau*sq(A),ab=mass*B-tau*sum*A;
    return aa.hi>=0 && bb.hi>=0 && sq(ab).lo<=(pos(aa)*pos(bb)).hi;
}
// H=(s_{2+i+j})_{0<=i,j<=2} is PSD. Eliminate its first entry.
bool hankel3(I A,I B,I C,I& fifth,I& sixth){
    I V=A*C-sq(B), U=A*sixth-sq(C);
    if(V.hi<0 || U.hi<0)return false;
    I D=A*fifth-B*C;
    if(sq(D).lo>(pos(V)*pos(U)).hi)return false;
    if(A.lo>scale/128){
        I radius=root(pos(V)*pos(U));
        if(!tighten(fifth,(B*C+I::box(-radius.hi,radius.hi))/A))return false;
        I lower=sq(C);
        if(V.hi>0){
            I64 gain=down(sq(A*fifth-B*C).lo*scale,V.hi);
            lower=lower+I::box(gain,gain);
        }
        sixth.lo=std::max(sixth.lo,down(lower.lo*scale,A.hi));
    }
    return sixth.lo<=sixth.hi;
}
bool prepare(Box b,Spectrum& s){
    auto [m,p,h,tau]=b; I R=sq(m), rest=1-R;
    if(!tighten(p,I::box(-m.hi,m.hi)) || !tighten(h,I::box(0,R.hi)))return false;
    I hrest=h-sq(R), prest=p-m*R;
    if(!residual_covariance(tau,1,0-m,rest,prest,hrest))return false;
    if(!tighten(hrest,I::box(0,std::min(sq(rest).hi,(R*rest).hi))))return false;
    if(sq(prest).lo>(rest*hrest).hi || (2*rest*hrest-sq(prest)).lo>(rest*sq(rest)).hi)return false;
    // Residual of x^2 after orthogonal projection onto 1 and x.
    I v=h-sq(p)-tau;
    if(!tighten(v,I::box(0,half.hi)) || (R+tau).lo>scale || (2*h-sq(p)).lo>scale)return false;
    I f=R-p*m-tau;
    if(sq(f).lo>(v*(1-tau-R)).hi)return false;
    I r2=minI(R,minI(rest,root(hrest)));
    // W=sum x_i^2 phi_i^2. Split off the largest coordinate and bound the rest.
    I head=sq(f);
    I W=minI(v*half,R*head+r2*pos(v-head));
    // Tail Hankel bounds on its fifth moment and on the norm of the gradient row.
    I w=root(r2), fifth_range=w*hrest;
    I fifth=I::box(-fifth_range.hi,fifth_range.hi);
    if(rest.lo>scale/100){
        I variance=pos(rest*hrest-sq(prest))*pos(hrest*(rest*r2-hrest));
        I radius=root(variance);
        if(!tighten(fifth,(prest*hrest+I::box(-radius.hi,radius.hi))/rest))return false;
    }
    // Localize the tail measure sum x_i^2 delta_{x_i} to [-w,w].
    for(int sign : {-1,1}){
        I mass=w*rest+sign*prest;
        I first=w*prest+sign*hrest;
        if(mass.hi<0)return false;
        if(mass.hi>0){
            I64 corr=down(sq(first).lo*scale,mass.hi);
            I64 lower=corr-(w*hrest).hi;
            if(sign>0)fifth.lo=std::max(fifth.lo,lower);
            else fifth.hi=std::min(fifth.hi,-lower);
            if(fifth.lo>fifth.hi)return false;
        }
    }
    I sixth=I::box(0,(r2*hrest).hi);
    I localmass=r2*rest-hrest, localfirst=r2*prest-fifth;
    if(localmass.hi<0)return false;
    if(localmass.hi>0)
        sixth.hi-=down(sq(localfirst).lo*scale,localmass.hi);
    if(hrest.lo>0)sixth.lo=std::max(sixth.lo,down(sq(fifth).lo*scale,hrest.hi));
    if(sixth.lo>sixth.hi)return false;
    I m5=m*sq(R)+fifth, m6=R*sq(R)+sixth;
    I cross=2*(m5-p*(h+tau))/3;
    I cs=2*root(h*W)/3;
    if(!tighten(cross,I::box(-cs.hi,cs.hi)))return false;
    W=minI(W,pos(m6-2*p*m5+(sq(p)-2*tau)*h+2*tau*sq(p)+sq(tau)));
    I phi_g=threehalves*cross-k*p*v;
    I g_norm=pos(m6-2*k*p*m5+sq(k*p)*h-tau*sq((1-k)*p)-sq(h-k*sq(p)));
    I phi2x=m5-2*p*h+p*sq(p);
    s={m,p,h,tau,R,rest,hrest,prest,v,w,W,cross,minI(1,R+root(2*hrest)),phi_g,g_norm,phi2x,false,{},{},{},{},{}};
    return true;
}
// Localize an individual residual value, discarding an entire upper slab only
// when the complement at its distinct index has impossible moments.
I signed_cap(const Spectrum& s,I b,I A,I B,I C,I cap,int sign){
    I64 low=0,high=cap.hi;
    for(int j=0;j<7 && high-low>1;++j){
        I64 mid=(low+high)/2;
        I x=sign*I::box(mid,high),r=sq(x);
        I a=A-r,c=C-sq(r),v=B-x*r;
        bool impossible=a.hi<0 || c.hi<0 || c.lo>sq(a).hi ||
            sq(v).lo>(pos(a)*pos(c)).hi ||
            (2*a*c-sq(v)).lo>(a*sq(a)).hi ||
            !residual_covariance(s.tau,3,0-s.m-b-x,a,v,c);
        if(impossible)high=mid;else low=mid;
    }
    return I::box(high,high);
}
// PSD of the four tail columns 1,x,x^2,x^3, after centering the last three.
bool centered_hankel(I tau,I first,I A,I B,I C,I& fifth,I& sixth){
    I J=1-2*tau;
    I aa=J*A-tau*sq(first),ab=J*B-tau*first*A,ac=J*C-tau*first*B;
    I bb=J*C-tau*sq(A),bc=J*fifth-tau*A*B,cc=J*sixth-tau*sq(B);
    I V=aa*bb-sq(ab),U=aa*cc-sq(ac);
    if(aa.hi<0 || bb.hi<0 || cc.hi<0 || V.hi<0 || U.hi<0 ||
       sq(aa*bc-ab*ac).lo>(pos(V)*pos(U)).hi)return false;
    if(aa.lo>scale/128){
        I radius=root(pos(V)*pos(U));
        if(!tighten(fifth,((ab*ac+I::box(-radius.hi,radius.hi))/aa+tau*A*B)/J))return false;
        bc=J*fifth-tau*A*B;
        I lower=sq(ac);
        if(V.hi>0){
            I64 gain=down(sq(aa*bc-ab*ac).lo*scale,V.hi);
            lower=lower+I::box(gain,gain);
        }
        I64 u=down(lower.lo*scale,aa.hi);
        sixth.lo=std::max(sixth.lo,((I::box(u,u)+tau*sq(B))/J).lo);
    }
    return fifth.lo<=fifth.hi && sixth.lo<=sixth.hi;
}
// Bound AC-B^2 on the same five-coordinate box, respecting the shared
// occurrences of each named atom. Fix a boundary only after proving
// the derivative sign throughout the box. Sums use true spectral inputs.
I tail_minor(I m,I b,I p,I h){
    I A=1-sq(m)-sq(b),B=p-m*sq(m)-b*sq(b),C=h-sq(sq(m))-sq(sq(b));
    auto edge=[](I v,I d){
        if(d.lo>=0)return I::box(v.hi,v.hi);
        if(d.hi<=0)return I::box(v.lo,v.lo);
        return v;
    };
    I mm=edge(m,0-2*m*(C-3*m*B+2*sq(m)*A));
    I bb=edge(b,0-2*b*(C-3*b*B+2*sq(b)*A));
    p=edge(p,0-2*B);h=edge(h,A);
    return (1-sq(mm)-sq(bb))*(h-sq(sq(mm))-sq(sq(bb)))-sq(p-mm*sq(mm)-bb*sq(bb));
}
bool corner_test=true;
// Condition on the signed atom of second largest magnitude, at a different index.
bool centered_tail(int,I,I,I&,I&);
bool condition(Spectrum& s,I b){
    I r=sq(b), A=s.rest-r, B=s.prest-b*r, C=s.hrest-sq(r);
    if(!tighten(A,interval(0,1)) || !tighten(C,I::box(0,minI(sq(A),r*A).hi)))return false;
    if(corner_test && tail_minor(s.m,b,s.p,s.h).hi<0)return false;
    if(!bounded_tail(finite_n?finite_n-2:0,0-s.m-b,A,B,C,root(r),root(r)))return false;
    if(!residual_covariance(s.tau,2,0-s.m-b,A,B,C))return false;
    if(sq(B).lo>(A*C).hi || (2*A*C-sq(B)).lo>(A*sq(A)).hi)return false;
    I cap2=minI(r,minI(A,root(C))), cap=root(cap2);
    s.poscap=signed_cap(s,b,A,B,C,cap,1);
    s.negcap=signed_cap(s,b,A,B,C,cap,-1);
    if(!bounded_tail(finite_n?finite_n-2:0,0-s.m-b,A,B,C,s.poscap,s.negcap))return false;
    if(finite_n>=4){
        I mu=(0-s.m-b)/(finite_n-2);
        I spread=root(pos((A-(s.m+b)*(s.m+b)/(finite_n-2))*rat(finite_n-3,finite_n-2)));
        I64 P=std::max<I64>(0,(mu+spread).hi),N=std::max<I64>(0,(spread-mu).hi);
        s.poscap=minI(s.poscap,I::box(P,P));s.negcap=minI(s.negcap,I::box(N,N));
    }
    cap=I::box(std::max(s.poscap.hi,s.negcap.hi),std::max(s.poscap.hi,s.negcap.hi));
    cap2=sq(cap);
    I f=b*b-s.p*b-s.tau, fm=s.R-s.p*s.m-s.tau;
    I left=pos(s.v-sq(fm)-sq(f));
    if(s.v.hi<(sq(fm)+sq(f)).lo)return false;
    s.W=minI(s.W,s.R*sq(fm)+r*sq(f)+cap2*left);
    I span=cap*C, fifth=I::box(-span.hi,span.hi);
    for(int sign:{-1,1}){
        I edge=sign>0?s.negcap:s.poscap;
        I mu=edge*A+sign*B, nu=edge*B+sign*C;
        if(mu.hi<0)return false;
        if(mu.hi>0){
            I64 low=down(sq(nu).lo*scale,mu.hi)-(edge*C).hi;
            if(sign>0)fifth.lo=std::max(fifth.lo,low);else fifth.hi=std::min(fifth.hi,-low);
            if(fifth.lo>fifth.hi)return false;
        }
    }
    I product=s.poscap*s.negcap, diff=s.poscap-s.negcap;
    I mass=product*A+diff*B-C,edge6=product*C+diff*fifth;
    if(mass.hi<0 || edge6.hi<0)return false;
    I sixth=I::box(0,std::min((cap2*C).hi,edge6.hi));
    if(mass.hi>0)sixth.hi=std::min(sixth.hi,edge6.hi-down(sq(product*B+diff*C-fifth).lo*scale,mass.hi));
    if(sixth.hi<0 || !hankel3(A,B,C,fifth,sixth) ||
       !centered_hankel(s.tau,0-s.m-b,A,B,C,fifth,sixth))return false;
    I m5=s.m*sq(s.R)+b*sq(r)+fifth, m6=s.R*sq(s.R)+r*sq(r)+sixth;
    I p=s.p,h=s.h,tau=s.tau;
    if(!tighten(s.cross,2*(m5-p*(h+tau))/3))return false;
    s.W=minI(s.W,pos(m6-2*p*m5+(sq(p)-2*tau)*h+2*tau*sq(p)+sq(tau)));
    s.phi_g=threehalves*s.cross-k*p*s.v;
    s.g_norm=minI(s.g_norm,pos(m6-2*k*p*m5+sq(k*p)*h-tau*sq((1-k)*p)-sq(h-k*sq(p))));
    if(!tighten(s.phi2x,m5-2*p*h+p*sq(p)))return false;
    // g=x^3-kp*x^2-(h-kp^2)x-tau*(1-k)p is orthogonal to 1,x.
    I tail7=I::box(-(s.negcap*sixth).hi,(s.poscap*sixth).hi);
    for(int sign:{-1,1}){
        I edge=sign>0?s.negcap:s.poscap;
        I mass4=edge*C+sign*fifth;
        if(mass4.hi<0)return false;
        if(mass4.hi>0){
            I64 low=down(sq(edge*fifth+sign*sixth).lo*scale,mass4.hi)-(edge*sixth).hi;
            if(sign>0)tail7.lo=std::max(tail7.lo,low);else tail7.hi=std::min(tail7.hi,-low);
        }
    }
    if(tail7.lo>tail7.hi)return false;
    I m7=s.m*s.R*sq(s.R)+b*r*sq(r)+tail7;
    I local8=product*sixth+diff*tail7, mass4=product*C+diff*fifth-sixth;
    if(mass4.hi<0)return false;
    I64 hi8=std::min(local8.hi,(cap2*sixth).hi);
    if(mass4.hi>0)hi8=std::min(hi8,local8.hi-down(sq(product*fifth+diff*sixth-tail7).lo*scale,mass4.hi));
    if(hi8<0)return false;
    I tail8=I::box(0,hi8);
    if(!hankel3(C,fifth,sixth,tail7,tail8))return false;
    s.tail={I(),0-s.m-b,A,B,C,fifth,sixth,tail7,tail8};
    if(deep_moments){
        if(!full_hankel(s.tail,s.negcap,s.poscap))return false;
        fifth=s.tail[5];sixth=s.tail[6];tail7=s.tail[7];tail8=s.tail[8];
        m5=s.m*sq(s.R)+b*sq(r)+fifth;m6=s.R*sq(s.R)+r*sq(r)+sixth;
        m7=s.m*s.R*sq(s.R)+b*r*sq(r)+tail7;
        if(!tighten(s.cross,2*(m5-p*(h+tau))/3))return false;
        s.W=minI(s.W,pos(m6-2*p*m5+(sq(p)-2*tau)*h+2*tau*sq(p)+sq(tau)));
        s.phi_g=threehalves*s.cross-k*p*s.v;
        s.g_norm=minI(s.g_norm,pos(m6-2*k*p*m5+sq(k*p)*h-tau*sq((1-k)*p)-sq(h-k*sq(p))));
        if(!tighten(s.phi2x,m5-2*p*h+p*sq(p)))return false;
    }
    I m8=sq(sq(s.R))+sq(sq(r))+tail8;
    I kp=k*p, slope=h-k*sq(p), bias=tau*(1-k)*p;
    I g2=s.phi_g, g3=s.g_norm+kp*g2;
    I g4=m7-kp*m6-slope*m5-bias*h, g5=m8-kp*m7-slope*m6-bias*m5;
    s.cost_g=g5-kp*g4-slope*g3-bias*g2;
    if(!tighten(s.cost_g,I::box(0,(s.R*s.g_norm).hi)))return false;
    s.cross_g=g4-p*g3-tau*g2;
    I cs=root(s.W*s.cost_g);
    if(!tighten(s.cross_g,I::box(-cs.hi,cs.hi)))return false;
    s.x_g2=g4-kp*g3-slope*g2;
    cs=root(s.g_norm*s.cost_g);
    if(!tighten(s.x_g2,I::box(-cs.hi,cs.hi)))return false;
    s.conditioned=true;s.second=b;s.tail2=A;s.tail3=B;s.tail4=C;s.cap=cap;
    s.distinct_mass=minI(s.distinct_mass,s.R+r+cap2);
    return true;
}
struct Slice {I V,base,weight,r,x,small,ratio;};
// For a non-head coordinate remove both distinguished atoms from moments 2,3,4.
bool slice(const Spectrum& s,I x,bool head,Slice& out,bool second=false){
    I r=sq(x),f=r-s.p*x-s.tau;
    if(!head){
        I rem=s.rest-r,hrem=s.hrest-sq(r),prem=s.prest-x*r;
        if(finite_n && !centered_tail(finite_n-2,0-s.m-x,rem,prem,hrem))return false;
        if(rem.hi<0 || hrem.hi<0 || hrem.lo>sq(rem).hi || sq(prem).lo>(pos(rem)*pos(hrem)).hi)return false;
        I count=1-2*s.tau,sum=0-x-s.m;
        I aa=count*rem-s.tau*sq(sum), bb=count*hrem-s.tau*sq(rem);
        if(aa.hi<0 || bb.hi<0 || sq(count*prem-s.tau*sum*rem).lo>(pos(aa)*pos(bb)).hi)return false;
        if((2*rem*hrem-sq(prem)).lo>(rem*sq(rem)).hi)return false;
    }
    if(s.conditioned && !head && !second){
        I A=s.tail2-r, B=s.tail3-x*r, C=s.tail4-sq(r);
        if(finite_n>=4 && !centered_tail(finite_n-3,0-s.m-s.second-x,A,B,C))return false;
        if(A.hi<0 || C.hi<0 || C.lo>minI(sq(A),sq(s.cap)*A).hi ||
           sq(B).lo>(pos(A)*pos(C)).hi || (2*A*C-sq(B)).lo>(A*sq(A)).hi)return false;
    }
    if(sq(f).lo>(s.v*(1-s.tau-r)).hi)return false;
    I den=1+2*s.tau+2*r;
    // Schur complement (5), followed by the polynomial test (6).
    I V=s.v+2*sq(f)/den, small=V;
    I divisor=sq((k*s.p-s.m)*s.rest-s.prest);
    if(divisor.lo>0) {
        I numerator=sq(s.m+s.w)*s.rest*pos(s.rest*s.hrest-sq(s.prest))
                    +2*r*sq(x-s.m)*sq(s.rest*x-s.prest);
        if(numerator.hi*scale < V.hi*divisor.lo)
            small=minI(V,numerator/divisor);
    }
    if(!head){
        // Cubic vanishes at the two named atoms. Only their complement contributes.
        I rem=pos(s.rest-r), prem=s.prest-x*r, hrem=pos(s.hrest-sq(r));
        I cap=minI(s.w,root(minI(rem,root(hrem))));
        I dx=sq(k*s.p-s.m-x);
        if(dx.lo>0){
            I budget=minI(sq(s.m+cap)*pos(hrem-2*x*prem+r*rem),
                          sq(root(r)+cap)*pos(hrem-2*s.m*prem+s.R*rem));
            if(budget.hi*scale<small.hi*dx.lo)small=minI(small,budget/dx);
        }
    }
    if(s.conditioned){
        I b=s.second, divisor=sq(k*s.p-s.m-b);
        if(divisor.lo>0){
            I budget=minI(sq(s.m+s.cap)*pos(s.tail4-2*b*s.tail3+sq(b)*s.tail2),
                          sq(root(sq(b))+s.cap)*pos(s.tail4-2*s.m*s.tail3+s.R*s.tail2));
            if(!head && !second)budget=budget+2*r*sq(x-s.m)*sq(x-b);
            if(budget.hi*scale<small.hi*divisor.lo)small=minI(small,budget/divisor);
        }
    }
    if(s.third.known){
        const auto& a=s.third;
        std::array<I,3> atoms={s.m,s.second,a.x};
        I cap=I::box(0,std::max(a.P.hi,a.N.hi));
        for(int j=0;j<3;++j){
            I v=atoms[j],u=atoms[(j+1)%3],w=atoms[(j+2)%3],d=sq(k*s.p-v-u);
            if(d.lo<=0)continue;
            I rem=minI(sq(root(sq(v))+cap)*pos(a.C-2*u*a.B+sq(u)*a.A),
                       sq(root(sq(u))+cap)*pos(a.C-2*v*a.B+sq(v)*a.A));
            I top=rem+sq(w*(w-v)*(w-u))+2*sq(x*(x-v)*(x-u));
            if(top.hi*scale<small.hi*d.lo)small=minI(small,top/d);
        }
    }
    // Project away the zero gradient contraction as well.
    I g=x*r-k*s.p*r-s.tau*(1-k)*s.p-(s.h-k*sq(s.p))*x;
    I C=s.phi_g+2*f*g/den, B=s.g_norm+2*sq(g)/den;
    // A lower bound on C^2/B is enough. The separate upper endpoint avoids division by zero.
    if(B.hi>0 && sq(C).lo>0){
        I64 lower=down(sq(C).lo*scale,B.hi);
        if(lower>V.hi)return false;
        small=minI(small,pos(V-I::box(lower,lower)));
    }
    I ratio=1;
    if(V.lo>0 && small.hi<V.lo)ratio=I::box(0,up(small.hi*scale,V.lo));
    out={V,x+2*(k-1)*s.p-4*x*f/den,(1+2*s.tau)/den,r,x,small,ratio};
    return true;
}
// Enclose (sum of triple, sum of squares) for three distinct indices.
// In four dimensions the three trace constraints leave one row direction
// whenever one of their 3-by-3 minors is nonzero.
int small_n=0;
std::array<I,4> actual{},nullrow{};
I vd2;
bool rank_three=false,zero_small_row=false;
void build_small_row(){
    I p=0;
    for(int i=0;i<small_n;++i)p=p+actual[i]*sq(actual[i]);
    rank_three=false;zero_small_row=false;
    for(int i=0;i<small_n;++i)if(actual[i].hi-actual[i].lo>scale/8)return;
    I64 peak=0;
    if(small_n==3){
        I det=0-k*p;
        for(int i=0;i<3;++i)for(int j=0;j<i;++j)det=det*(actual[i]-actual[j]);
        zero_small_row=det.lo>0 || det.hi<0;
        for(int i=0;i<3;++i)nullrow[i]=actual[(i+1)%3]-actual[(i+2)%3];
    }else for(int i=0;i<4;++i){
        I v=(i%2?-1:1)*(0-actual[i]-k*p);
        for(int j=0;j<4;++j)for(int l=0;l<j;++l)
            if(i!=j && i!=l)v=v*(actual[j]-actual[l]);
        nullrow[i]=v;
    }
    for(int i=0;i<small_n;++i){
        I v=nullrow[i];peak=std::max({peak,-v.lo,v.hi});
        rank_three=rank_three || v.lo>0 || v.hi<0;
    }
    I vand=1;
    for(int j=0;j<small_n;++j)for(int l=0;l<j;++l)vand=vand*(actual[j]-actual[l]);
    while(peak>0 && peak<scale/2){peak*=2;vand=vand+vand;for(I& v:nullrow)v=v+v;}
    if(!tighten(vand,I::box(-peak,peak))){rank_three=false;return;}
    vd2=sq(vand);
}
bool exact_small_row(int l,I common,I chi,I beta,I ell,I strength,I64& row){
    if(!rank_three)return false;
    if(zero_small_row){row=-scale;return true;} // zero mass, this coordinate imposes no restriction
    I N=0,value=strength*vd2;
    for(int i=0;i<small_n;++i){
        I z=actual[i],X=actual[l],sum=2*z+X;
        I mass=(i==l?1:3)*sq(nullrow[i]);
        value=value+mass*(common+(chi*(2*sq(z)+sq(X))-beta*sq(sum)+2*ell*sum)/3);
        N=N+mass;
    }
    if(N.hi<=0 || value.hi>=0)return false;
    row=std::min(row,up(value.hi*scale,N.hi));return row<0;
}

struct Triple { I sum, squares, cubes; };
void pair_bins(std::vector<Triple>& out,I atom,I support,I mass,I cubic,I quartic,int remaining=-1,I first=0){
    const int bins=24;
    for(int i=0;i<bins;++i){
        I64 ran=2*support.hi;
        I u=I::box(-ran+2*ran*i/bins,-ran+2*ran*(i+1)/bins), usq=sq(u);
        I64 lo=(usq/2).lo, hi=minI(mass,root(2*quartic)).hi;
        if(lo>hi)continue;
        auto impossible=[&](I vv){
            I p3=u*(3*vv-usq)/2, p4=sq(vv)/2+usq*(vv-usq/2);
            I rest=mass-vv, f4=quartic-p4, f3=cubic-p3;
            if(remaining>=0 && !centered_tail(remaining,first-u,rest,f3,f4))return true;
            return f4.hi<0 || f4.lo>sq(rest).hi || sq(f3).lo>(pos(rest)*pos(f4)).hi ||
                (2*rest*f4-sq(f3)).lo>(rest*sq(rest)).hi;
        };
        if(impossible(I::box(lo,hi)))continue;
        I64 left=lo,right=hi;
        for(int it=0;it<5;++it){
            I64 mid=(left+right)/2;
            if(impossible(I::box(mid,hi)))right=mid;else left=mid;
        }
        I vv=I::box(lo,right);
        out.push_back({atom+u,sq(atom)+vv,atom*sq(atom)+u*(3*vv-usq)/2});
    }
}
std::vector<Triple> triple_bins(const Spectrum& s){
    std::vector<Triple> out;
    if(small_n && s.conditioned){
        for(int a=0;a<small_n;++a)for(int b=0;b<a;++b)for(int c=0;c<b;++c){
            I x=actual[a],y=actual[b],z=actual[c];
            out.push_back({x+y+z,sq(x)+sq(y)+sq(z),x*sq(x)+y*sq(y)+z*sq(z)});
        }
        return out;
    }
    if(!s.conditioned){
        I abs=3*s.w;
        I hi=minI(s.rest,root(3*s.hrest));
        out.push_back({I::box(-abs.hi,abs.hi),I::box(0,hi.hi),I::box(-(s.w*hi).hi,(s.w*hi).hi)});
        pair_bins(out,s.m,s.w,s.rest,s.prest,s.hrest);
        return out;
    }
    I both=s.m+s.second, base=s.R+sq(s.second);
    for(int i=0;i<32;++i){
        I64 lo=-s.negcap.hi,span=s.poscap.hi-lo;
        I x=I::box(lo+span*i/32,lo+span*(i+1)/32), r=sq(x);
        I A=s.tail2-r,B=s.tail3-x*r,C=s.tail4-sq(r);
        if(A.hi<0 || C.hi<0 || C.lo>sq(A).hi || sq(B).lo>(pos(A)*pos(C)).hi ||
           (2*A*C-sq(B)).lo>(A*sq(A)).hi)continue;
        if(finite_n && !centered_tail(finite_n-3,0-s.m-s.second-x,A,B,C))continue;
        out.push_back({both+x,base+r,s.m*s.R+s.second*sq(s.second)+x*r});
    }
    I three=3*s.cap;
    I hi=minI(s.tail2,root(3*s.tail4)), cube=s.cap*hi;
    if(finite_n==5)out.push_back({0-s.m-s.second,s.tail2,s.tail3});
    else if(!finite_n || finite_n>5)out.push_back({I::box(-three.hi,three.hi),I::box(0,hi.hi),I::box(-cube.hi,cube.hi)});
    if(!finite_n || finite_n>=4){
        int q=finite_n?finite_n-4:-1;
        pair_bins(out,s.m,s.cap,s.tail2,s.tail3,s.tail4,q,0-s.m-s.second);
        pair_bins(out,s.second,s.cap,s.tail2,s.tail3,s.tail4,q,0-s.m-s.second);
    }
    return out;
}
// Seek a weighted Cauchy-Schwarz witness for a repeated row.
// Floating-point numbers propose three coefficients only. All acceptance is integer.
double midpoint(I a){return (a.lo+a.hi)/(2.*scale);}
bool weighted_row(const Spectrum& s,const Slice& row,bool head,bool second,
                  I gamma,I beta,I xi,I D,I64& upper){
    if(gamma.lo<=scale/5000 || sq(xi).hi>2*scale || D.lo<=0 || D.hi>40*scale)return false;
    I atom[3]; int mult[3],count=0;
    atom[count]=s.m;mult[count++]=head?3:1;
    if(s.conditioned){atom[count]=s.second;mult[count++]=second?3:1;}
    if(!head && !second){atom[count]=row.x;mult[count++]=3;}
    I mass=s.conditioned?s.tail2:s.rest, first=s.conditioned?s.tail3:s.prest,
      next=s.conditioned?s.tail4:s.hrest;
    if(!head && !second){mass=pos(mass-row.r);first=first-row.x*row.r;next=pos(next-sq(row.r));}
    I firstz=first-xi*mass, nextz=pos(next-2*xi*first+sq(xi)*mass);
    I c=k*s.p-2*xi, four=4*beta;
    double mat[3][4]={};
    auto add=[&](const std::array<double,4>& u,const std::array<double,4>& v,double weight){
        for(int i=0;i<3;++i)for(int j=0;j<4;++j)mat[i][j]+=weight*u[i]*v[j];
    };
    double vm=midpoint(mass),vf=midpoint(firstz),vs=midpoint(nextz);
    double g=midpoint(gamma),f=midpoint(four),h=midpoint(c);
    // Coordinates are (A,C,theta,1), with B=1-A*c.
    for(int i=0;i<count;++i){
        double x=midpoint(atom[i]),z=x-midpoint(xi);
        std::array<double,4> u={z*(z-h),1,0,z};
        add(u,u,mult[i]*x*x/(g+f*z*z));
    }
    std::array<double,4> C={0,1,0,0}, negtheta={0,0,-1,0},
                         W={-h,0,1,1}, A={1,0,0,0};
    add(C,C,vm/g);add(C,negtheta,vf/g);add(negtheta,C,vf/g);add(negtheta,negtheta,vs/g);
    add(W,W,vm/f);add(W,A,vf/f);add(A,W,vf/f);add(A,A,vs/f);
    for(int i=0;i<3;++i){
        mat[i][i]+=1e-8;
        for(int j=0;j<i;++j){
            double fac=mat[i][j]/mat[j][j];
            for(int l=j;l<4;++l)mat[i][l]-=fac*mat[j][l];
        }
        if(!(mat[i][i]>1e-10))return false;
    }
    double sol[3]={};
    I trial[3];
    for(int i=2;i>=0;--i){
        double x=-mat[i][3];
        for(int j=i+1;j<3;++j)x-=mat[i][j]*sol[j];
        sol[i]=x/mat[i][i];
        if(!std::isfinite(sol[i]) || std::abs(sol[i])>6)return false;
        I64 num=std::llround(sol[i]*4096);
        trial[i]=I::box(num*(scale/4096),num*(scale/4096));
    }
    I a=trial[0],cc=trial[1],th=trial[2],b=1-a*c, w=b+th;
    // Evaluate mass-weighted affine squares around their tail mean when possible.
    auto affine=[&](I intercept,I slope){
        I value=pos(sq(intercept)*mass+2*intercept*slope*firstz+sq(slope)*nextz);
        if(mass.lo>scale/100 && firstz.hi-firstz.lo<scale/4){
            I mean=firstz/mass;
            if(std::max(-mean.lo,mean.hi)<3*scale)
                value=minI(value,mass*sq(intercept+slope*mean)+sq(slope)*pos(nextz-mean*firstz));
        }
        return value;
    };
    I num=affine(cc,0-th);
    if(num.hi>20*gamma.lo)return false;
    I total=num/gamma+affine(w,a)/four;
    for(int i=0;i<count;++i){
        I z=atom[i]-xi, den=gamma+four*sq(z);
        num=mult[i]*sq(atom[i])*sq(cc+z*(b+a*z));
        if(num.hi>20*den.lo)return false;
        total=total+num/den;
    }
    if(total.hi*D.hi>=scale*scale)return false;
    I margin=gamma*(1-total*D)/3;
    upper=std::min(upper,-margin.lo);
    return upper<0;
}
std::uint64_t cells=0,leaves=0,empty=0;
int depth_max=0;
bool diagnose=false,record_second=false;
I failed_second;
I64 failed_second_upper=0;
I64 diagnostic_best=std::numeric_limits<I64>::max();
// Each vector bounds the same ordered list of cubic groups on a fixed box.
using Bounds=std::vector<I64>;
std::vector<Bounds> group_bounds;
bool save_groups=false;
bool mix_groups(){
    constexpr I64 denom=1024;
    std::vector<std::pair<I64,size_t>> order;
    for(size_t i=0;i<group_bounds.size();++i){
        const auto& a=group_bounds[i];
        order.push_back({*std::max_element(a.begin(),a.end()),i});
    }
    std::sort(order.begin(),order.end());
    for(size_t j=0;j<std::min<size_t>(48,order.size());++j){
        const auto& a=group_bounds[order[j].second];
        size_t worst=std::max_element(a.begin(),a.end())-a.begin();
        for(const auto& b:group_bounds){
            if(b[worst]>=0)continue;
            I64 lo=1,hi=denom-1;
            for(size_t r=0;r<a.size() && lo<=hi;++r){
                I64 dif=a[r]-b[r], rhs=-denom*(1+b[r]);
                if(dif>0)hi=std::min(hi,down(rhs,dif));
                else if(dif<0)lo=std::max(lo,up(-rhs,-dif));
                else if(rhs<0)hi=0;
            }
            if(lo<=hi){
                I64 upper=std::numeric_limits<I64>::min();
                for(size_t r=0;r<a.size();++r)
                    upper=std::max(upper,up(lo*a[r]+(denom-lo)*b[r],denom));
                if(upper>=0)throw std::logic_error("mixture sign");
                diagnostic_best=std::min(diagnostic_best,upper);
                return true;
            }
        }
    }
    return false;
}
// For a repeated group use its exact diagonal costs on named atoms and a
// polynomial majorant of the weighted rational cost on the remaining support.
bool sharp_row(const Spectrum& s,const Slice& z,bool head,bool second,I common,
               I chi,I beta,I ell,I strength,I64& upper){
    if(!s.conditioned || strength.hi<=0)return false;
    I X=z.x;
    auto den=[&](I x){
        I sum=2*x+X;
        return 0-3*common-chi*(2*sq(x)+z.r)+beta*sq(sum)-2*ell*sum;
    };
    struct Node{double x,w;};
    std::array<I,3> named={s.m,s.second,X};
    int count=head || second?2:3;
    I mass=s.tail2, first=s.tail3, next=s.tail4;
    if(count==3){mass=pos(mass-z.r);first=first-X*z.r;next=pos(next-sq(z.r));}
    if(mass.lo<=scale/100)return false;
    double mu=midpoint(first)/midpoint(mass),var=std::max(0.,midpoint(next)/midpoint(mass)-mu*mu);
    double left=-midpoint(s.negcap),right=midpoint(s.poscap);
    if(!(left<mu && mu<right))return false;
    std::vector<Node> nodes;
    I64 minimum=std::numeric_limits<I64>::max();
    for(int i=0;i<count;++i){
        I d=den(named[i]);if(d.lo<=scale/10000)return false;
        minimum=std::min(minimum,d.lo);
        nodes.push_back({midpoint(named[i]),midpoint(sq(named[i]))*((head&&i==0)||(second&&i==1)||i==2?3:1)});
    }
    for(double edge:{left,right}){
        double other=std::clamp(mu+var/(mu-edge),left,right);
        double part=(mu-other)/(edge-other);
        nodes.push_back({edge,.5*midpoint(mass)*part});
        nodes.push_back({other,.5*midpoint(mass)*(1-part)});
    }
    const double x0=midpoint(X),ch=midpoint(chi),be=midpoint(beta),el=midpoint(ell),
                 co=midpoint(common),kp=midpoint(k*s.p);
    auto denom=[&](double x){return -3*co-ch*(2*x*x+x0*x0)+be*std::pow(2*x+x0,2)-2*el*(2*x+x0);};
    double aa=1e-10,ab=0,bb=1e-10,ac=0,bc=0;
    for(auto node:nodes){
        double x=node.x,u=x*(x-kp),d=denom(x);
        if(!(d>0))return false;
        double w=node.w/d;
        aa+=w*u*u;ab+=w*u;bb+=w;ac+=w*u*x;bc+=w*x;
    }
    double det=aa*bb-ab*ab;
    if(!(det>1e-12))return false;
    auto dyad=[](double v){I64 a=std::llround(v*4096)*(scale/4096);return I::box(a,a);};
    double a=(ab*bc-bb*ac)/det,c=(ab*ac-aa*bc)/det;
    if(std::max(std::abs(a),std::abs(c))>12)return false;
    I A=dyad(a),C=dyad(c),B=1-A*k*s.p;
    auto numerator=[&](I x){return sq(C+x*(B+A*x));};
    I total=0;
    for(int i=0;i<count;++i){
        int mult=(head&&i==0)||(second&&i==1)||i==2?3:1;
        I num=mult*sq(named[i])*numerator(named[i]),d=den(named[i]);
        if(num.hi>d.lo*10)return false;
        total=total+num/d;
    }
    if((total*strength).lo>=scale)return false;
    // Interpolate a quadratic at a support endpoint and a double interior
    // node. Certified bin corrections allow both signs of the interpolation error.
    I64 best=std::numeric_limits<I64>::max();
    for(double edge:{left,right}){
        double y=std::clamp(mu+var/(mu-edge),left,right);
        if(std::abs(edge-y)<1e-4)continue;
        auto f=[&](double x){return std::pow(midpoint(C)+x*(midpoint(B)+midpoint(A)*x),2)/denom(x);};
        double der=(f(y+1e-5)-f(y-1e-5))/2e-5;
        double l2=(f(edge)-f(y)-der*(edge-y))/std::pow(edge-y,2);
        double l1=der-2*y*l2,l0=f(y)-y*(l1+y*l2);
        if(!std::isfinite(l0+l1+l2) || std::max({std::abs(l0),std::abs(l1),std::abs(l2)})>24)continue;
        I q0=dyad(l0),q1=dyad(l1),q2=dyad(l2);
        I base=q0*mass+q1*first+q2*next;
        I64 error=std::numeric_limits<I64>::min();
        for(int i=0;i<48;++i){
            I64 lo=-s.negcap.hi,span=s.poscap.hi-lo;
            I x=I::box(lo+span*i/48,lo+span*(i+1)/48);
            I d=den(x);
            if(d.lo<=scale/10000){return false;}
            minimum=std::min(minimum,d.lo);
            I num=numerator(x);
            if(num.hi>10*d.lo)return false;
            error=std::max(error,(num/d-(q0+x*(q1+x*q2))).hi);
        }
        best=std::min(best,(base+mass*I::box(error,error)).hi);
    }
    if(best==std::numeric_limits<I64>::max())return false;
    I U=total+I::box(best,best);
    I margin=(1-strength*U)*I::box(minimum,minimum)/3;
    if(margin.lo<=0)return false;
    upper=std::min(upper,-margin.lo);
    return true;
}

// Finite-count Cauchy test. The polynomial includes the ordinary trace as
// well as the linear and gradient traces. Named indices pay their exact cost.
bool finite_weighted(const Spectrum& s,const Slice& z,int group,I H,I chi,I beta,I ell,
                     I strength,I64& upper){
    if(finite_n<5 || !s.conditioned)return false;
    I X=z.x;
    auto den=[&](I x){I v=2*x+X;return 0-3*H-chi*(2*sq(x)+z.r)+beta*sq(v)-2*ell*v;};
    I atoms[4]={s.m,s.second};int count=2;
    if(s.third.known)atoms[count++]=s.third.x;
    if(group>=count)atoms[count++]=X;
    int self=group<std::min(3,s.third.known?3:2)?group:count-1;
    I P=s.third.known?s.third.P:s.poscap,N=s.third.known?s.third.N:s.negcap;
    I support=I::box(-N.hi,P.hi);
    I a=4*beta-2*chi,b=4*(beta*X-ell),c=(beta-chi)*z.r-2*ell*X-3*H;
    I64 low=std::numeric_limits<I64>::max();
    for(int i=0;i<4;++i){
        I v=I::box(support.lo+(support.hi-support.lo)*i/4,support.lo+(support.hi-support.lo)*(i+1)/4);
        low=std::min(low,(c+v*(b+a*v)).lo);
    }
    if(a.lo>scale/2){
        // On each half-line choose the endpoint of b that lowers b*x.
        // Minimize that scalar lower quadratic directly, without squaring
        // a wide interval for b in fixed-point arithmetic.
        auto minimum_on=[&](I64 left,I64 right,I64 slope){
            I64 boundary=left;
            if(-slope*scale>=2*a.lo*right)boundary=right;
            else if(-slope*scale>2*a.lo*left)return c.lo+down(-slope*slope,4*a.lo);
            I x=I::box(boundary,boundary);
            return (I::box(c.lo,c.lo)+x*(I::box(slope,slope)+I::box(a.lo,a.lo)*x)).lo;
        };
        low=std::max(low,std::min(minimum_on(support.lo,0,b.hi),minimum_on(0,support.hi,b.lo)));
    }
    if(low<=scale/500)return false;
    I dy[4];I64 minimum=low;
    for(int i=0;i<count;++i){
        dy[i]=den(atoms[i]);minimum=std::min(minimum,dy[i].lo);
    }
    if(minimum<=scale/500)return false;
    Moments r=s.tail;r[0]=finite_n-2;
    for(int i=2;i<count;++i){
        I value=1;
        for(int j=0;j<=6;++j){r[j]=r[j]-value;value=value*atoms[i];}
    }
    I kp=k*s.p;
    I G[4][4]={};
    G[0][0]=r[0];G[0][1]=r[1];G[0][2]=r[3]-kp*r[2];G[0][3]=r[2];
    G[1][1]=r[2];G[1][2]=r[4]-kp*r[3];G[1][3]=r[3];
    G[2][2]=r[6]-2*kp*r[5]+sq(kp)*r[4];G[2][3]=r[5]-kp*r[4];G[3][3]=r[4];
    double mat[3][4]={};I features[4][4];
    for(int i=0;i<count;++i){
        I v=atoms[i];features[i][0]=1;features[i][1]=v;features[i][2]=sq(v)*(v-kp);features[i][3]=sq(v);
    }
    for(int i=0;i<3;++i)for(int j=0;j<4;++j){
        mat[i][j]=midpoint(G[std::min(i,j)][std::max(i,j)])/(double(low)/scale);
        for(int u=0;u<count;++u)mat[i][j]+=(u==self?3:1)*midpoint(features[u][i])*midpoint(features[u][j])/midpoint(dy[u]);
    }
    for(int i=0;i<3;++i){
        if(!(mat[i][i]>1e-10))return false;
        for(int j=i+1;j<3;++j){
            double f=mat[j][i]/mat[i][i];for(int l=i+1;l<4;++l)mat[j][l]-=f*mat[i][l];
        }
    }
    I coef[4]={0,0,0,1};
    for(int i=2;i>=0;--i){
        double v=-mat[i][3];for(int j=i+1;j<3;++j)v-=mat[i][j]*midpoint(coef[j]);
        v/=mat[i][i];if(!std::isfinite(v) || std::abs(v)>5 || (i==0 && std::abs(v)>1))return false;
        I64 h=std::llround(v*4096)*(scale/4096);coef[i]=I::box(h,h);
    }
    I value=0;
    for(int i=0;i<4;++i)for(int j=i;j<4;++j)value=value+(i==j?1:2)*coef[i]*coef[j]*G[i][j];
    if(value.hi>8*low)return false;
    I U=pos(value)/I::box(low,low);
    for(int i=0;i<count;++i){
        I f=0;for(int j=0;j<4;++j)f=f+coef[j]*features[i][j];
        I num=(i==self?3:1)*sq(f);if(num.hi>8*dy[i].lo)return false;
        U=U+num/dy[i];
    }
    if(pos(strength).hi*U.hi>=scale*scale)return false;
    I margin=(1-pos(strength)*U)*I::box(minimum,minimum)/3;
    if(margin.lo<=0)return false;
    upper=std::min(upper,-margin.lo);return true;
}

struct Quartic {
    I sum,phi,norm,ql,qn,qz,qr,qe,qg,xg,ynorm,range;
};
Quartic quartic(const Spectrum& s){
    Moments r=s.tail;
    I m=s.m,b=s.second,p=s.p,h=s.h,tau=s.tau,cap2=sq(s.cap);
    r[9]=I::box(-(s.negcap*r[8]).hi,(s.poscap*r[8]).hi);
    r[10]=I::box(0,(cap2*r[8]).hi);
    std::array<I,7> u;
    for(int j=0;j<=6;++j)u[j]=r[j+4]-(m+b)*r[j+3]+m*b*r[j+2];
    I qmin=0,qmax=0;
    for(int i=0;i<32;++i){
        I64 left=-s.negcap.hi,span=s.poscap.hi-left;
        I x=I::box(left+span*i/32,left+span*(i+1)/32);
        I q=sq(x)*(x-m)*(x-b);
        qmin.lo=std::min(qmin.lo,q.lo);qmax.hi=std::max(qmax.hi,q.hi);
    }
    I range=I::box(qmin.lo,qmax.hi);
    I hh=pos(u[4]-(m+b)*u[3]+m*b*u[2]);
    I magnitude=I::box(0,std::max(-range.lo,range.hi));
    if(range.hi==0 || range.lo==0)
        hh=minI(hh,magnitude*(range.hi==0?0-u[0]:u[0]));
    I vh=minI(cap2*hh,pos(u[6]-(m+b)*u[5]+m*b*u[4]));
    I phi=u[2]-p*u[1]-tau*u[0];
    I xl=u[4]-p*u[3]-tau*u[2];
    I xz=u[3]-p*u[2]-tau*u[1];
    I gq=u[3]-k*p*u[2]-(h-k*sq(p))*u[1]-tau*(1-k)*p*u[0];
    I x2gq=u[5]-k*p*u[4]-(h-k*sq(p))*u[3]-tau*(1-k)*p*u[2];
    return {u[0],phi,(hh+sq(u[1])+4*vh)/6,(phi+4*xl)/6,
            (2*u[1]+4*u[3])/6,2*xz/3,(u[0]+4*u[2])/6,2*u[1]/3,
            (gq+4*x2gq)/6,u[4]-k*p*u[3]-(h-k*sq(p))*u[2]-tau*(1-k)*p*u[1],hh,range};
}

// Analytic support and complementary variance bounds for a collection
// of r residual indices with sum u and squared mass v.
I cheap_triples(const Spectrum& s,I chi,I beta,I target){
    I m=s.m,b=s.second,P=s.poscap,N=s.negcap,first=0-m-b;
    auto range=[&](int r){return I::box(-r*N.hi,r*P.hi);};
    I u=range(1),off=m+b-target;
    I both=chi*(s.R+sq(b))+chi*sq(u)-beta*sq(u+off);
    // A secant majorizes z^2 on [-N,P]. Complete the remaining square.
    I lin=chi*(P-N),shift=lin/(2*beta)-off;
    both=minI(both,chi*(s.R+sq(b)+P*N)-lin*off+sq(lin)/(4*beta)-beta*sq(u-shift));
    I64 worst=both.hi;
    auto group=[&](int r,I atom){
        if(finite_n && finite_n<2+r)return;
        I vcap=minI(s.tail2,root(r*s.tail4)),ur=range(r),offset=atom-target;
        I a=chi*(sq(atom)+vcap)-beta*sq(ur+offset);
        I center=lin/(2*beta)-offset;
        a=minI(a,chi*(sq(atom)+r*P*N)-lin*offset+sq(lin)/(4*beta)-beta*sq(ur-center));
        I den=1-(2+r)*s.tau;
        if(den.lo>scale/512){
            I num=chi*s.tau,divisor=num+beta*den;
            // min c*(u-first)^2+beta*(u+offset)^2 on the line.
            if(num.hi<32*divisor.lo)a=minI(a,chi*(sq(atom)+s.tail2)-minI(1,num/divisor)*beta*sq(first+offset));
        }
        worst=std::max(worst,a.hi);
    };
    group(2,m);group(2,b);group(3,0);
    if(s.third.known){
        const auto& tail=s.third;
        I v[3]={m,b,tail.x},sum=m+b+tail.x,first3=0-sum;
        I64 exact=(chi*(s.R+sq(b)+sq(tail.x))-beta*sq(sum-target)).hi;
        for(int mask=0;mask<7;++mask){
            I off=0,base=0;int r=3;
            for(int i=0;i<3;++i)if(mask&(1<<i)){--r;off=off+v[i];base=base+sq(v[i]);}
            if(finite_n && r>finite_n-3)continue;
            I ur=I::box(-r*tail.N.hi,r*tail.P.hi),c=off-target;
            I vcap=minI(tail.A,root(r*tail.C));
            I cost=chi*(base+vcap)-beta*sq(ur+c);
            I l=chi*(tail.P-tail.N),pos0=l/(2*beta)-c;
            cost=minI(cost,chi*(base+r*tail.P*tail.N)-l*c+sq(l)/(4*beta)-beta*sq(ur-pos0));
            I den=1-(3+r)*s.tau;
            if(den.lo>scale/512){
                I num=chi*s.tau,divisor=num+beta*den;
                if(num.hi<32*divisor.lo)cost=minI(cost,chi*(base+tail.A)-minI(1,num/divisor)*beta*sq(first3+c));
            }
            exact=std::max(exact,cost.hi);
        }
        worst=std::min(worst,exact);
    }
    return I::box(worst,worst);
}

std::array<std::vector<Choice>,64> saved_witnesses;
bool rechecking_saved=false;
size_t witness_region(const Spectrum& s){
    size_t head=std::min<I64>(15,(s.m.lo+s.m.hi)*8/scale);
    return 4*head+2*(s.second.hi>=0)+(s.p.hi+s.p.lo>=0);
}
bool close_box(const Spectrum& s){
    const I m=s.m,p=s.p,tau=s.tau,v=s.v; I w=s.w;
    static std::array<Slice,2051> coords;int n=0; I64 negative_cap=0;
    if(slice(s,m,true,coords[n]))++n;
    else return true;
    if(s.conditioned){
        if(!slice(s,s.second,false,coords[n],true))return true;
        ++n;negative_cap=std::max<I64>(0,-s.second.lo);
        w=s.cap;
    }
    I64 width=std::max({m.hi-m.lo,p.hi-p.lo,s.h.hi-s.h.lo,tau.hi-tau.lo});
    const int bins=quick_menu && !diagnose ? (finite_strength ? 48 : s.conditioned ? 16 : (finite_n && width<scale/35 ? 24 : 8)) : width<scale/2500?2048:width<scale/450?384:width<scale/180?128:width<scale/40?64:32;
    if(small_n && s.conditioned){
        for(int j=2;j<small_n;++j){
            if(!slice(s,actual[j],false,coords[n]))return true;
            ++n;negative_cap=std::max(negative_cap,-actual[j].lo);
        }
    }else {
    if(s.third.known){
        if(!slice(s,s.third.x,false,coords[n]))return true;
        ++n;negative_cap=std::max(negative_cap,-s.third.x.lo);
    }
    for(int i=0;i<bins;++i){
        I64 left=s.conditioned?-s.negcap.hi:-w.hi,right=s.conditioned?s.poscap.hi:w.hi;
        if(s.third.known){left=-s.third.N.hi;right=s.third.P.hi;}
        I64 lo=left+(right-left)*i/bins,hi=left+(right-left)*(i+1)/bins;
        if(slice(s,I::box(lo,hi),false,coords[n])){++n; negative_cap=std::max(negative_cap,-lo);}
    }
    }
    w=minI(s.w,I::box(negative_cap,negative_cap));
    std::vector<Triple> triples;
    static size_t last[2]={};
    size_t local_first=0;
    size_t& cached=local_search?local_first:last[s.conditioned];
    const auto& menu=local_search?local_choices:choices;
    Quartic qt{};
    if(local_search && std::any_of(menu.begin(),menu.end(),[](const Choice& c){return c.H.lo!=0;}))
        qt=quartic(s);
    // Trace-free symmetric cubics satisfy lambda_max(G)<=n/(n+2).
    // For a head-only Y test the coordinate bound is sometimes stronger.
    I y_all=tensor_metric?2*(1+2*tau)/(2+tau):I(1);
    I y_head=1;
    if(tensor_metric){
        I cap_head=1/(1+2*(tau+s.R));
        I64 cap=std::max(cap_head.hi,rat(2,3).hi);
        y_head=4/(1+3*I::box(cap,cap));
    }
    // Keep several successful ordinary witnesses in each nearby spectral
    // region. Rechecking their integer bounds is cheaper than rediscovery.
    static std::array<std::array<size_t,5>,512> history{};
    size_t mkey=std::min<I64>(15,(m.lo+m.hi)*8/scale);
    size_t pkey=std::clamp<I64>((p.lo+p.hi+2*scale)*2/scale,0,7);
    size_t region=(mkey*8+pkey)*4+(s.conditioned?2+(s.second.hi>=0):0);
    auto& recent=history[region];
    size_t prefix=finite_n && !local_search && !diagnose?recent.size():0;
    for(size_t it=0;it<=menu.size()+prefix;++it){
        bool reuse=it<=prefix;
        size_t ix=it==0?cached:it<=prefix?recent[it-1]:it-1-prefix;
        if(it && it<=prefix && (ix==cached || std::find(recent.begin(),recent.begin()+it-1,ix)!=recent.begin()+it-1))continue;
        if(quick_menu && !diagnose && it>prefix+(finite_strength?320u:33u))break;
        if(it>0 && ix==cached)continue;
        const Choice& c=menu[ix];
        if(quick_menu && !diagnose && !reuse && ix>=(finite_strength?320u:32u))continue;
        if(!finite_strength && !diagnose && !reuse && ((ix>=60 && width>scale/55) ||
           (ix>=110 && width>scale/160) || (c.zeta.lo!=0 && tau.hi<scale/200)))continue;
        I L=c.L,a=c.alpha,B=c.beta;
        I U=c.eta*p, linear=(a*k-L)*p+U;
        // Collect shared occurrences of v before outward rounding. Both expressions
        // bound the spectral part of H, using the two bounds on W from section 6.
        I spectral=minI((a-(threehalves+L-sq(L)/2)/t)*v,
                       (a-(threehalves+L-sq(L)/6)/t)*v+2*sq(L)*s.W/(3*t));
        I common=2*t-1+a*(1-k)*sq(p)+spectral+(a-3-2*L)*tau
                 +tau*(6*t*tau-4*L*v-8*sq(L*v)/(3*t))/(1+4*tau);
        I cv=a-(threehalves+L-sq(L)/6)/t;
        I corr=tau*(6*t*tau-4*L*v-8*sq(L*v)/(3*t))/(1+4*tau);
        common=minI(common,2*t-1+cv*s.h+(a*(1-k)-cv)*sq(p)+(a-3-2*L-cv)*tau+2*sq(L)*s.W/(3*t)+corr);
        I extra=2*L*U*s.cross+sq(U)*(1+2*s.h)/3;
        // Add Z T(1,phi), and project on T(1,1), perpendicular to R and Y.
        // Z=zeta*tau so these expressions extend continuously to tau=0.
        I Z=c.zeta*tau;
        I correction=tau*(sq(c.zeta)*(1+4*tau)*v/6
                   +4*c.zeta*(L*s.phi2x+U*v)/3)
                   -4*sq(U*tau)/(3*(1+2*tau));
        if(c.eta.lo!=0 || c.eta.hi!=0 || c.zeta.lo!=0 || c.zeta.hi!=0 || L.hi>2*scale){
            // On [3/8,t], any positive inverse-t coefficient costs at most this.
            I inv=minI((sq(L)/2-threehalves-L)*v,(sq(L)/6-threehalves-L)*v+2*sq(L)*s.W/3)+extra+correction;
            common=common+correction/t+pos(inv)*pos(1/rat(3,8)-1/t);
            I change=U*p;
            common=common+extra/t-tau*change*(4+8*(2*L*v+change)/(3*t))/(1+4*tau);
        }
        I chi=c.chi, d=0, constant_majorant=0, original_linear=linear;
        if(c.K.lo!=0 || c.K.hi!=0){
            if(!s.conditioned)continue;
            I K=c.K,b=s.second;
            I kp=k*p,slope=s.h-k*sq(p),bias=tau*(1-k)*p;
            // 2K(x-m)(x-b)(x-d)<=0 on both named atoms and the residual support.
            // A box spanning b=0 needs separate signs, so skip this candidate there.
            if(b.lo<0 && b.hi>0)continue;
            bool product_nonnegative=b.lo>=0;
            d=((K.lo>0)==product_nonnegative)?s.poscap:0-s.negcap;
            I quad=2*K*(m+b+d-kp);
            chi=chi+quad;
            if(chi.lo<0)continue;
            linear=linear-K*(m*b+(m+b)*d+slope);
            constant_majorant=2*K*(m*b*d-bias);
            I g2=s.phi_g, g3=s.g_norm+kp*g2;
            I Qlg=(g2+4*s.cross_g)/6, Qng=2*g3/3;
            I Qzg=2*(g3-p*g2)/3;
            I inverse=K*(0-g2+2*(L*Qlg+U*Qng+Z*Qzg))+sq(K)*(s.g_norm+4*s.cost_g)/6;
            // Optimize T(1,g), orthogonal to the two optimized constant rows.
            // 6 <D,T(1,g)> = 4 sum x*g*(L phi+N x+K g) + zeta*(1+4tau)*<phi,g>.
            I inner=4*(L*(g3-p*g2)+U*g2+K*s.x_g2)+c.zeta*(1+4*tau)*g2;
            if(c.H.lo!=0)inner=inner+4*c.H*qt.xg;
            I divisor=6*(1+4*tau)*s.g_norm;
            if(divisor.hi>0){
                I64 gain=down((tau*sq(inner)).lo*scale,divisor.hi);
                inverse=inverse-I::box(gain,gain);
            }
            I change=K*g2, old=L*v+U*p;
            I lin_corr=0-4*tau*change/(1+4*tau);
            inverse=inverse-8*tau*change*(2*old+change)/(3*(1+4*tau));
            // Separate endpoint corrections for the old and added inverses are safe.
            common=common+constant_majorant+lin_corr+inverse/t+pos(inverse)*pos(1/rat(3,8)-1/t);
        }
        I gainq=0;
        if(c.H.lo!=0){
            I H=c.H;
            I inv=H*(0-qt.phi+2*(L*qt.ql+U*qt.qn+Z*qt.qz+c.K*qt.qg))+sq(H)*qt.norm;
            I rq=H*qt.qr,eq=H*qt.qe;
            inv=inv-(8*(L*v+U*p+c.K*s.phi_g)*rq+6*sq(rq))*tau/(1+4*tau)
                   -(4*U*eq+3*sq(eq))*sq(tau)/(1+2*tau);
            common=common-H*tau*qt.sum-6*tau*rq/(1+4*tau)
                    +inv/t+pos(inv)*pos(1/rat(3,8)-1/t);
            gainq=2*H*qt.range;
            common=common+I::box(gainq.hi,gainq.hi);
        }
        if(odd_branch==2){
            I pair_mass=s.R+sq(s.second);
            I bonus=3*rat(3,8)*sq(odd_cut)/(half+pair_mass);
            common=common-(1-odd_share)*bonus;
        }
        I shift=(linear+chi*(m-w)*half)/B;
        I secant=B*sq(shift)/3+chi*m*w;
        // The distinct-triple test (8) and every repeated-row test share this choice.
        I distinct=minI(secant,chi*s.distinct_mass/3+sq(linear)/(3*B));
        if(additional_filters && s.conditioned && !small_n && (common+distinct).hi>=0 && chi.hi>0)
            distinct=minI(distinct,(cheap_triples(s,chi,B,linear/B)+sq(linear)/B)/3);
        if((common+distinct).hi>=0 && chi.hi>0 && (s.conditioned || diagnose || width<scale/55)){
            if(triples.empty()){triples=triple_bins(s);if(triples.empty())return true;}
            I target=linear/B;
            I64 maxcost=std::numeric_limits<I64>::min();
            for(const auto& tr:triples)
                maxcost=std::max(maxcost,(chi*tr.squares-B*sq(tr.sum-target)).hi);
            distinct=minI(distinct,(I::box(maxcost,maxcost)+sq(linear)/B)/3);
        }
        if((common+distinct).hi>=0 && (c.K.lo!=0 || c.K.hi!=0)){
            if(triples.empty()){triples=triple_bins(s);if(triples.empty())return true;}
            I slope=s.h-k*sq(p),bias=tau*(1-k)*p;
            I target=(original_linear-c.K*slope)/B;
            I64 maximum=std::numeric_limits<I64>::min();
            for(const auto& tr:triples){
                I value=(c.chi-2*c.K*k*p)*tr.squares-B*sq(tr.sum-target)+2*c.K*tr.cubes;
                maximum=std::max(maximum,value.hi);
            }
            distinct=minI(distinct,(I::box(maximum,maximum)+B*sq(target))/3-2*c.K*bias-constant_majorant);
        }
        I64 worst=(common+distinct).hi;
        if(worst>=0 && !diagnose)continue;
        bool good=worst<0;
        Bounds bounds;
        if(save_groups){bounds.resize(n+1);bounds[0]=worst;}
        // Each pass uses one global convex mixture of the full and head-only
        // norm estimates. Different mixtures are different common witnesses.
        for(int metric=0;metric<(tensor_metric && odd_branch!=1?3:1);++metric){
        if(metric){good=distinct.hi+common.hi<0;worst=(common+distinct).hi;}
        I share=metric==0?I(1):metric==1?half:I(0);
        for(int j=0;j<n && (good || diagnose);++j){
            const auto& z=coords[j]; I slack=pos((m-z.x)*(z.x+w));
            // Formula (9). A negative coefficient of d_l^2 contributes at most zero.
            I64 row=std::numeric_limits<I64>::max();
            I yf=share*y_all+(j==0?(1-share)*y_head:I(0));
            if(odd_branch==1){
                I cap=1/(1+2*(tau+z.r));
                I64 ub=std::max(cap.hi,rat(2,3).hi);
                yf=4/(1+3*(I::box(ub,ub)+odd_cut));
            }else if(odd_branch==2)yf=yf*odd_share;
            I row_adjust=0;
                if(c.H.lo!=0){
                    I qx=j<2?I(0):z.r*(z.x-m)*(z.x-s.second);
                    I atom=2*c.H*qx;
                    row_adjust=row_adjust+(I::box(atom.hi,atom.hi)-I::box(gainq.hi,gainq.hi))/3;
                    // |sum q_i y_iil|^2 <= (||q||^2+2q(X)^2) N_l/3.
                    I err=((3+L)*z.x+Z)*c.H*z.x;
                    I abs_err=I::box(0,std::max(-err.lo,err.hi));
                    row_adjust=row_adjust+yf*abs_err*root(pos(z.small*(qt.ynorm+2*sq(qx))))/(6*rat(3,8));
                }

            auto passes=[&](I beta,I center,I constant){
                I penalty=c.J*z.r;
                if(c.zeta.lo!=0 || c.zeta.hi!=0)penalty=sq((3+L)*z.x+Z)/(4*t);
                if(s.conditioned && (c.K.lo!=0 || c.K.hi!=0))
                    constant=constant+minI(0,2*c.K*(z.x-m)*(z.x-s.second)*(z.x-d))/3;
                penalty=penalty*yf;
                constant=constant+row_adjust;
                I coeff=3*a*k-4*beta*z.weight-penalty;
                I coarse=coeff*z.V-beta*sq(z.base-center);
                I excess=minI(pos(coarse)*z.ratio,coeff*z.small)/3;
                row=std::min(row,(common+constant+pos(excess)).hi);
                if(row>=0 && width<scale/64 && beta.lo>=scale/2 &&
                   (common+constant).hi<0 && (common+constant).lo>-8*scale)
                    weighted_row(s,z,j==0,s.conditioned && j==1,0-3*(common+constant),beta,
                                 (center-z.x)/2,3*a*k-penalty,row);
                return row<0;
            };
            if(passes(B,shift,secant-chi*slack/3)){if(save_groups)bounds[j+1]=row;worst=std::max(worst,row);continue;}

            for(I mix:{I(1),half,rat(1,4),rat(3,4)}){
                I bb=B-mix*chi/2;
                if(bb.lo<scale/16)continue;
                I ss=(linear+chi*((1-mix)*(m-w)-mix*z.x)/2)/bb;
                if(std::max(-ss.lo,ss.hi)>6*scale)continue;
                I constant=bb*sq(ss)/3+chi*((1-mix)*m*w+mix*z.r/2-(1-mix)*slack/3);
                if(passes(bb,ss,constant))break;
            }
            if(row>=0 && finite_trace && s.conditioned && (deep_moments || (j<3 && it<(finite_strength?64u:15u))))
                finite_weighted(s,z,j,common+row_adjust,chi,B,linear,3*a*k-yf*sq((3+L)*z.x+Z)/(4*t),row);
            if(row>=0 && small_n && s.conditioned)
                exact_small_row(j,common+row_adjust,chi,B,linear,3*a*k-yf*sq((3+L)*z.x+Z)/(4*t),row);
            if(row>=0 && (deep_moments || rechecking_saved) && sharp_enabled){
                I strength=3*a*k-yf*sq((3+L)*z.x+Z)/(4*t);
                sharp_row(s,z,j==0,j==1,common+row_adjust,chi,B,linear,pos(strength),row);
            }
            if(save_groups)bounds[j+1]=row;
            worst=std::max(worst,row);
            if(row>=0)good=false;
        }
        if(save_groups)group_bounds.push_back(bounds);
        if(diagnose && worst<diagnostic_best){diagnostic_best=worst;best_choice=c;}
        if(good){
            if(finite_trace && s.conditioned && diagnose && !rechecking_saved){
                auto& bank=saved_witnesses[witness_region(s)];
                auto same=[&](const Choice& z){return z.L.lo==c.L.lo && z.alpha.lo==c.alpha.lo &&
                    z.eta.lo==c.eta.lo && z.zeta.lo==c.zeta.lo && z.K.lo==c.K.lo && z.H.lo==c.H.lo;};
                if(std::none_of(bank.begin(),bank.end(),same)){
                    if(bank.size()==5)bank.pop_back();
                    bank.insert(bank.begin(),c);
                }
            }
            cached=ix;
            if(prefix && recent[0]!=ix){
                auto end=std::find(recent.begin(),recent.end()-1,ix);
                std::move_backward(recent.begin(),end,end+1);recent[0]=ix;
            }
            return true;
        }
        if(!diagnose && worst==(common+distinct).hi && worst>=0)break;
        }
    }
    return false;
}
bool try_saved(const Spectrum& s){
    if(!finite_trace || !s.conditioned)return false;
    const auto& bank=saved_witnesses[witness_region(s)];
    if(bank.empty())return false;
    local_choices=bank;local_search=true;rechecking_saved=true;
    bool ok=close_box(s);
    local_search=false;rechecking_saved=false;return ok;
}
bool name_third(Spectrum& s,I x){
    I r=sq(x),r4=sq(r),A=s.tail2-r,B=s.tail3-x*r,C=s.tail4-r4;
    I first=0-s.m-s.second-x;
    if(!tighten(A,interval(0,1)) || !tighten(C,I::box(0,std::max<I64>(0,minI(r*A,sq(A)).hi))))return false;
    if(finite_n && !centered_tail(finite_n-3,first,A,B,C))return false;
    if(!residual_covariance(s.tau,3,first,A,B,C) || sq(B).lo>(A*C).hi ||
       (2*A*C-sq(B)).lo>(A*sq(A)).hi)return false;
    I cap=root(minI(r,minI(A,root(C))));
    auto bound=[&](int sign){
        I64 lo=0,hi=std::min(cap.hi,sign>0?s.poscap.hi:s.negcap.hi);
        for(int j=0;j<6 && hi-lo>1;++j){
            I64 mid=lo+(hi-lo)/2;I z=sign*I::box(mid,hi),v=sq(z);
            I a=A-v,b=B-z*v,c=C-sq(v);
            if(a.hi<0 || c.hi<0 || c.lo>sq(a).hi || sq(b).lo>(pos(a)*pos(c)).hi ||
               !residual_covariance(s.tau,4,first-z,a,b,c) ||
               (finite_n && !centered_tail(finite_n-4,first-z,a,b,c)))hi=mid;
            else lo=mid;
        }
        return I::box(hi,hi);
    };
    I P=bound(1),N=bound(-1);
    if(!bounded_tail(finite_n?finite_n-3:0,first,A,B,C,P,N))return false;
    s.third={true,x,A,B,C,P,N};
    I cap2=sq(I::box(0,std::max(P.hi,N.hi)));
    I f=I::box(-(N*C).hi,(P*C).hi),six=I::box(0,(cap2*C).hi);
    if(!hankel3(A,B,C,f,six))return false;
    I seven=I::box(-(N*six).hi,(P*six).hi),eight=I::box(0,(cap2*six).hi);
    if(!hankel3(C,f,six,seven,eight))return false;
    std::array<I,4> residual={f,six,seven,eight};
    I atom=x*r4;
    for(int j=5;j<=8;++j){
        if(!tighten(s.tail[j],atom+residual[j-5]))return false;
        atom=atom*x;
    }
    I m=s.m,b=s.second,p=s.p,h=s.h,tau=s.tau;
    std::array<I,9> M{};I a5=m*sq(s.R),b5=b*sq(sq(b));
    for(int j=5;j<=8;++j){M[j]=s.tail[j]+a5+b5;a5=a5*m;b5=b5*b;}
    I kp=k*p,sl=h-k*sq(p),bias=tau*(1-k)*p;
    if(!tighten(s.cross,2*(M[5]-p*(h+tau))/3))return false;
    s.W=minI(s.W,pos(M[6]-2*p*M[5]+(sq(p)-2*tau)*h+2*tau*sq(p)+sq(tau)));
    s.phi_g=threehalves*s.cross-kp*s.v;
    s.g_norm=minI(s.g_norm,pos(M[6]-2*kp*M[5]+sq(kp)*h-tau*sq((1-k)*p)-sq(sl)));
    if(!tighten(s.phi2x,M[5]-2*p*h+p*sq(p)))return false;
    I g2=s.phi_g,g3=s.g_norm+kp*g2,g4=M[7]-kp*M[6]-sl*M[5]-bias*h,g5=M[8]-kp*M[7]-sl*M[6]-bias*M[5];
    if(!tighten(s.cost_g,pos(g5-kp*g4-sl*g3-bias*g2)) ||
       !tighten(s.cross_g,g4-p*g3-tau*g2) || !tighten(s.x_g2,g4-kp*g3-sl*g2))return false;
    return true;
}
bool third_cover(const Spectrum& s,int bins){
    if(!s.conditioned || small_n || (finite_n && finite_n<5))return false;
    I64 lo=0;
    if(s.tail2.hi>0){I64 v=down(s.tail4.lo*scale,s.tail2.hi);lo=root(I::box(v,v)).lo;}
    if(finite_n)lo=std::max(lo,root(s.tail2/(finite_n-2)).lo);
    for(int sign:{-1,1}){
        I64 hi=sign>0?s.poscap.hi:s.negcap.hi;
        if(lo>hi)continue;
        for(int j=0;j<bins;++j){
            I x=sign*I::box(lo+(hi-lo)*j/bins,lo+(hi-lo)*(j+1)/bins);
            Spectrum block=s;
            if(!name_third(block,x))continue;
            if(!close_box(block))return false;
        }
    }
    return true;
}

// Refine the dual coefficients around the lowest reported upper endpoint.
// Candidate selection is heuristic. Integer intervals alone discharge the box.
bool try_local_witnesses(const Spectrum& s){
    int hundredths=static_cast<int>(std::lround(100*midpoint(best_choice.L)));
    int percent=static_cast<int>(std::lround(100*midpoint(best_choice.alpha)/(4+4*midpoint(best_choice.L)/3)));
    I eta=best_choice.eta,zeta=best_choice.zeta;
    local_choices.clear();
    for(int dl:{0,-5,5,-10,10})for(int df:{1,-1,2,-2,0,3,-3})
        for(int de:{0,-1,1}){
            int Lnum=std::clamp(hundredths+dl,0,400), f=std::clamp(percent+df,0,100);
            I L=rat(Lnum,100),a=rat(f,100)*(4+4*L/3);
            local_choices.push_back({L,a,3+a/2,(6+2*L)*rat(100-f,100),sq(3+L)/(4*t),eta+rat(de,16),zeta});
        }
    local_search=true;diagnose=true;
    bool result=close_box(s);
    local_search=false;diagnose=false;
    return result;
}
// At terminal second-atom intervals test genuine degree-three witnesses.
bool try_cubic(const Spectrum& s){
    const Choice seed=best_choice;
    const int l0=std::lround(100*midpoint(seed.L));
    const int f0=std::lround(100*midpoint(seed.alpha)/(4+4*midpoint(seed.L)/3));
    local_choices.clear();
    for(int dl:{0,-15,15,-30,30})for(int df:{0,-3,3,-6,6}){
        I L=rat(std::clamp(l0+dl,0,400),100);
        int f=std::clamp(f0+df,0,100);
        I a=rat(f,100)*(4+4*L/3);
        for(int eighths:{-4,4,-8,8,-2,2,-12,12,-16,16,-1,1})
            local_choices.push_back({L,a,3+a/2,(6+2*L)*rat(100-f,100),
                                     sq(3+L)/(4*t),seed.eta,seed.zeta,rat(eighths,8)});
    }
    local_search=true;diagnose=true;
    bool ok=close_box(s);
    local_search=false;diagnose=false;
    return ok;
}
bool try_quartic(const Spectrum& s){
    const Choice seed=best_choice;
    int l0=std::lround(100*midpoint(seed.L));
    int f0=std::lround(100*midpoint(seed.alpha)/(4+4*midpoint(seed.L)/3));
    local_choices.clear();
    for(int dl:{0,-15,15})for(int df:{0,-3,3,-6,6}){
        I L=rat(std::clamp(l0+dl,0,400),100);
        int f=std::clamp(f0+df,0,100);
        I a=rat(f,100)*(4+4*L/3);
        for(int sign:{1,-1})for(int u:{8,32,96,2,256,512}){
            local_choices.push_back({L,a,3+a/2,(6+2*L)*rat(100-f,100),
                       sq(3+L)/(4*t),seed.eta,seed.zeta,seed.K,rat(sign*u,32)});
        }
    }
    local_search=true;diagnose=true;
    bool ok=close_box(s);
    local_search=false;diagnose=false;
    return ok;
}
// A fixed threshold partitions ||offdiag(G)||_F into two exhaustive cases.
bool odd_cases(const Spectrum& s,bool verbose=false){
    Choice seed=best_choice;
    const I64 before=diagnostic_best;
    for(int units:{6,12,3}){
        odd_cut=rat(units,64);
        bool both=true;
        for(odd_branch=1;odd_branch<=2;++odd_branch){
            bool ok=false;
            I64 bound=std::numeric_limits<I64>::max();
            for(int w:{2,0,3}){
                odd_share=rat(w,4);
                group_bounds.clear();save_groups=true;
                diagnostic_best=std::numeric_limits<I64>::max();best_choice=seed;
                diagnose=true;ok=close_box(s);diagnose=false;
                ok=ok || try_local_witnesses(s) || try_cubic(s) || try_quartic(s) || mix_groups();
                bound=std::min(bound,diagnostic_best);
                if(ok || odd_branch==1)break;
            }
            if(verbose)std::cout<<" odd_cut="<<units<<"/64 branch="<<odd_branch<<" upper="<<bound;
            both=both && ok;
            if(!ok && !verbose)break;
        }
        odd_branch=0;save_groups=false;
        if(both){if(verbose)std::cout<<" paired=covered";return true;}
        if(verbose)std::cout<<" paired=open";
    }
    best_choice=seed;diagnostic_best=before;return false;
}
struct LocalCount {int nodes=0,empty=0,excluded=0;};
bool local_cover(std::array<I,5> box,int depth,LocalCount& count);
std::array<I,5> last_local{};
int additional_depth=8;
// Each successful branch covers its entire signed second-atom interval.
bool cover_second(const Spectrum& original,I b,int depth){
    Spectrum s=original;
    if(!condition(s,b))return true;
    if(close_box(s))return true;
    I64 mid=(b.lo+b.hi)/2;
    if(depth==0 || mid<=b.lo || mid>=b.hi){
        if(record_second){
            diagnostic_best=std::numeric_limits<I64>::max();diagnose=true;
            group_bounds.clear();save_groups=true;
            bool covered=close_box(s);diagnose=false;
            covered=covered || try_cubic(s) || try_local_witnesses(s) || try_quartic(s) || mix_groups();
            save_groups=false;
            if(covered)return true;
            LocalCount descendants;
            if(local_cover({s.m,s.p,s.h,s.tau,b},additional_depth,descendants))return true;
            failed_second=b;failed_second_upper=diagnostic_best;
        }
        return false;
    }
    return cover_second(original,I::box(b.lo,mid),depth-1) &&
           cover_second(original,I::box(mid,b.hi),depth-1);
}
bool refined(const Spectrum& s,int depth){
    I64 low=0;
    if(s.rest.hi>0){I64 a=down(s.hrest.lo*scale,s.rest.hi);low=root(I::box(a,a)).lo;}
    I64 high=s.w.hi;
    return low>high || (cover_second(s,I::box(-high,-low),depth) &&
                        cover_second(s,I::box(low,high),depth));
}
int depth_limit=70;
// Optional witnesses can be omitted on easier endpoints to reduce runtime.
bool use_refinement=true;
const I64 focus[]={2773933,615703,1047511,0};

bool visit(Box b,int depth){
    ++cells; depth_max=std::max(depth,depth_max);
    Spectrum s;
    if(!reciprocal_hull(b[3]) || !prepare(b,s)){++empty;return true;}
    if(close_box(s)){++leaves;return true;}
    if(use_refinement && depth>=(quick_menu?19:20) && (!quick_menu || depth%3==1) && refined(s,quick_menu?1:depth>=38?7:3)){++leaves;return true;}
    int j=0; const int weights[]={3,2,3,2};
    for(int i=1;i<4;++i)if((b[i].hi-b[i].lo)*weights[i]>(b[j].hi-b[j].lo)*weights[j])j=i;
    I64 mid=(b[j].lo+b[j].hi)/2;
    if(depth>=depth_limit || mid<=b[j].lo || mid>=b[j].hi){
        diagnostic_best=std::numeric_limits<I64>::max();diagnose=true;
        bool final_pass=close_box(s);diagnose=false;
        if(final_pass){++leaves;return true;}
        I64 outer_upper=diagnostic_best;
        record_second=true;
        bool conditioned_pass=refined(s,7);record_second=false;
        if(conditioned_pass){++leaves;return true;}
        std::cerr<<"UNCOVERED lattice";for(I w:b)std::cerr<<" ["<<w.lo<<","<<w.hi<<"]";
        std::cerr<<" best_upper="<<std::setprecision(10)<<double(outer_upper)/scale
                 <<" second=["<<failed_second.lo<<","<<failed_second.hi<<"] conditioned_upper="
                 <<double(failed_second_upper)/scale<<" local";
        for(I axis:last_local)std::cerr<<" ["<<axis.lo<<","<<axis.hi<<"]";
        std::cerr<<" upper_units="<<failed_second_upper<<"\n";return false;
    }
    Box right=b;b[j].hi=mid;right[j].lo=mid;
    if(focus[j]>mid)return visit(right,depth+1)&&visit(b,depth+1);
    return visit(b,depth+1)&&visit(right,depth+1);
}
struct OldBox {int lo[5],hi[5];};
const OldBox historical[] = {
    {{2772992,614400,1040384,0,-2043393},{2777088,622592,1048576,10922,-2037569}},
    {{2775040,614400,1032192,16383,-1931763},{2777088,618496,1036288,21845,-1926008}},
    {{2772992,614400,1032192,0,-2020002},{2777088,622592,1040384,10922,-2014132}},
    {{2783232,614400,1015808,0,-1864592},{2785280,618496,1019904,5461,-1858723}},
    {{2613248,606208,1040384,0,-2283685},{2621440,622592,1048576,21845,-2278234}},
    {{2768896,606208,1040384,0,-2070578},{2777088,622592,1048576,21845,-2064666}},
    {{3145728,1228800,1474560,0,-1558303},{3153920,1245184,1482752,21845,-1552762}},
    {{3768320,3244032,2818048,152916,1318955},{3776512,3260416,2826240,174762,1322586}}
};
bool local_cover(std::array<I,5> box,int depth,LocalCount& count){
    ++count.nodes;
    struct Reset{bool prev=deep_moments; ~Reset(){deep_moments=prev;}} reset;
    deep_moments=true;
    Spectrum s;
    if(!reciprocal_hull(box[3]) ||
       !prepare({box[0],box[1],box[2],box[3]},s) || !condition(s,box[4])){
        ++count.empty;return true;
    }
    if(close_box(s) || try_saved(s)){++count.excluded;return true;}
    if(depth==0){
        group_bounds.clear();save_groups=true;
        diagnostic_best=std::numeric_limits<I64>::max();diagnose=true;
        bool accepted=close_box(s);diagnose=false;
        accepted=accepted || try_cubic(s) || try_local_witnesses(s) || try_quartic(s) || mix_groups();
        save_groups=false;
        if(!accepted)accepted=odd_cases(s);
        if(!accepted){group_bounds.clear();save_groups=false;accepted=third_cover(s,16);}
        if(accepted)++count.excluded;else last_local=box;
        return accepted;
    }
    const int weights[]={4,3,5,2,3};
    int j=0;
    for(int i=1;i<5;++i)
        if((box[i].hi-box[i].lo)*weights[i]>(box[j].hi-box[j].lo)*weights[j])j=i;
    I64 mid=(box[j].lo+box[j].hi)/2;
    if(mid<=box[j].lo || mid>=box[j].hi)return local_cover(box,0,count);
    auto right=box;box[j].hi=mid;right[j].lo=mid;
    return local_cover(box,depth-1,count) && local_cover(right,depth-1,count);
}
void recover(int limit){
    auto start=std::chrono::steady_clock::now();
    for(const auto& old:historical){
        std::array<I,5> b;
        for(int j=0;j<5;++j)b[j]=I::box(old.lo[j],old.hi[j]);
        LocalCount count;
        bool ok=local_cover(b,limit,count);
        std::cout<<"signed_box "<<old.lo[0]<<" "<<old.lo[2]<<" "<<(ok?"COVERED":"INCOMPLETE")
                 <<" cells="<<count.nodes<<" empty="<<count.empty<<" excluded="<<count.excluded;
        if(!ok)std::cout<<" survivor_upper_units="<<diagnostic_best;
        std::cout<<std::endl;
    }
    std::cout<<"seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
}
void probes(){
    for(const auto& box:historical){
        Box outer;
        for(int j=0;j<4;++j)outer[j]=I::box(box.lo[j],box.hi[j]);
        Spectrum s;
        std::cout<<"m_lo="<<box.lo[0]<<" h_lo="<<box.lo[2];
        if(!reciprocal_hull(outer[3]) || !prepare(outer,s) ||
           !condition(s,I::box(box.lo[4],box.hi[4]))){
            std::cout<<" infeasible\n";continue;
        }
        group_bounds.clear();save_groups=true;
        diagnostic_best=std::numeric_limits<I64>::max();diagnose=true;
        bool base=close_box(s);diagnose=false;
        std::cout<<" quadratic_upper_units="<<diagnostic_best;
        bool cubic=try_cubic(s);
        std::cout<<" with_cubic_units="<<diagnostic_best;
        bool fine=base || cubic || try_local_witnesses(s);
        std::cout<<" polished_units="<<diagnostic_best;
        fine=fine || mix_groups();save_groups=false;
        std::cout<<" final_units="<<diagnostic_best<<" "<<(fine?"EXCLUDED":"UNRESOLVED")<<"\n";
    }
}
// The Python control supplies exact outward enclosures for a known rational spectrum.
bool audit_spectrum(const char* values){
    std::istringstream input(values);
    std::array<I,14> ref;
    for(I& a:ref){
        I64 lo,hi;
        if(!(input>>lo>>hi))return false;
        a=I::box(lo,hi);
    }
    Spectrum s;
    I tau=ref[3];
    if(!reciprocal_hull(tau) || !prepare({ref[0],ref[1],ref[2],tau},s) ||
       !condition(s,ref[4]))return false;
    std::array<I,5> vals={s.phi_g,s.g_norm,s.cross_g,s.cost_g,s.x_g2};
    for(size_t j=0;j<vals.size();++j)
        if(vals[j].lo>ref[5+j].lo || vals[j].hi<ref[5+j].hi)return false;
    return s.W.hi>=ref[10].hi && s.poscap.hi>=ref[11].hi &&
           s.negcap.hi>=ref[12].hi && s.distinct_mass.hi>=ref[13].hi;
}
int selected_box(const char* coordinates){
    std::istringstream input(coordinates);
    std::array<I,5> box;
    for(I& axis:box){
        I64 low,high;
        if(!(input>>low>>high) || low < -scale || high>scale || low>high)return 2;
        axis=I::box(low,high);
    }
    std::string extra;
    if(input>>extra || box[0].lo<0 || box[2].lo<0 || box[3].lo<0)return 2;
    LocalCount count;
    int depth=0;
    if(const char* val=std::getenv("PMD4_LEVEL"))depth=std::clamp(std::atoi(val),0,24);
    bool ok=local_cover(box,depth,count);
    std::cout<<(ok?"EXCLUDED":"UNRESOLVED");
    if(!ok)std::cout<<" upper_units="<<diagnostic_best;
    std::cout<<" empty="<<count.empty<<" nodes="<<count.nodes<<" excluded="<<count.excluded<<"\n";return ok?0:1;
}
bool cartan_control(){
    I m=root(half),b=0-m;
    Spectrum s;
    if(!prepare({m,0,half,rat(1,3)},s) || !condition(s,b))return false;
    group_bounds.clear();save_groups=true;diagnose=true;
    diagnostic_best=std::numeric_limits<I64>::max();
    bool wrongly_excluded=close_box(s);
    diagnose=false;
    wrongly_excluded=wrongly_excluded || try_cubic(s) || try_local_witnesses(s) || try_quartic(s) || mix_groups();
    save_groups=false;
    LocalCount c;
    if(!wrongly_excluded)wrongly_excluded=local_cover({m,0,half,rat(1,3),b},0,c);
    return !wrongly_excluded;
}
// At fixed skewness the extremal fourth moment of q equally weighted,
// centered, unit-norm numbers occurs on at most three distinct values.
// Enclose every multiplicity pattern with a rational parametrization of its circle.
struct RangeHull {
    static constexpr int bits=9, bins=1<<bits;
    I64 low[bits+1][bins],high[bits+1][bins];
    void clear(){
        std::fill_n(low[0],bins,scale+1);std::fill_n(high[0],bins,-1);
    }
    void add(int i,I64 a,I64 b){low[0][i]=std::min(low[0][i],a);high[0][i]=std::max(high[0][i],b);}
    void finish(){
        for(int j=1;j<=bits;++j)for(int i=0;i+(1<<j)<=bins;++i){
            int k=i+(1<<(j-1));low[j][i]=std::min(low[j-1][i],low[j-1][k]);
            high[j][i]=std::max(high[j-1][i],high[j-1][k]);
        }
    }
    static int bin(I64 v){return int(std::clamp<I64>(v/(scale/bins),0,bins-1));}
    bool bounds(int i,int j,I& v)const{
        int k=31-__builtin_clz((unsigned)(j-i+1)),right=j+1-(1<<k);
        I64 a=std::min(low[k][i],low[k][right]),b=std::max(high[k][i],high[k][right]);
        if(a>b)return false;v=I::box(a,b);return true;
    }
};
struct MomentEnvelope{RangeHull fourth,skew;bool ready=false;};
MomentEnvelope envelopes[12];
void build_envelope(int q){
    auto& e=envelopes[q];if(e.ready)return;
    e.fourth.clear();e.skew.clear();
    for(int a=1;a<=q/3;++a)for(int b=a;b<=(q-a)/2;++b){
        int c=q-a-b;
        I u0=root(rat(b,a*(a+b))),u1=0-root(rat(a,b*(a+b)));
        I v0=root(rat(c,q*(a+b))),v2=0-root(rat(a+b,q*c));
        for(int i=-1024;i<1024;++i){
            I t0=I::box(i*(scale/1024),(i+1)*(scale/1024)),r=sq(t0);
            I cs=(1-r)/(1+r),sn=2*t0/(1+r);
            I x=u0*cs+v0*sn,y=u1*cs+v0*sn,z=v2*sn;
            I X=sq(x),Y=sq(y),Z=sq(z);
            I s=a*x*X+b*y*Y+c*z*Z,h=a*sq(X)+b*sq(Y)+c*sq(Z);
            I64 first=std::max<I64>({0,s.lo,-s.hi}),last=std::max(-s.lo,s.hi);
            for(int j=RangeHull::bin(first);j<=RangeHull::bin(last);++j)e.fourth.add(j,h.lo,h.hi);
        }
    }
    for(int i=0;i<RangeHull::bins;++i){
        I64 lo=e.fourth.low[0][i],hi=e.fourth.high[0][i];
        if(lo<=hi)for(int j=RangeHull::bin(lo);j<=RangeHull::bin(hi);++j)
            e.skew.add(j,i*(scale/RangeHull::bins),(i+1)*(scale/RangeHull::bins));
    }
    e.fourth.finish();e.skew.finish();e.ready=true;
}
bool extremal_moments(int q,I V,I shift,I& B,I& fourth){
    if(q<4 || !finite_n || V.lo<scale/1000)return true;
    build_envelope(q);
    I cube=B-shift,v3=V*root(V),v4=sq(V);
    if(v3.lo<=0 || v4.lo<=0)return true;
    auto normbins=[](I val,I denom,int& i,int& j){
        I64 a=std::max<I64>({0,val.lo,-val.hi}),b=std::max(-val.lo,val.hi);
        I64 lo=down(a*scale,denom.hi),hi=up(b*scale,denom.lo);
        if(lo>scale)return false;
        i=RangeHull::bin(lo);j=RangeHull::bin(hi);return true;
    };
    int i,j;I out;
    if(!normbins(cube,v3,i,j) || !envelopes[q].fourth.bounds(i,j,out) || !tighten(fourth,v4*out))return false;
    if(!normbins(fourth,v4,i,j) || !envelopes[q].skew.bounds(i,j,out))return false;
    I s=v3*out;
    I limits=cube.lo>=0?s:cube.hi<=0?0-s:I::box(-s.hi,s.hi);
    return tighten(B,shift+limits);
}

// For q remaining indices translate to zero mean before bounding their
// third and fourth power sums. Works with repeated values and zero variance.
bool centered_tail(int q,I sum,I A,I& B,I& C){
    if(q==0)return sum.lo<=0 && sum.hi>=0 && A.lo<=0 && A.hi>=0 && B.lo<=0 && B.hi>=0 && C.lo<=0 && C.hi>=0;
    if(q==1)return tighten(A,sq(sum)) && tighten(B,A*sum) && tighten(C,sq(A));
    I mean=sum/q,V=A-sum*mean;
    if(V.hi<0)return false;
    V=pos(V);
    I shift=mean*(3*V+sum*mean);
    I skew=rat(q-2,q)*root(rat(q,q-1))*V*root(V);
    if(!tighten(B,shift+I::box(-skew.hi,skew.hi)))return false;
    I cube=B-shift, v2=sq(V);
    I fourth=q<=3?v2/2:I::box((v2/q).lo,(rat(q-1,q)*v2).hi);
    if(q>3){
        if(V.hi>0)fourth.lo=std::max(fourth.lo,(v2/q).lo+down(sq(cube).lo*scale,V.hi));
        if(V.lo>scale/200)fourth.hi=std::min(fourth.hi,((v2+sq(cube)/V)/2).hi);
        if(fourth.lo>fourth.hi)return false;
    }
    I translate=4*mean*cube+sq(mean)*(6*V+sum*mean);
    if(!tighten(fourth,C-translate) || !extremal_moments(q,V,shift,B,fourth))return false;
    return tighten(C,fourth+translate);
}
bool finite_contract(Box& box,int n){
    I m=box[0],r=sq(m),A=1-r,m3=m*r,m4=sq(r);
    I B=box[1]-m3,C=box[2]-m4;
    if(!bounded_tail(n-1,0-m,A,B,C,m,m) || !centered_tail(n-1,0-m,A,B,C))return false;
    return tighten(box[1],m3+B) && tighten(box[2],m4+C);
}
bool finite_signed(Box box,I b,int n,int depth){
    ++cells;
    int level=depth_limit-depth;
    signed_max=std::max(signed_max,level);
    if(breadcrumb && (cells&262143)==0)std::cerr<<"visits="<<cells<<" head="<<midpoint(box[0])<<" level="<<level<<" medium="<<medium_wins<<std::endl;

    I m=box[0],mm=sq(m),bb=sq(b),A=1-mm-bb;
    if(A.hi<0 || bb.lo>mm.hi || A.lo>((n-2)*bb).hi){++empty;return true;}
    I p0=m*mm+b*bb,h0=sq(mm)+sq(bb),B=box[1]-p0,C=box[2]-h0;
    if(!centered_tail(n-2,0-m-b,pos(A),B,C) || !tighten(box[1],p0+B) || !tighten(box[2],h0+C)){
        ++empty;return true;
    }
    Spectrum s;
    if(!prepare(box,s) || !condition(s,b)){++empty;return true;}
    if(close_box(s) || try_saved(s)){++leaves;return true;}
    if(level>=4 && level%4==0){
        finite_strength=1;
        bool ok=close_box(s);
        finite_strength=0;
        if(!ok && level>=12){
            finite_strength=1;ok=third_cover(s,4);finite_strength=0;
        }
        if(ok){++medium_wins;++leaves;return true;}
    }

    if(depth==0){
        LocalCount c;
        if(local_cover({box[0],box[1],box[2],box[3],b},2,c)){++leaves;return true;}
        std::cerr<<"finite survivor";for(I a:last_local)std::cerr<<" ["<<a.lo<<","<<a.hi<<"]";
        std::cerr<<" upper_units="<<diagnostic_best<<"\n";return false;
    }
    std::array<I,4> axes={m,box[1],box[2],b};int j=0;
    const int weight[]={5,3,6,3};
    for(int i=1;i<4;++i)if((axes[i].hi-axes[i].lo)*weight[i]>(axes[j].hi-axes[j].lo)*weight[j])j=i;
    I64 mid=axes[j].lo+(axes[j].hi-axes[j].lo)/2;
    if(mid==axes[j].lo){
        // Retry the same node with terminal tests when a split is impossible.
        --cells;
        return finite_signed(box,b,n,0);
    }
    if(j==3)return finite_signed(box,I::box(b.lo,mid),n,depth-1) && finite_signed(box,I::box(mid,b.hi),n,depth-1);
    Box right=box;box[j].hi=mid;right[j].lo=mid;
    return finite_signed(box,b,n,depth-1) && finite_signed(right,b,n,depth-1);
}
bool finite_visit(Box box,int n,int depth){
    ++cells;depth_max=std::max(depth_max,depth);
    if(!finite_contract(box,n)){++empty;return true;}
    Spectrum s;
    if(!prepare(box,s)){++empty;return true;}
    if(close_box(s)){++leaves;return true;}
    if(depth>=switch_depth){
        I64 lo=0;
        if(s.rest.hi>0)lo=root(I::box(down(s.hrest.lo*scale,s.rest.hi),down(s.hrest.lo*scale,s.rest.hi))).lo;
        lo=std::max(lo,root(pos(s.rest)/(n-1)).lo);
        I64 hi=s.w.hi;
        if(lo>hi){++empty;return true;}
        // The signed subtrees add nodes, but do not double count this switching node as a leaf.
        return finite_signed(box,I::box(-hi,-lo),n,depth_limit) && finite_signed(box,I::box(lo,hi),n,depth_limit);
    }
    int j=0;const int weights[]={4,3,5};
    for(int i=1;i<3;++i)if((box[i].hi-box[i].lo)*weights[i]>(box[j].hi-box[j].lo)*weights[j])j=i;
    I64 mid=box[j].lo+(box[j].hi-box[j].lo)/2;
    if(mid==box[j].lo){
        // The switch to signed subtrees takes place at this same node.
        --cells;
        return finite_visit(box,n,switch_depth);
    }
    Box right=box;box[j].hi=mid;right[j].lo=mid;
    return finite_visit(box,n,depth+1) && finite_visit(right,n,depth+1);
}

// Bounded complete traversal. Keep every surviving signed cell in a hull
// per head/reciprocal band and sign. No early exit at the first failure.
struct CellHull {
    std::uint64_t count=0;
    std::array<I,5> axes{};
    void add(std::array<I,5> box){
        if(!count)axes=box;
        else for(int j=0;j<5;++j)axes[j]=I::box(std::min(axes[j].lo,box[j].lo),std::max(axes[j].hi,box[j].hi));
        ++count;
    }
};
struct Census {std::uint64_t outer=0,signed_cells=0,ruled=0;CellHull signs[2];};
void census_visit(Box box,int depth,Census& counts){
    ++counts.outer;
    Spectrum s;
    if(!reciprocal_hull(box[3]) || !prepare(box,s) || close_box(s))return;
    box[1]=s.p;box[2]=s.h;
    if(depth){
        int j=(box[1].hi-box[1].lo)>2*(box[2].hi-box[2].lo)?1:2;
        I64 mid=box[j].lo+(box[j].hi-box[j].lo)/2;
        if(mid>box[j].lo){
            Box right=box;box[j].hi=mid;right[j].lo=mid;
            census_visit(box,depth-1,counts);census_visit(right,depth-1,counts);return;
        }
    }
    I64 lo=0,hi=s.w.hi;
    if(s.rest.hi>0){I64 v=down(s.hrest.lo*scale,s.rest.hi);lo=root(I::box(v,v)).lo;}
    if(lo>hi)return;
    for(int sign:{-1,1})for(int j=0;j<8;++j){
        I b=sign*I::box(lo+(hi-lo)*j/8,lo+(hi-lo)*(j+1)/8);
        ++counts.signed_cells;Spectrum block=s;
        if(!condition(block,b) || close_box(block)){++counts.ruled;continue;}
        counts.signs[sign>0].add({s.m,s.p,s.h,s.tau,b});
    }
}
int census(int depth){
    quick_menu=true;
    I64 edges[]={0,scale/256,scale/64,scale/32,rat(1,14).hi,rat(1,3).hi};
    std::uint64_t open=0,outer=0,signed_cells=0,ruled=0;
    for(int band=0;band<5;++band)for(int head=0;head<32;++head){
        Census c;
        census_visit({I::box(head*(scale/32),(head+1)*(scale/32)),interval(-1,1),
                      interval(0,1),I::box(edges[band],edges[band+1])},depth,c);
        outer+=c.outer;signed_cells+=c.signed_cells;ruled+=c.ruled;
        for(int sign=0;sign<2;++sign){
            const auto& h=c.signs[sign];open+=h.count;
            if(!h.count)continue;
            std::cout<<"HULL "<<band<<" "<<head<<" "<<(sign?1:-1)<<" "<<h.count;
            for(I a:h.axes)std::cout<<" "<<a.lo<<" "<<a.hi;
            std::cout<<"\n";
        }
    }
    if(open+ruled!=signed_cells)throw std::logic_error("census accounting");
    std::cout<<"CENSUS "<<(open?"INCOMPLETE":"COVERED")<<" outer="<<outer<<" signed="<<signed_cells
             <<" ruled="<<ruled<<" open="<<open<<"\n";
    return open?1:0;
}

// Direct one- and two-coordinate spectral covers for n=3 and n=4.
bool small_visit(I m,I b,int depth){
    ++cells;depth_max=std::max(depth,depth_max);
    I A=1-sq(m),sum=0-m;
    if(small_n==4){
        if(sq(b).lo>sq(m).hi){++empty;return true;}
        A=A-sq(b);sum=sum-b;
    }
    I disc=2*A-sq(sum);
    if(disc.hi<0){++empty;return true;}
    I high=(sum+root(disc))/2,low=(sum-root(disc))/2;
    I64 cap=small_n==4?std::max(-b.lo,b.hi):m.hi;
    if(!tighten(high,I::box(-cap,cap)) || !tighten(low,I::box(-cap,cap))){++empty;return true;}
    if(small_n==3){b=low;actual={m,low,high,I(0)};}
    else actual={m,b,high,low};
    I p=0,h=0;
    for(int i=0;i<small_n;++i){I r=sq(actual[i]);p=p+r*actual[i];h=h+sq(r);}
    if(small_n==4){
        I cd=(sq(sum)-A)/2;
        if(!tighten(p,3*(m+b)*(cd-m*b)) ||
           !tighten(h,sq(sq(m)+sq(b))+sq(A)-2*(sq(m*b)+sq(cd)))){++empty;return true;}
    }
    if(small_n==4 && (m.hi-m.lo>scale/8 || b.hi-b.lo>scale/8)){
        if(depth>=depth_limit)return false;
        if(m.hi-m.lo>b.hi-b.lo){I64 mid=m.lo+(m.hi-m.lo)/2;
            return small_visit(I::box(m.lo,mid),b,depth+1) && small_visit(I::box(mid,m.hi),b,depth+1);}
        I64 mid=b.lo+(b.hi-b.lo)/2;
        return small_visit(m,I::box(b.lo,mid),depth+1) && small_visit(m,I::box(mid,b.hi),depth+1);
    }
    Spectrum s;
    if(!prepare({m,p,h,rat(1,small_n)},s) || !condition(s,b)){++empty;return true;}
    build_small_row();
    if(close_box(s)){++leaves;return true;}
    if(depth>=depth_limit || (m.hi-m.lo<=1 && (small_n==3 || b.hi-b.lo<=1))){
        group_bounds.clear();save_groups=true;diagnose=true;diagnostic_best=std::numeric_limits<I64>::max();
        bool yes=close_box(s);diagnose=false;
        yes=yes || try_local_witnesses(s) || try_cubic(s) || try_quartic(s) || mix_groups();
        save_groups=false;
        if(yes){++leaves;return true;}
        std::cerr<<"small survivor";for(int i=0;i<small_n;++i)std::cerr<<" ["<<actual[i].lo<<","<<actual[i].hi<<"]";
        std::cerr<<" upper_units="<<diagnostic_best<<"\n";return false;
    }
    if(small_n==3 || m.hi-m.lo>=b.hi-b.lo){
        I64 mid=m.lo+(m.hi-m.lo)/2;if(mid==m.lo)return false;
        return small_visit(I::box(m.lo,mid),b,depth+1) && small_visit(I::box(mid,m.hi),b,depth+1);
    }
    I64 mid=b.lo+(b.hi-b.lo)/2;if(mid==b.lo)return false;
    return small_visit(m,I::box(b.lo,mid),depth+1) && small_visit(m,I::box(mid,b.hi),depth+1);
}

int parse_natural(const char* arg){
    std::string_view token(arg);
    int value=0;
    auto parsed=std::from_chars(token.begin(),token.end(),value);
    if(parsed.ec!=std::errc{} || parsed.ptr!=token.end() || value<0)
        throw std::invalid_argument("expected a nonnegative integer fitting in int");
    return value;
}
int main(int argc,char** argv) try {
    if(argc!=5 && argc!=8){std::cerr<<"usage: check-gap4 t_num t_den reciprocal_lower_tau reciprocal_upper_tau [head_lo_units head_hi_units max_depth] (0 means tau=0)\n";return 2;}
    int numerator=parse_natural(argv[1]),denominator=parse_natural(argv[2]);
    if(numerator<=0 || denominator<=0 || 8LL*numerator<3LL*denominator || numerator>=denominator)return 2;
    t=rat(numerator,denominator);
    quick_menu=(std::getenv("PMD3_QUICK32")!=nullptr);
    use_refinement=(1000LL*numerator>387LL*denominator);
    int nlo=parse_natural(argv[3]),nhi=parse_natural(argv[4]);
    if((nlo && nlo<3) || (nhi && nhi<3) || (nlo && (!nhi || nlo<nhi)))return 2;
    I tau=I::box(nlo?rat(1,nlo).lo:0,nhi?rat(1,nhi).hi:0);
    auto add=[](int numer,int percent,int eighths=0,int zeta=0){
        I L=rat(numer,10),alpha=rat(percent,100)*(4+4*L/3);
        I chi=(6+2*L)*rat(100-percent,100);
        choices.push_back({L,alpha,3+alpha/2,chi,sq(3+L)/(4*t),rat(eighths,8),I(zeta)});
    };
    add(10,100);add(0,80);add(5,70);add(15,100);add(5,90);add(8,80);add(13,90);add(2,60);
    for(int f:{10,9,8,7,6,5,4,2,0})for(int L:{0,3,6,9,12,15,18,20})add(L,10*f);
    for(int f:{65,75,85,95})for(int L:{0,2,4,6,8,10,12,15})add(L,f);
    for(int e:{-2,2,-4,4,-1,1})for(int f:{70,75,80,85,90,100})for(int L:{0,4,8,12})add(L,f,e);
    for(int f:{100,90,80,70})for(int L:{5,10,15,20,25,30,40})
        for(int e:{0,-4,4})for(int z:{0,-2,2})add(L,f,e,z);
    finite_trace=std::getenv("PMD4_FINITE_TRACE")!=nullptr;
    if(std::getenv("PMD4_CARTAN_DIM")){
        if(nlo!=nhi || (nlo!=3 && nlo!=6 && nlo!=12) || 2LL*numerator!=denominator)return 2;
        finite_n=nlo;I hh=rat(3,2*nlo),m=root(hh);
        for(int sign:{-1,1}){
            if(nlo==3 && sign>0)continue;
            LocalCount counts;
            if(local_cover({m,0,hh,rat(1,nlo),sign*m},0,counts)){
                std::cerr<<"Cartan dimension "<<nlo<<" rejected at second sign "<<sign<<"\n";return 1;
            }
        }
        std::cout<<"CARTAN n="<<nlo<<" RETAINED\n";return 0;
    }
    if(const char* dep=std::getenv("PMD4_CENSUS"))return census(std::clamp(parse_natural(dep),0,16));
    if(const char* ref=std::getenv("PMD4_FINITE_AUDIT")){
        std::istringstream in(ref);int q;if(!(in>>q) || q<0 || q>11)return 2;
        finite_n=nlo;
        std::array<I,4> r;
        for(I& z:r){I64 a,b;if(!(in>>a>>b))return 2;z=I::box(a,b);}
        I B=r[2],C=r[3];
        if(!centered_tail(q,r[0],r[1],B,C) || B.lo>r[2].lo || B.hi<r[2].hi
           || C.lo>r[3].lo || C.hi<r[3].hi)return 1;
        return 0;
    }
    if(const char* ref=std::getenv("PMD4_THIRD_AUDIT")){
        std::istringstream in(ref);std::array<I,8> v;for(I& z:v){I64 a,b;if(!(in>>a>>b))return 2;z=I::box(a,b);}
        Spectrum s;deep_moments=true;finite_n=nlo<=12?nlo:0;
        if(!prepare({v[0],v[1],v[2],v[3]},s) || !condition(s,v[4]) || !name_third(s,v[5]))return 1;
        if(s.third.P.hi<v[6].hi || s.third.N.hi<v[7].hi)return 1;
        for(int j=5;j<=8;++j){I64 a,b;if(!(in>>a>>b) || s.tail[j].lo>a || s.tail[j].hi<b)return 1;}
        return 0;
    }
    if(const char* ref=std::getenv("PMD4_AUDIT")){
        std::istringstream in(ref);std::array<I,5> box;
        for(I& axis:box){I64 a,b;if(!(in>>a>>b))return 2;axis=I::box(a,b);}
        deep_moments=true;Spectrum s;
        if(!reciprocal_hull(box[3]) || !prepare({box[0],box[1],box[2],box[3]},s) || !condition(s,box[4]))return 1;
        auto q=quartic(s);
        std::vector<I> vals={s.tail[5],s.tail[6],s.tail[7],s.tail[8],q.sum,q.phi,q.norm,q.ql,q.qn,q.qz,q.qr,q.qe,q.qg,q.xg,q.ynorm};
        for(size_t j=0;j<vals.size();++j){
            I64 a,b;if(!(in>>a>>b))return 2;
            if(vals[j].lo>a || vals[j].hi<b){std::cerr<<"audit index "<<j<<" failed\n";return 1;}
        }
        return 0;
    }
    if(const char* coords=std::getenv("PMD4_COMPARE")){
        std::istringstream in(coords);std::array<I,5> box;
        for(I& axis:box){I64 a,b;if(!(in>>a>>b))return 2;axis=I::box(a,b);}
        for(int stage=0;stage<4;++stage){
            bool full=stage==3;
            deep_moments=stage>=1;sharp_enabled=stage>=2;tensor_metric=full;
            corner_test=false;additional_filters=false;
            Spectrum s;
            if(!reciprocal_hull(box[3]) || !prepare({box[0],box[1],box[2],box[3]},s) || !condition(s,box[4])){
                std::cout<<"stage="<<stage<<" EMPTY\n";continue;
            }
            group_bounds.clear();save_groups=true;diagnose=true;
            diagnostic_best=std::numeric_limits<I64>::max();close_box(s);diagnose=false;
            try_cubic(s);try_local_witnesses(s);
            std::cout<<"stage="<<stage<<" minor_upper="<<tail_minor(s.m,s.second,s.p,s.h).hi<<" moments";for(int j=5;j<=8;++j)std::cout<<" ["<<s.tail[j].lo<<","<<s.tail[j].hi<<"]";
            std::cout<<" base="<<diagnostic_best;
            if(std::getenv("PMD4_DETAIL")){
                for(const auto& gr:group_bounds)if(*std::max_element(gr.begin(),gr.end())==diagnostic_best){
                    std::cout<<" groups="<<gr[0]<<","<<gr[1]<<","<<gr[2]<<","<<*std::max_element(gr.begin()+3,gr.end())
                             <<" L="<<midpoint(best_choice.L)<<" a="<<midpoint(best_choice.alpha)
                             <<" N/p="<<midpoint(best_choice.eta)<<" K="<<midpoint(best_choice.K);break;
                }
            }
            I64 prior=diagnostic_best;diagnostic_best=std::numeric_limits<I64>::max();
            try_quartic(s);std::cout<<" quartic="<<diagnostic_best<<" H="<<midpoint(best_choice.H);
            diagnostic_best=std::min(diagnostic_best,prior);mix_groups();
            std::cout<<" mixed="<<diagnostic_best<<"\n";
            save_groups=false;
            if(full && std::getenv("PMD4_ODD")){odd_cases(s,true);std::cout<<"\n";}
        }
        return 0;
    }
    if(std::getenv("PMD3_AUDIT"))deep_moments=true;
    if(const char* vals=std::getenv("PMD3_AUDIT")){
        bool ok=audit_spectrum(vals);
        if(!ok)std::cerr<<"FAILED rational spectral enclosure\n";
        return ok?0:1;
    }
    if(const char* box=std::getenv("PMD3_LOCAL"))return selected_box(box);
    if(std::getenv("PMD3_CARTAN")){
        if(2LL*numerator!=denominator)return 2;
        bool ok=cartan_control();
        std::cout<<"CARTAN "<<(ok?"RETAINED":"FAILED")<<"\n";return ok?0:1;
    }
    if(const char* depth=std::getenv("PMD3_RECOVER")){recover(std::clamp(std::atoi(depth),0,20));return 0;}
    if(std::getenv("PMD3_PROBES")){probes();return 0;}
    I head=interval(0,1);
    if(argc==8){head=I::box(parse_natural(argv[5]),parse_natural(argv[6]));depth_limit=parse_natural(argv[7]);}
    if(head.lo<0 || head.hi>scale || depth_limit>90)return 2;
    breadcrumb=std::getenv("PMD4_PROGRESS")!=nullptr;
    if(const char* v=std::getenv("PMD4_EXTRA"))additional_depth=std::clamp(std::atoi(v),0,24);
    auto start=std::chrono::steady_clock::now();
    bool ok;
    if(std::getenv("PMD4_SMALL")){
        if(nlo!=nhi || (nlo!=3 && nlo!=4))return 2;
        finite_n=small_n=nlo;quick_menu=true;
        if(!tighten(head,I::box(root(tau).lo,root(1-tau).hi)))ok=true;
        else ok=small_visit(head,interval(-1,1),0);
    }else if(std::getenv("PMD4_FINITE")){
        if(nlo!=nhi || nlo<3 || nlo>12)return 2;
        finite_n=nlo;quick_menu=true;
        if(const char* val=std::getenv("PMD4_SWITCH"))switch_depth=std::clamp(std::atoi(val),8,32);
        if(!tighten(head,I::box(root(tau).lo,root(1-tau).hi)))ok=true;
        else ok=finite_visit({head,interval(-1,1),interval(0,1),tau},nlo,0);
    }else ok=visit({head,interval(-1,1),interval(0,1),tau},0);
    std::cout<<(ok?"COVERED":"INCOMPLETE")<<" cells="<<cells<<" excluded="<<leaves<<" empty="<<empty<<" depth="<<depth_max<<" signed_depth="<<signed_max<<" medium="<<medium_wins<<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
    return ok?0:1;
} catch(const std::exception& error){
    std::cerr<<"INCOMPLETE: "<<error.what()<<"\n";
    return 2;
}

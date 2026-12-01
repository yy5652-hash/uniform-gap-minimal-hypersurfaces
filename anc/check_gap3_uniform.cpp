// Exhaustive interval certificate. All mathematical operations use integer endpoints.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <iomanip>
#include <limits>
#include <chrono>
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
struct Choice { I L,alpha,beta,chi,J,eta,zeta; };
I t;
std::vector<Choice> choices, local_choices;
Choice best_choice;
bool local_search=false;
struct Spectrum { I m,p,h,tau,R,rest,hrest,prest,v,w,W,cross,distinct_mass,phi_g,g_norm,phi2x; bool conditioned=false; I second, tail2,tail3,tail4,cap; };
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
// Gram matrix of the centered tail columns x,x^2, scaled by 1-count_removed*tau.
bool residual_covariance(I tau,int removed,I sum,I A,I B,I C){
    I mass=1-removed*tau;
    I aa=mass*A-tau*sq(sum),bb=mass*C-tau*sq(A),ab=mass*B-tau*sum*A;
    return aa.hi>=0 && bb.hi>=0 && sq(ab).lo<=(pos(aa)*pos(bb)).hi;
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
// Condition on the signed atom of second largest magnitude, at a different index.
bool condition(Spectrum& s,I b){
    I r=sq(b), A=s.rest-r, B=s.prest-b*r, C=s.hrest-sq(r);
    if(!tighten(A,interval(0,1)) || !tighten(C,I::box(0,minI(sq(A),r*A).hi)))return false;
    if(!residual_covariance(s.tau,2,0-s.m-b,A,B,C))return false;
    if(sq(B).lo>(A*C).hi || (2*A*C-sq(B)).lo>(A*sq(A)).hi)return false;
    I cap2=minI(r,minI(A,root(C))), cap=root(cap2);
    I f=b*b-s.p*b-s.tau, fm=s.R-s.p*s.m-s.tau;
    I left=pos(s.v-sq(fm)-sq(f));
    if(s.v.hi<(sq(fm)+sq(f)).lo)return false;
    s.W=minI(s.W,s.R*sq(fm)+r*sq(f)+cap2*left);
    I span=cap*C, fifth=I::box(-span.hi,span.hi);
    for(int sign:{-1,1}){
        I mu=cap*A+sign*B, nu=cap*B+sign*C;
        if(mu.hi<0)return false;
        if(mu.hi>0){
            I64 low=down(sq(nu).lo*scale,mu.hi)-(cap*C).hi;
            if(sign>0)fifth.lo=std::max(fifth.lo,low);else fifth.hi=std::min(fifth.hi,-low);
            if(fifth.lo>fifth.hi)return false;
        }
    }
    I sixth=I::box(0,(cap2*C).hi), mu=cap2*A-C;
    if(mu.hi<0)return false;
    if(mu.hi>0)sixth.hi-=down(sq(cap2*B-fifth).lo*scale,mu.hi);
    if(sixth.hi<0)return false;
    I m5=s.m*sq(s.R)+b*sq(r)+fifth, m6=s.R*sq(s.R)+r*sq(r)+sixth;
    I p=s.p,h=s.h,tau=s.tau;
    if(!tighten(s.cross,2*(m5-p*(h+tau))/3))return false;
    s.W=minI(s.W,pos(m6-2*p*m5+(sq(p)-2*tau)*h+2*tau*sq(p)+sq(tau)));
    s.phi_g=threehalves*s.cross-k*p*s.v;
    s.g_norm=minI(s.g_norm,pos(m6-2*k*p*m5+sq(k*p)*h-tau*sq((1-k)*p)-sq(h-k*sq(p))));
    if(!tighten(s.phi2x,m5-2*p*h+p*sq(p)))return false;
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
        if(rem.hi<0 || hrem.hi<0 || hrem.lo>sq(rem).hi || sq(prem).lo>(pos(rem)*pos(hrem)).hi)return false;
        I count=1-2*s.tau,sum=0-x-s.m;
        I aa=count*rem-s.tau*sq(sum), bb=count*hrem-s.tau*sq(rem);
        if(aa.hi<0 || bb.hi<0 || sq(count*prem-s.tau*sum*rem).lo>(pos(aa)*pos(bb)).hi)return false;
        if((2*rem*hrem-sq(prem)).lo>(rem*sq(rem)).hi)return false;
    }
    if(s.conditioned && !head && !second){
        I A=s.tail2-r, B=s.tail3-x*r, C=s.tail4-sq(r);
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
struct Triple { I sum, squares; };
void pair_bins(std::vector<Triple>& out,I atom,I support,I mass,I cubic,I quartic){
    const int bins=24;
    for(int i=0;i<bins;++i){
        I64 ran=2*support.hi;
        I u=I::box(-ran+2*ran*i/bins,-ran+2*ran*(i+1)/bins), usq=sq(u);
        I64 lo=(usq/2).lo, hi=minI(mass,root(2*quartic)).hi;
        if(lo>hi)continue;
        auto impossible=[&](I vv){
            I p3=u*(3*vv-usq)/2, p4=sq(vv)/2+usq*(vv-usq/2);
            I rest=mass-vv, f4=quartic-p4, f3=cubic-p3;
            return f4.hi<0 || f4.lo>sq(rest).hi || sq(f3).lo>(pos(rest)*pos(f4)).hi ||
                (2*rest*f4-sq(f3)).lo>(rest*sq(rest)).hi;
        };
        if(impossible(I::box(lo,hi)))continue;
        I64 left=lo,right=hi;
        for(int it=0;it<5;++it){
            I64 mid=(left+right)/2;
            if(impossible(I::box(mid,hi)))right=mid;else left=mid;
        }
        out.push_back({atom+u,sq(atom)+I::box(lo,right)});
    }
}
std::vector<Triple> triple_bins(const Spectrum& s){
    std::vector<Triple> out;
    if(!s.conditioned){
        I abs=3*s.w;
        out.push_back({I::box(-abs.hi,abs.hi),minI(s.rest,root(3*s.hrest))});
        pair_bins(out,s.m,s.w,s.rest,s.prest,s.hrest);
        return out;
    }
    I both=s.m+s.second, base=s.R+sq(s.second);
    for(int i=0;i<32;++i){
        I64 w=s.cap.hi;
        I x=I::box(-w+2*w*i/32,-w+2*w*(i+1)/32), r=sq(x);
        I A=s.tail2-r,B=s.tail3-x*r,C=s.tail4-sq(r);
        if(A.hi<0 || C.hi<0 || C.lo>sq(A).hi || sq(B).lo>(pos(A)*pos(C)).hi ||
           (2*A*C-sq(B)).lo>(A*sq(A)).hi)continue;
        out.push_back({both+x,base+r});
    }
    I three=3*s.cap;
    out.push_back({I::box(-three.hi,three.hi),minI(s.tail2,root(3*s.tail4))});
    pair_bins(out,s.m,s.cap,s.tail2,s.tail3,s.tail4);
    pair_bins(out,s.second,s.cap,s.tail2,s.tail3,s.tail4);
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
bool close_box(const Spectrum& s){
    const I m=s.m,p=s.p,tau=s.tau,v=s.v; I w=s.w;
    static std::array<Slice,2050> coords;int n=0; I64 negative_cap=0;
    if(slice(s,m,true,coords[n]))++n;
    else return true;
    if(s.conditioned){
        if(!slice(s,s.second,false,coords[n],true))return true;
        ++n;negative_cap=std::max<I64>(0,-s.second.lo);
        w=s.cap;
    }
    I64 width=std::max({m.hi-m.lo,p.hi-p.lo,s.h.hi-s.h.lo,tau.hi-tau.lo});
    const int bins=width<scale/2500?2048:width<scale/450?384:width<scale/180?128:width<scale/40?64:32;
    for(int i=0;i<bins;++i){
        I64 lo=-w.hi+2*w.hi*i/bins,hi=-w.hi+2*w.hi*(i+1)/bins;
        if(slice(s,I::box(lo,hi),false,coords[n])){++n; negative_cap=std::max(negative_cap,-lo);}
    }
    w=minI(s.w,I::box(negative_cap,negative_cap));
    std::vector<Triple> triples;
    static size_t last[2]={};
    size_t local_first=0;
    size_t& cached=local_search?local_first:last[s.conditioned];
    const auto& menu=local_search?local_choices:choices;
    for(size_t it=0;it<=menu.size();++it){
        size_t ix=it==0?cached:it-1;
        if(it>0 && ix==cached)continue;
        const Choice& c=menu[ix];
        if(!diagnose && it>0 && ix>=32)continue;
        if(!diagnose && it>0 && ((ix>=60 && width>scale/55) ||
           (ix>=110 && width>scale/160) || (c.zeta.lo!=0 && tau.hi<scale/200)))continue;
        I L=c.L,a=c.alpha,B=c.beta;
        I U=c.eta*p, linear=(a*k-L)*p+U;
        I shift=(linear+c.chi*(m-w)*half)/B;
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
        I secant=B*sq(shift)/3+c.chi*m*w;
        // The distinct-triple test (8) and every repeated-row test share this choice.
        I distinct=minI(secant,c.chi*s.distinct_mass/3+sq(linear)/(3*B));
        if((common+distinct).hi>=0 && c.chi.hi>0 && (s.conditioned || diagnose || width<scale/55)){
            if(triples.empty())triples=triple_bins(s);
            I target=linear/B;
            I64 maxcost=std::numeric_limits<I64>::min();
            for(const auto& tr:triples)
                maxcost=std::max(maxcost,(c.chi*tr.squares-B*sq(tr.sum-target)).hi);
            distinct=minI(distinct,(I::box(maxcost,maxcost)+sq(linear)/B)/3);
        }
        I64 worst=(common+distinct).hi;
        if(worst>=0 && !diagnose)continue;
        bool good=worst<0;
        for(int j=0;j<n && (good || diagnose);++j){
            const auto& z=coords[j]; I slack=pos((m-z.x)*(z.x+w));
            // Formula (9). A negative coefficient of d_l^2 contributes at most zero.
            I64 row=std::numeric_limits<I64>::max();
            auto passes=[&](I beta,I center,I constant){
                I penalty=c.J*z.r;
                if(c.zeta.lo!=0 || c.zeta.hi!=0)penalty=sq((3+L)*z.x+Z)/(4*t);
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
            if(passes(B,shift,secant-c.chi*slack/3))continue;

            for(I mix:{I(1),half,rat(1,4),rat(3,4)}){
                I bb=B-mix*c.chi/2;
                if(bb.lo<scale/16)continue;
                I ss=(linear+c.chi*((1-mix)*(m-w)-mix*z.x)/2)/bb;
                if(std::max(-ss.lo,ss.hi)>6*scale)continue;
                I constant=bb*sq(ss)/3+c.chi*((1-mix)*m*w+mix*z.r/2-(1-mix)*slack/3);
                if(passes(bb,ss,constant))break;
            }
            worst=std::max(worst,row);
            if(row>=0)good=false;
        }
        if(diagnose && worst<diagnostic_best){diagnostic_best=worst;best_choice=c;}
        if(good){cached=ix;return true;}
    }
    return false;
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
// Each successful branch covers its entire signed second-atom interval.
bool cover_second(const Spectrum& original,I b,int depth){
    Spectrum s=original;
    if(!condition(s,b))return true;
    if(close_box(s))return true;
    I64 mid=(b.lo+b.hi)/2;
    if(depth==0 || mid<=b.lo || mid>=b.hi){
        if(record_second){
            diagnostic_best=std::numeric_limits<I64>::max();diagnose=true;
            bool covered=close_box(s);diagnose=false;
            if(covered)return true;
            if(std::getenv("GAP2_POLISH") && try_local_witnesses(s))return true;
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
    if(use_refinement && depth>=20 && refined(s,depth>=38?7:3)){++leaves;return true;}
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
                 <<double(failed_second_upper)/scale<<"\n";return false;
    }
    Box right=b;b[j].hi=mid;right[j].lo=mid;
    if(focus[j]>mid)return visit(right,depth+1)&&visit(b,depth+1);
    return visit(b,depth+1)&&visit(right,depth+1);
}
int main(int argc,char** argv){
    if(argc!=5 && argc!=8){std::cerr<<"usage: check-gap3 t_num t_den reciprocal_lower_tau reciprocal_upper_tau [head_lo_units head_hi_units max_depth] (0 means tau=0)\n";return 2;}
    int numerator=std::atoi(argv[1]),denominator=std::atoi(argv[2]);
    if(numerator<=0 || denominator<=0 || 8LL*numerator<3LL*denominator || numerator>=denominator)return 2;
    t=rat(numerator,denominator);
    use_refinement=(1000LL*numerator>387LL*denominator);
    int nlo=std::atoi(argv[3]),nhi=std::atoi(argv[4]);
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
    I head=interval(0,1);
    if(argc==8){head=I::box(std::atoi(argv[5]),std::atoi(argv[6]));depth_limit=std::atoi(argv[7]);}
    auto start=std::chrono::steady_clock::now();
    bool ok=visit({head,interval(-1,1),interval(0,1),tau},0);
    std::cout<<(ok?"COVERED":"INCOMPLETE")<<" cells="<<cells<<" excluded="<<leaves<<" empty="<<empty<<" depth="<<depth_max<<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
    return ok?0:1;
}

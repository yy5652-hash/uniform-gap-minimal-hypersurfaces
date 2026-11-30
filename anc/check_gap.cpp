// Exhaustive interval certificate. All mathematical operations use integer endpoints.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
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
struct Choice { I L,alpha,beta,chi,J,eta; };
I t;
std::vector<Choice> choices;
struct Spectrum { I m,p,h,tau,R,rest,hrest,prest,v,w,W,cross,distinct_mass,phi_g,g_norm; };
bool prepare(Box b,Spectrum& s){
    auto [m,p,h,tau]=b; I R=sq(m), rest=1-R;
    if(!tighten(p,I::box(-m.hi,m.hi)) || !tighten(h,I::box(0,R.hi)))return false;
    I hrest=h-sq(R), prest=p-m*R;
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
    I cross=2*(m*sq(R)+fifth-p*(h+tau))/3;
    I cs=2*root(h*W)/3;
    if(!tighten(cross,I::box(-cs.hi,cs.hi)))return false;
    I m5=m*sq(R)+fifth, m6=R*sq(R)+I::box(0,(r2*hrest).hi);
    I phi_g=threehalves*cross-k*p*v;
    I g_norm=pos(m6-2*k*p*m5+sq(k*p)*h-tau*sq((1-k)*p)-sq(h-k*sq(p)));
    s={m,p,h,tau,R,rest,hrest,prest,v,w,W,cross,minI(1,R+root(2*hrest)),phi_g,g_norm};
    return true;
}
struct Slice {I V,base,weight,r,x,small,ratio;};
// For a non-head coordinate remove both distinguished atoms from moments 2,3,4.
bool slice(const Spectrum& s,I x,bool head,Slice& out){
    I r=sq(x),f=r-s.p*x-s.tau;
    if(!head){
        I rem=s.rest-r,hrem=s.hrest-sq(r),prem=s.prest-x*r;
        if(rem.hi<0 || hrem.hi<0 || hrem.lo>sq(rem).hi || sq(prem).lo>(pos(rem)*pos(hrem)).hi)return false;
        if((2*rem*hrem-sq(prem)).lo>(rem*sq(rem)).hi)return false;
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
std::uint64_t cells=0,leaves=0,empty=0;
int depth_max=0;
bool close_box(const Spectrum& s){
    const I m=s.m,p=s.p,tau=s.tau,v=s.v; I w=s.w;
    static std::array<Slice,2049> coords;int n=0; I64 negative_cap=0;
    if(slice(s,m,true,coords[n]))++n;
    else return true;
    I64 width=std::max({m.hi-m.lo,p.hi-p.lo,s.h.hi-s.h.lo,tau.hi-tau.lo});
    const int bins=width<scale/2500?2048:width<scale/450?384:width<scale/180?128:width<scale/40?64:32;
    for(int i=0;i<bins;++i){
        I64 lo=-w.hi+2*w.hi*i/bins,hi=-w.hi+2*w.hi*(i+1)/bins;
        if(slice(s,I::box(lo,hi),false,coords[n])){++n; negative_cap=std::max(negative_cap,-lo);}
    }
    w=minI(w,I::box(negative_cap,negative_cap));
    for(const Choice& c:choices){
        I L=c.L,a=c.alpha,B=c.beta;
        I U=c.eta*p, linear=(a*k-L)*p+U;
        I shift=(linear+c.chi*(m-w)*half)/B;
        // Collect shared occurrences of v before outward rounding. Both expressions
        // bound the spectral part of H, using the two bounds on W from section 6.
        I spectral=minI((a-(threehalves+L-sq(L)/2)/t)*v,
                       (a-(threehalves+L-sq(L)/6)/t)*v+2*sq(L)*s.W/(3*t));
        I common=2*t-1+a*(1-k)*sq(p)+spectral+(a-3-2*L)*tau
                 +tau*(6*t*tau-4*L*v-8*sq(L*v)/(3*t))/(1+4*tau);
        if(c.eta.lo!=0 || c.eta.hi!=0){
            I extra=2*L*U*s.cross+sq(U)*(1+2*s.h)/3;
            if(((sq(L)/2-threehalves-L)*v+extra).hi>0)continue;
            I change=U*p;
            common=common+extra/t-tau*change*(4+8*(2*L*v+change)/(3*t))/(1+4*tau);
        }
        I secant=B*sq(shift)/3+c.chi*m*w;
        // The distinct-triple test (8) and every repeated-row test share this choice.
        I distinct=minI(secant,c.chi*s.distinct_mass/3+sq(linear)/(3*B));
        if((common+distinct).hi>=0)continue;
        bool good=true;
        for(int j=0;j<n && good;++j){
            const auto& z=coords[j]; I slack=pos((m-z.x)*(z.x+w));
            // Formula (9). A negative coefficient of d_l^2 contributes at most zero.
            auto passes=[&](I beta,I center,I constant){
                I coeff=3*a*k-4*beta*z.weight-c.J*z.r;
                I coarse=coeff*z.V-beta*sq(z.base-center);
                I excess=minI(pos(coarse)*z.ratio,coeff*z.small)/3;
                return (common+constant+pos(excess)).hi<0;
            };
            if(passes(B,shift,secant-c.chi*slack/3))continue;
            good=false;
            if(c.chi.hi<=0)break;
            for(I mix:{I(1),half}){
                I bb=B-mix*c.chi/2;
                if(bb.lo<scale/16)continue;
                I ss=(linear+c.chi*((1-mix)*(m-w)-mix*z.x)/2)/bb;
                I constant=bb*sq(ss)/3+c.chi*((1-mix)*m*w+mix*z.r/2-(1-mix)*slack/3);
                if(passes(bb,ss,constant)){good=true;break;}
            }
        }
        if(good)return true;
    }
    return false;
}
bool visit(Box b,int depth){
    ++cells; depth_max=std::max(depth,depth_max);
    Spectrum s;
    if(!prepare(b,s)){++empty;return true;}
    if(close_box(s)){++leaves;return true;}
    int j=0; const int weights[]={3,2,3,2};
    for(int i=1;i<4;++i)if((b[i].hi-b[i].lo)*weights[i]>(b[j].hi-b[j].lo)*weights[j])j=i;
    I64 mid=(b[j].lo+b[j].hi)/2;
    if(depth>=72 || mid<=b[j].lo || mid>=b[j].hi){
        std::cerr<<"UNCOVERED";for(I w:b)std::cerr<<" ["<<double(w.lo)/scale<<","<<double(w.hi)/scale<<"]";std::cerr<<"\n";return false;
    }
    Box right=b;b[j].hi=mid;right[j].lo=mid;
    return visit(b,depth+1)&&visit(right,depth+1);
}
int main(int argc,char** argv){
    if(argc!=5){std::cerr<<"usage: check-gap t_num t_den reciprocal_lower_tau reciprocal_upper_tau (0 means tau=0)\n";return 2;}
    t=rat(std::atoi(argv[1]),std::atoi(argv[2]));
    int nlo=std::atoi(argv[3]),nhi=std::atoi(argv[4]);
    I tau=I::box(nlo?rat(1,nlo).lo:0,nhi?rat(1,nhi).hi:0);
    auto add=[](int numer,int percent,int eighths=0){
        I L=rat(numer,10),alpha=rat(percent,100)*(4+4*L/3);
        I chi=(6+2*L)*rat(100-percent,100);
        choices.push_back({L,alpha,3+alpha/2,chi,sq(3+L)/(4*t),rat(eighths,8)});
    };
    add(10,100);add(0,80);add(5,70);add(15,100);add(5,90);add(8,80);add(13,90);add(2,60);
    for(int f:{10,9,8,7,6,5,4,2,0})for(int L:{0,3,6,9,12,15,18,20})add(L,10*f);
    for(int f:{65,75,85,95})for(int L:{0,2,4,6,8,10,12,15})add(L,f);
    for(int e:{-2,2,-4,4,-1,1})for(int f:{70,75,80,85,90,100})for(int L:{0,4,8,12})add(L,f,e);
    bool ok=visit({interval(0,1),interval(-1,1),interval(0,1),tau},0);
    std::cout<<(ok?"COVERED":"INCOMPLETE")<<" cells="<<cells<<" excluded="<<leaves<<" empty="<<empty<<" depth="<<depth_max<<"\n";
    return ok?0:1;
}

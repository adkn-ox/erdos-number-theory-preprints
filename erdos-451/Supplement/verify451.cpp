// Integer verification of the three agreement bounds in the paper.
// The cap-and-center construction is due to mrigankswork (a0d0171).
// Uses scaled and translated centers and a piecewise constant density.
// Compile with g++ -O3 -std=c++17 verify451.cpp -o verify451
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Z=long long;
using Wide=__int128_t;
constexpr Z S=1000000000000LL, B=20000, D=100000, J=220015;
constexpr Z PIlo=3141592653589LL, PIhi=PIlo+1;
constexpr int grid=1000, first=20, cells=grid-first;
static Z lo[J+1],hi[J+1],inv[D+1];
static int caps[]={100,80,65,55,50,45,40,36,33,30,28,26,24,22,20,18,16,14,12,10,8,6,5,4,3,2,1};
void need(bool x){ if(!x)throw runtime_error("certificate failed"); }
Z up(Wide n,Wide d) { need(n>=0 && d>0); return (n+d-1)/d; }
int below(Z w) { // largest i <= D such that w/S <= beta^(-i)
    if(w<=inv[D])return D;
    need(w<=S);
    return int(upper_bound(inv,inv+D+1,w,greater<Z>())-inv)-1;
}
void setup(){
    lo[0]=hi[0]=S;
    for(int i=1;i<=J;++i){
        lo[i]=lo[i-1]+lo[i-1]/B;
        hi[i]=hi[i-1]+up(hi[i-1],B);
    }
    for(int i=0;i<=D;++i)inv[i]=(Wide)S*S/hi[i];
    need(hi[D]<150*S && J>=11*(B+1));
}
struct Bounds {Z low,high;};
Bounds sine(Z a,Z b){ // sin(pi*a/b), signed, times S
    a%=2*b;
    bool neg=a>b;
    if(neg)a=2*b-a;
    a=min(a,b-a);
    Z l=(Wide)PIlo*a/b,h=up((Wide)PIhi*a,b);
    Z l2=(Wide)l*l/S,h2=up((Wide)h*h,S);
    Z low=l,high=h;
    for(int i=3;i<=19;i+=2){
        l=(Wide)l*l2/(S*i*(i-1));
        h=up((Wide)h*h2,S*i*(i-1));
        if(i%4==1){low+=l;high+=h;}else{low-=h;if(i<19)high-=l;}
    }
    low=max(0LL,low);high=min(S,high);
    return neg?Bounds{-high,-low}:Bounds{low,high};
}
struct Shape{Z m,n,b;};
// Triples (100 mu, 100 nu, 100 b) by floor(100 v_p). All are checked in verify_aux.py.
constexpr Shape shapes[]={
    {60,-48,78}, // 2
    {57,-30,65}, // 3
    {57,-18,65}, // 4
    {48,-30,65}, // 5
    {48,-30,65}, // 6
    {42,-36,65}, // 7
    {36,-42,65}, // 8
    {42,-48,78}, // 9
    {33,-42,65}, // 10
    {33,-36,65}, // 11
    {30,-36,65}, // 12
    {33,-48,78}, // 13
    {33,-48,78}, // 14
    {33,-48,78}, // 15
    {30,-48,78}, // 16
    {27,-48,78}, // 17
    {27,-48,78}, // 18
    {27,-48,78}, // 19
    {24,-48,78}, // 20
    {21,-48,78}, // 21
    {18,-48,78}, // 22
    {21,-36,78}, // 23
    {18,-42,78}, // 24
    {15,-48,78}, // 25
    {15,-48,78}, // 26
    {15,-42,78}, // 27
    {18,-48,78}, // 28
    {18,-48,87}, // 29
    {15,-48,78}, // 30
    {15,-48,78}, // 31
    {18,-48,87}, // 32
    {21,-48,87}, // 33
    {21,-48,87}, // 34
    {15,-48,78}, // 35
    {15,-42,78}, // 36
    {18,-48,87}, // 37
    {18,-48,87}, // 38
    {15,-48,87}, // 39
    {15,-48,87}, // 40
    {15,-48,87}, // 41
    {15,-48,87}, // 42
    {9,-48,78}, // 43
    {12,-48,87}, // 44
    {12,-48,87}, // 45
    {12,-48,87}, // 46
    {12,-42,87}, // 47
    {12,-42,87}, // 48
    {12,-42,87}, // 49
    {18,-6,87}, // 50
    {15,-18,87}, // 51
    {12,-36,87}, // 52
    {9,-48,87}, // 53
    {9,-42,87}, // 54
    {9,-36,87}, // 55
    {9,-30,87}, // 56
    {15,6,65}, // 57
    {15,6,65}, // 58
    {6,-36,87}, // 59
    {12,6,65}, // 60
    {12,6,65}, // 61
    {12,6,65}, // 62
    {12,6,65}, // 63
    {12,12,65}, // 64
    {9,6,65}, // 65
    {9,6,42}, // 66
    {9,6,42}, // 67
    {9,6,65}, // 68
    {9,6,65}, // 69
    {9,6,42}, // 70
    {9,6,42}, // 71
    {9,6,42}, // 72
    {6,6,42}, // 73
    {6,6,42}, // 74
    {6,6,42}, // 75
    {6,6,42}, // 76
    {6,6,42}, // 77
    {6,6,42}, // 78
    {3,6,42}, // 79
    {3,6,42}, // 80
    {3,6,42}, // 81
    {3,6,42}, // 82
    {3,6,42}, // 83
    {3,6,42}, // 84
    {3,6,42}, // 85
    {3,12,42}, // 86
    {3,12,42}, // 87
    {3,12,42}, // 88
    {3,12,42}, // 89
    {3,12,42}, // 90
    {3,12,42}, // 91
    {3,12,42}, // 92
    {3,12,42}, // 93
    {3,12,42}, // 94
    {3,12,42}, // 95
    {12,6,42}, // 96
    {12,6,42}, // 97
    {12,6,42}, // 98
    {12,-12,87}, // 99
};
enum Mode{existence,counting,variance};
using List=vector<Z>;
List envelope(int i,Mode mode){
    Z b=grid+i;
    auto [m,v,k]=mode==existence ? shapes[i/10-2] : Shape{0,0,100};
    need(m>=0 && k>0 && k<101 && 100-m-v>0 && (100-m-v)*k+100*v>0);
    Z n=up(150*((100+49*m-v)*k+100*abs(v))*b,300*i*k);
    List vals{S};
    for(Z h=1;h<=n;h++){
        Z a=i*h;
        auto y=sine(a,b);
        Z num;
        if(mode==existence){
            auto z=sine(24*a,25*b);
            auto t=sine(k*a,100*b);
            Z l=k*((100+24*m-v)*y.low-25*m*z.high)+100*v*(v>=0?t.low:t.high);
            Z u=k*((100+24*m-v)*y.high-25*m*z.low)+100*v*(v>=0?t.high:t.low);
            num=up(max(abs(l),abs(u)),100*k);
        } else {
            auto z=sine(a+h,b+1);
            num=max({abs(y.low),abs(y.high),abs(z.low),abs(z.high)});
            if((2*a+b)/(2*b)!=(2*(a+h)+b+1)/(2*(b+1)))num=S;
        }
        Z val=min(S,up((Wide)num*b*S,(Wide)PIlo*a));
        if(mode!=existence){
            Z left=up((Wide)max(abs(y.low),abs(y.high))*b*S,(Wide)PIlo*a);
            val=min(val,left+up((Wide)PIhi*h*grid,2*b*(b+1)));
        }
        if(mode==variance)val=up((Wide)val*val,S);
        if(150*val>S){vals.push_back(val);vals.push_back(val);}
    }
    sort(vals.rbegin(),vals.rend());
    return vals;
}
struct Cell{
    List w;
    array<Z,size(caps)> excess{};
    Cell(int i,Mode mode):w(envelope(i,mode)){
        for(int t=0;t<int(size(caps));t++){
            Z c=caps[t]*(S/100);
            for(Z val:w){ if(val<=c)break; excess[t]+=val-c; }
        }
    }
    struct Choice {int t=0,r=20; bool shifted=false;};
    Choice selected;
    int gain(int j,const Choice &choice)const{
        int t=choice.t,r=choice.r;
        Z cap=caps[t]*(S/100), E=excess[t];
        // The denominator beta^plus - beta^(-minus) increases in both exponents.
        // The integer r here is twenty times the r in the paper.
        int plus=j*r*(40-r)/400,minus=j*r*r/400;
        Z units=up((Wide)E*S,lo[plus]-up((Wide)S*S,lo[minus]));
        int pair=(j*r+9)/10;
        Z common=pair>J?0:(Wide)E*S/(hi[pair]-S), tail=common;
        int G=0;
        if(choice.shifted){
            G=max(3,int(lower_bound(w.begin(),w.end(),cap,greater<Z>())-w.begin()));
            int off=j*(20-r)*(20-r)/(400*G);
            int loss=up(j*(20-r),10*G);
            units=up((Wide)units*S,lo[off]);
            tail=(Wide)common*S/hi[loss];
        }
        if(units>=S)return 0;
        Z n=0,s=0,s2=0,d=D;
        // Merge the two sorted lists of residual requirements.
        int left=0,right=G;
        while(true){
            Z a=(left<G && left<int(w.size()))?min(w[left],cap)-common:0;
            Z b=(right<int(w.size()))?min(w[right],cap)-tail:0;
            Z k=below(max(a,b));
            if(k>=d)break;
            if(a>b)left++;else right++;
            n++;s+=k;s2+=k*k;d=min(d,(2*j+s)/n);
        }
        Z power=d-up(n*d*d-2*d*s+s2,4*j);
        if(power<=0)return 0;
        return below(min(S,units+up((Wide)S*S,lo[power])));
    }
    int best(int j,bool refresh){
        int result=gain(j,selected);
        if(!refresh)return result;
        auto test=[&](Choice a){int value=gain(j,a);
              if(value>result){result=value;selected=a;}};
        for(int t=0;t<int(size(caps));t++){
           test({t,20,false});
           if(j<=78000 && t && excess[t]){
             for(int r:{18,16,14,12,10,8}){
                 test({t,r,false});
                 test({t,r,true});
             }
           }
        }
        return result;
    }
};
void run(Mode m,int target,int start){
    vector<Cell> set;
    for(int i=first;i<grid;i++)set.emplace_back(i,m);
    Z through=0,k=0;int j=start,last=0;
    cout << "mode " << m << "  target " << target << "/10000\n";
    for(;;){
        Z total=0;
        bool refresh=j-last>=450;
        for(auto &c:set)total+=(k?c.best(j,refresh):c.gain(j,{}));
        if(refresh&&k)last=j;
        // total/grid - (cells/grid)*radius >= target/10000*(j+radius)
        Z radius=(10000*total-(Z)grid*target*j)/(10000*cells+grid*target);
        cout<<j<<" "<<total<<" "<<radius<<" "<<j+radius<<"\n";
        if(radius<1 || (k&& j-radius>through)){
           cerr<<"failure "<<j<<" "<<(double)total/grid/j<<" "<<radius<<" "<<through<<"\n";need(false);
        }
        through=max(through,j+radius); k++;
        if(through>=(m==variance?80010:J))break;
        j=min(Z(J),through+radius/3);
    }
    cout<<"PASS mode "<<m<<"  "<<k<<" sample points\n";
}
int main(int argc,char **argv){
    setup();
    string s=argc>1?argv[1]:"all";
    if(s=="all"||s=="exist")run(existence,4002,21500);
    if(s=="all"||s=="count")run(counting,3650,24500);
    if(s=="all"||s=="variance")run(variance,4650,22000);
    need(s=="all"||s=="exist"||s=="count"||s=="variance");
    return 0;
}

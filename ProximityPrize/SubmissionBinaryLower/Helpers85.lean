import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open ubQ
set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option maxErrors 8000
theorem apB {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w)(gap:3*w<=2*r+3*i-4*v)(vv:v=1->2<=r):3*w+(-2)*r+(-3)*i+4*v<=0:=by have a7:=h.q.hv;have a9:=h.q.hr;have a8:=h.q.hi;clear * - gap eq vv a7 a9 a8;omega
theorem apC {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(hw:w<=r)(edge:2*G-i<=r\/2*G+a<=w+r):(-2)*r+2*G+(-1)*i<=0:=by have a9:=h.q.hr;have a7:=h.q.ha;have a8:=h.q.hi;clear * - edge hw a9 a7 a8;omega
theorem apD {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT):(-34)+8*k+(-4)*w+(-31)*i+a+e+(-1)*p<=0:=by have a7:=h.pay.floor;clear * - a7;omega
theorem apE {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w)(gap:3*w<=2*r+3*i-4*v)(vv:v=1->2<=r):(-3)*k+r+(-3)*i+4*v<=0:=by have a7:=h.q.hv;have a9:=h.q.hr;have a8:=h.q.hi;clear * - gap eq vv a7 a9 a8;omega
theorem apG {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(vv:v=1->2<=r):(-1)*r+2*v<=0:=by have a8:=h.q.hv;have a9:=h.q.hr;have a7:=h.q.hi;clear * - vv a8 a9 a7;omega
theorem apH (a:ℤ):let a2:=a/2;(-1)+a+(-2)*a2<=0:=by clear * -;omega
theorem apI (r e w a:ℤ):let a7:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);((a+(-2)*w+(-1)*r<=0/\((-3)+a7+(-1)*a+2*e+4*w<=0/\3+(-1)*a7+a+(-2)*e+(-4)*w<=0))\/(1+(-1)*a+2*w+r<=0/\((-3)+a7+2*e+(-1)*r+2*w<=0/\3+(-1)*a7+(-2)*e+r+(-2)*w<=0))):=by clear * -;omega
theorem apK (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let a7:=max q6 q12;let a8:=max (3*r-2*a+2*(1-e)-e+1) a7;(((-3)+(-3)*r+2*a+3*e+a7<=0/\((-3)+a8+(-3)*r+2*a+3*e<=0/\3+(-1)*a8+3*r+(-2)*a+(-3)*e<=0))\/(4+3*r+(-2)*a+(-3)*e+(-1)*a7<=0/\(a8+(-1)*a7<=0/\(-1)*a8+a7<=0))):=by clear * -;omega
theorem apL (k r e w a H G b v i:ℤ)(hi:High53 k r e w a H G b v i):(-2)+5*w+(-4)*G+(-4)*r+2*e+(-5)*i<=0:=by have src:=hi.src;have hw:=hi.hw;have a8:=hi.eq;have a9:=hi.w2;have a7:=hi.w5;clear * - hw a8 a9 a7 src;omega
theorem apM (a:ℤ):let a2:=a/2;(1+a2<=0\/(-1)*a2<=0):=by clear * -;omega
theorem apN {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT):(T<=0\/(-28)+40*k+(-20)*w+5*a+5*e+(-4)*T+10*u+48*i+(-1)*p<=0):=by have a7:=h.pay.fixed67;clear * - a7;omega
theorem apO (r w a G i:ℤ)(edge:2*G-i<=r\/2*G+a<=w+r):(2*G+(-1)*i+(-1)*r<=0\/2*G+a+(-1)*w+(-1)*r<=0):=by clear * - edge;omega
theorem apP {k r e w a H c b v i p T u z L xT:ℤ}(h:uba k r e w a H 0 c b v i p T u z L xT):((1+(-1)*T<=0\/(1+T<=0\/k+(-1)*a+2*w<=0))\/(((-2)*a+2*w+r<=0/\2+(-1)*e<=0)\/(((-2)*a+2*w+r<=0/\e<=0)\/((-2)*a+2*w+r<=0/\a+(-2)*r<=0)))):=by have a7:=h.pay.litZ;clear * - a7;unfold uct.SZ uct.Cost uct.ZeroLimit at a7;omega
theorem apQ (r e w a v i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let ab:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);let a9:=max q6 q12;let ai:=max (3*r-2*a+2*(1-e)-e+1) a9;let a7:=max ab ai;let a8:=max (3*(1-e)+v-2*i) a7;(((-3)+3*e+(-1)*v+2*i+a7<=0/\(-3)+a8+3*e+(-1)*v+2*i<=0)\/(4+(-3)*e+v+(-2)*i+(-1)*a7<=0/\a8+(-1)*a7<=0)):=by clear * -;omega
theorem apR (r e w a v i:ℤ):let a7:=max (2*r-w+1+e-a) (3*e+v-2*i);(((-1)+(-2)*r+w+2*e+a+v+(-2)*i<=0/\((-1)+a7+(-2)*r+w+(-1)*e+a<=0/\1+(-1)*a7+2*r+(-1)*w+e+(-1)*a<=0))\/(2+2*r+(-1)*w+(-2)*e+(-1)*a+(-1)*v+2*i<=0/\a7+(-3)*e+(-1)*v+2*i<=0)):=by clear * -;omega
theorem apS (k r e w v i:ℤ)(hz:Zero53 k r e w v i):((2+(-1)*v<=0\/v<=0)\/(((e<=0/\2+(-1)*r<=0)/\(w<=0/\(-1)*w<=0))\/((e<=0/\2+(-1)*r<=0)/\(w<=0/\1+(-1)*w+(-1)*k<=0)))):=by have a7:=hz.hv;clear * - a7;omega
theorem apT (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let a8:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);let ab:=max q6 q12;let a7:=max (3*r-2*a+2*(1-e)-e+1) ab;let a9:=max a8 a7;(((-1)*a8+a7<=0/\(a9+(-1)*a8<=0/\(-1)*a9+a8<=0))\/(1+a8+(-1)*a7<=0/\(a9+(-1)*a7<=0/\(-1)*a9+a7<=0))):=by clear * -;omega
theorem apU {k r e w a H c b v i p T u z L xT:ℤ}(h:uba k r e w a H 0 c b v i p T u z L xT):(T<=0\/(-28)+40*k+(-20)*w+5*a+5*e+(-4)*T+10*u+48*i+(-1)*p<=0):=by have a7:=h.pay.fixed67;clear * - a7;omega
theorem apV {k r e w a H c b v i p T u z L xT:ℤ}(h:uba k r e w a H 0 c b v i p T u z L xT):(1+(-1)*(0:ℤ)<=0\/(1+(0:ℤ)<=0\/2*w+(-2)*i+(-1)*a<=0)):=by have a7:=h.pay.tight;clear * - a7;omega
theorem apW (k r e w a H G b v i:ℤ)(hi:High53 k r e w a H G b v i):(-1)*w+2*G+a+(-1)*r<=0:=by have src:=hi.src;have hw:=hi.hw;have a8:=hi.eq;have a9:=hi.w2;have a7:=hi.w5;clear * - hw a8 a9 a7 src;omega
theorem apX (k r e w a H G b v i:ℤ)(hi:High53 k r e w a H G b v i):w+(-2)*r+(-1)*i+4*v<=0:=by have src:=hi.src;have hw:=hi.hw;have a8:=hi.eq;have a9:=hi.w2;have a7:=hi.w5;clear * - hw a8 a9 a7 src;omega
theorem apY (e v i:ℤ)(src:i+v<=e):i+v+(-1)*e<=0:=by clear * - src;omega
theorem apa :(0:ℤ)<=0:=by clear * -;omega
theorem apd {k r e w a H c b v i p T u z L xT:ℤ}(h:uba k r e w a H 0 c b v i p T u z L xT):(-34)+8*k+(-4)*w+(-31)*i+a+e+(-1)*p<=0:=by have a7:=h.pay.floor;clear * - a7;omega
theorem ape (k r e w a H G b v i:ℤ)(hi:High53 k r e w a H G b v i):w+(-2)*G+(-1)*a+r<=0:=by have src:=hi.src;have hw:=hi.hw;have a8:=hi.eq;have a9:=hi.w2;have a7:=hi.w5;clear * - hw a8 a9 a7 src;omega
theorem apg (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;13+(-1)*a+(-12)*w+8*r+(-13)*e+i+(-6)*q6<=0:=by clear * -;omega
theorem aph (k r e w a H G b v i:ℤ)(hi:High53 k r e w a H G b v i):1+r+(-1)*w<=0:=by have src:=hi.src;have hw:=hi.hw;have a8:=hi.eq;have a9:=hi.w2;have a7:=hi.w5;clear * - hw a8 a9 a7 src;omega
theorem api (a:ℤ):let a2:=a/2;(-1)*a+2*a2<=0:=by clear * -;omega
theorem apj (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;(-18)+6*q6+a+12*w+(-8)*r+13*e+(-1)*i<=0:=by clear * -;omega
theorem apk (r e w a v i:ℤ):let a7:=max (2*r-w+1+e-a) (3*e+v-2*i);(((-1)+(-2)*r+w+2*e+a+v+(-2)*i<=0/\(-1)+a7+(-2)*r+w+(-1)*e+a<=0)\/(2+2*r+(-1)*w+(-2)*e+(-1)*a+(-1)*v+2*i<=0/\a7+(-3)*e+(-1)*v+2*i<=0)):=by clear * -;omega
theorem apl (r w:ℤ)(hw:w<=r):w+(-1)*r<=0:=by clear * - hw;omega
theorem apm (r e w a:ℤ):let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;(-17)+6*q12+2*a+10*w+(-8)*r+13*e<=0:=by clear * -;omega
theorem apn (k r w:ℤ)(eq:k=r-w):(-1)*k+r+(-1)*w<=0:=by clear * - eq;omega
theorem apo (k r w:ℤ)(eq:k=r-w):k+(-1)*r+w<=0:=by clear * - eq;omega
theorem app {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w)(gap:3*w<=2*r+3*i-4*v)(vv:v=1->2<=r):(-1)*r+(-1)*i+w<=0:=by have a7:=h.q.hv;have a9:=h.q.hr;have a8:=h.q.hi;clear * - gap eq vv a7 a9 a8;omega
theorem apq (r e w a:ℤ):let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;12+(-2)*a+(-10)*w+8*r+(-13)*e+(-6)*q12<=0:=by clear * -;omega
theorem apr (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let a7:=max q6 q12;(((-1)*q6+q12<=0/\(a7+(-1)*q6<=0/\(-1)*a7+q6<=0))\/(1+q6+(-1)*q12<=0/\a7+(-1)*q12<=0)):=by clear * -;omega
theorem aps (k r e w a H G b v i:ℤ)(hi:High53 k r e w a H G b v i):i+v+(-1)*e<=0:=by have src:=hi.src;clear * - src;omega
theorem apu :(-1)*(0:ℤ)<=0:=by clear * -;omega
theorem apz {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT):((-34)+8*k+(-4)*w+(-31)*i<=0\/(-104)+40*k+(-20)*w+(-155)*i+(-40)*r+(-3)*p+(-24)*T+(-12)*u<=0):=by have a7:=h.pay.large;clear * - a7;omega
theorem ap0 (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let a7:=max q6 q12;((a7+(-1)*q6<=0/\(-1)*a7+q6<=0)\/(1+q6+(-1)*q12<=0/\a7+(-1)*q12<=0)):=by clear * -;omega
theorem ap1 (L:ℤ)(hl:0<=L):(-1)*L<=0:=by clear * - hl;omega
theorem ap2 (k r w:ℤ):let a7:=min 0 (4*(k-r+w));(((-1)*k+r+(-1)*w<=0/\(-1)*a7<=0)\/(1+k+(-1)*r+w<=0/\(-1)*a7+4*k+(-4)*r+4*w<=0)):=by clear * -;omega
theorem ap3 (k:ℤ):(1+k<=0\/(-1)*k<=0):=by clear * -;omega
theorem ap4 (k r w:ℤ):let a7:=min 0 (4*(k-r+w));((-1)*a7<=0\/(1+k+(-1)*r+w<=0/\(-1)*a7+4*k+(-4)*r+4*w<=0)):=by clear * -;omega
theorem apAB {k r e w a H c b v i p T u z L xT:ℤ}(h:uba k r e w a H 0 c b v i p T u z L xT):((1+(-1)*T<=0\/(1+T<=0\/k+(-1)*a+2*w<=0))\/(((-2)*a+2*w+r<=0/\2+(-1)*e<=0)\/((-2)*a+2*w+r<=0\/((-2)*a+2*w+r<=0/\a+(-2)*r<=0)))):=by have a7:=h.pay.litZ;clear * - a7;unfold uct.SZ uct.Cost uct.ZeroLimit at a7;omega
theorem apAE {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT):(T<=0\/40*k+(-20)*w+5*a+5*e+(-18)*T+10*u+(-1)*p<=0):=by have a7:=h.pay.fixed;clear * - a7;omega
theorem apAK (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let a7:=max q6 q12;let a8:=max (3*r-2*a+2*(1-e)-e+1) a7;(((-3)+(-3)*r+2*a+3*e+a7<=0/\((-3)+a8+(-3)*r+2*a+3*e<=0/\3+(-1)*a8+3*r+(-2)*a+(-3)*e<=0))\/(4+3*r+(-2)*a+(-3)*e+(-1)*a7<=0/\a8+(-1)*a7<=0)):=by clear * -;omega
theorem apAS (T:ℤ):let a7:=max (T-2) 0;((2+(-1)*T<=0/\(-2)+(-1)*a7+T<=0)\/((-1)+T<=0/\(-1)*a7<=0)):=by clear * -;omega
theorem apAT (T:ℤ):let a7:=max (T-2) 0;((2+(-1)*T<=0/\(-2)+(-1)*a7+T<=0)\/((-1)+T<=0/\(-1)*a7<=0)):=by clear * -;omega
theorem apAX (T:ℤ):let a7:=max (T-2) 0;((2+(-1)*T<=0/\(-2)+(-1)*a7+T<=0)\/((-1)+T<=0/\(-1)*a7<=0)):=by clear * -;omega
theorem apAb (T:ℤ):let a7:=max (T-2) 0;((2+(-1)*T<=0/\(-2)+(-1)*a7+T<=0)\/((-1)+T<=0/\(-1)*a7<=0)):=by clear * -;omega
theorem apAn {k r e w a H G c b v i p T u:ℤ}(h:uba k r e w a H G c b v i p T u 0 0 0):(-34)+8*k+(-4)*w+(-31)*i+a+e+(-1)*p<=0:=by have a7:=h.pay.floor;clear * - a7;omega
theorem apBE (k r e w a H G b v i T:ℤ)(hi:EvenHigh66 k r e w a H G b v i T):(-2)+5*w+(-4)*G+(-4)*r+2*e+(-5)*i<=0:=by have src:=hi.src;have hw:=hi.hw;have a8:=hi.eq;have a9:=hi.w2;have a7:=hi.w5;clear * - hw a8 a9 a7 src;omega
theorem apBI (k r w H:ℤ)(hb:H∣4*(k-r+w)):let q_div:=4*(k-r+w)/32;(-1)*k+r+(-1)*w+8*q_div<=0:=by clear * - hb;omega
theorem apBQ (k r w H:ℤ)(hb:H∣4*(k-r+w)):let q_div:=4*(k-r+w)/128;(-1)*k+r+(-1)*w+32*q_div<=0:=by clear * - hb;omega
theorem apBU (r w v i u:ℤ):let a7:=max (2*r-w+2*i-4*v-u) 0;((-1)*a7+2*r+(-1)*u+(-1)*w+2*i+(-4)*v<=0\/1+2*r+(-1)*u+(-1)*w+2*i+(-4)*v<=0):=by clear * -;omega
theorem apBh {k r e w a H c b v i p T u:ℤ}(h:uba k r e w a H 0 c b v i p T u 0 0 0):(1+(-1)*(0:ℤ)<=0\/(1+(0:ℤ)<=0\/2*w+(-2)*i+(-1)*a<=0)):=by have a7:=h.pay.tight;clear * - a7;omega
theorem apBj {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):v+(-1)*a<=0:=by have ab:=h.q.hv.1;have a8:=h.q.hv.2;have a9:=h.q.hi;have a7:=h.q.hv1;have aj:=h.q.ha;have ai:=h.q.hr;clear * - ab a8 a9 a7 aj ai eq;omega
theorem apBq (r w v i u:ℤ):let a7:=max (2*r-w+2*i-4*v-u) 0;(((-2)*r+u+w+(-2)*i+4*v<=0/\(a7+(-2)*r+u+w+(-2)*i+4*v<=0/\(-1)*a7+2*r+(-1)*u+(-1)*w+2*i+(-4)*v<=0))\/1+2*r+(-1)*u+(-1)*w+2*i+(-4)*v<=0):=by clear * -;omega
theorem apBv (k r e w a H G b v i T:ℤ)(hi:EvenHigh66 k r e w a H G b v i T):(-1)*w+2*G+a+(-1)*r<=0:=by have src:=hi.src;have hw:=hi.hw;have a8:=hi.eq;have a9:=hi.w2;have a7:=hi.w5;clear * - hw a8 a9 a7 src;omega
theorem apBw (k r e w a H G b v i T:ℤ)(hi:EvenHigh66 k r e w a H G b v i T):w+(-2)*r+(-1)*i+4*v<=0:=by have src:=hi.src;have hw:=hi.hw;have a8:=hi.eq;have a9:=hi.w2;have a7:=hi.w5;clear * - hw a8 a9 a7 src;omega
theorem apB0 (r w a:ℤ):let q_sz:=(7*a-12*w-4*r+3)/2;2+7*a+(-12)*w+(-4)*r+(-2)*q_sz<=0:=by clear * -;omega
theorem apB2 (r w v i u:ℤ):let a7:=max (2*r-w+2*i-4*v-u) 0;((a7+(-2)*r+u+w+(-2)*i+4*v<=0/\(-1)*a7+2*r+(-1)*u+(-1)*w+2*i+(-4)*v<=0)\/1+2*r+(-1)*u+(-1)*w+2*i+(-4)*v<=0):=by clear * -;omega
theorem apB3 (k r w H:ℤ)(hb:H∣4*(k-r+w)):let q_div:=4*(k-r+w)/64;(-1)*k+r+(-1)*w+16*q_div<=0:=by clear * - hb;omega
theorem apB5 (r w a:ℤ):let q_sz:=(7*a-12*w-4*r+3)/2;(-3)+2*q_sz+(-7)*a+12*w+4*r<=0:=by clear * -;omega
theorem apB6 {k r e w a H G c b v i p T u:ℤ}(h:uba k r e w a H G c b v i p T u 0 0 0):(T<=0\/(-28)+40*k+(-20)*w+5*a+5*e+(-4)*T+10*u+48*i+(-1)*p<=0):=by have a7:=h.pay.fixed67;clear * - a7;omega
theorem apB7 {k r e w a H c b v i p T u z L xT:ℤ}(h:uba k r e w a H 0 c b v i p T u z L xT):(T<=0\/40*k+(-20)*w+5*a+5*e+(-18)*T+10*u+(-1)*p<=0):=by have a7:=h.pay.fixed;clear * - a7;omega
theorem apCA (k r e w a H G b v i T:ℤ)(hi:EvenHigh66 k r e w a H G b v i T):w+(-2)*G+(-1)*a+r<=0:=by have src:=hi.src;have hw:=hi.hw;have a8:=hi.eq;have a9:=hi.w2;have a7:=hi.w5;clear * - hw a8 a9 a7 src;omega
theorem apCK (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let a8:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);let ab:=max q6 q12;let a7:=max (3*r-2*a+2*(1-e)-e+1) ab;let a9:=max a8 a7;(((-1)*a8+a7<=0/\a9+(-1)*a8<=0)\/(1+a8+(-1)*a7<=0/\(a9+(-1)*a7<=0/\(-1)*a9+a7<=0))):=by clear * -;omega
theorem apC0 (k r w H:ℤ)(hb:H∣4*(k-r+w)):let q_div:=4*(k-r+w)/16;(-1)*k+r+(-1)*w+4*q_div<=0:=by clear * - hb;omega
theorem apD6 (r w v i u:ℤ):let a7:=max (2*r-w+2*i-4*v-u) 0;(((-2)*r+u+w+(-2)*i+4*v<=0/\(-1)*a7+2*r+(-1)*u+(-1)*w+2*i+(-4)*v<=0)\/1+2*r+(-1)*u+(-1)*w+2*i+(-4)*v<=0):=by clear * -;omega
theorem apEE (k r e w v i:ℤ)(hz:Zero53 k r e w v i):((2+(-1)*v<=0\/v<=0)\/((e<=0/\(2+(-1)*r<=0/\w<=0))\/(e<=0/\(2+(-1)*r<=0/\w<=0)))):=by have a7:=hz.hv;clear * - a7;omega
theorem apEH (k r e w H G v i:ℤ)(hb:H∣2*(k-r+w))(hg:H<=G)(src:i+v<=e)(hw:w<=r+i):(-1)*r+(-1)*i+w<=0:=by clear * - hb hw hg src;omega
theorem apEP (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let a7:=max q6 q12;(a7+(-1)*q6<=0\/(1+q6+(-1)*q12<=0/\a7+(-1)*q12<=0)):=by clear * -;omega
theorem apEU {k r e w a H c b v i p T u z L xT:ℤ}(h:uba k r e w a H 0 c b v i p T u z L xT):((1+(-1)*(0:ℤ)<=0\/(1+(0:ℤ)<=0\/1+(-1)*T<=0))\/(1+T<=0\/((-33)+8*k+(-4)*w+(-31)*i+a+e<=0\/(-104)+40*k+(-20)*w+15*a+5*e+(-40)*r+(-3)*p+(-93)*i<=0))):=by have a7:=h.pay.zero;clear * - a7;omega
theorem apEf (T:ℤ):let a7:=max (T-2) 0;(1+a7<=0\/(-1)*a7<=0):=by clear * -;omega
theorem apEp (a:ℤ):let a2:=a/2;((-1)*a2<=0\/1+a2<=0):=by clear * -;omega
theorem apEs (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let a7:=max q6 q12;let a8:=max (3*r-2*a+2*(1-e)-e+1) a7;((-3)+a8+(-3)*r+2*a+3*e<=0\/(4+3*r+(-2)*a+(-3)*e+(-1)*a7<=0/\a8+(-1)*a7<=0)):=by clear * -;omega
theorem apEv (k r e w v i:ℤ)(hz:Zero53 k r e w v i):(2+(-1)*e<=0\/(e<=0\/1+w+(-1)*r<=0)):=by have a7:=hz.gap;clear * - a7;omega
theorem apE0 (r w v i u:ℤ):let a7:=max (2*r-w+2*i-4*v-u) 0;(((-2)*r+u+w+(-2)*i+4*v<=0/\(-1)*a7+2*r+(-1)*u+(-1)*w+2*i+(-4)*v<=0)\/(1+2*r+(-1)*u+(-1)*w+2*i+(-4)*v<=0/\(-1)*a7<=0)):=by clear * -;omega
theorem apFC (k r w H:ℤ)(hb:H∣2*(k-r+w)):let q_div:=2*(k-r+w)/1024;(-1)*k+r+(-1)*w+512*q_div<=0:=by clear * - hb;omega
theorem apFD (w:ℤ):(1+w<=0\/(-1)*w<=0):=by clear * -;omega
theorem apFM (k r e w v i:ℤ)(hz:Zero53 k r e w v i):(2+(-1)*i<=0\/(i<=0\/e<=0)):=by have a7:=hz.src;clear * - a7;omega
theorem apFP (r e w a:ℤ):let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;(1+q12<=0\/(-1)*q12<=0):=by clear * -;omega
theorem apFU {k r e w a H c b v i p T u:ℤ}(h:uba k r e w a H 0 c b v i p T u 0 0 0):(-34)+8*k+(-4)*w+(-31)*i+a+e+(-1)*p<=0:=by have a7:=h.pay.floor;clear * - a7;omega
theorem apFc (k r e w v i:ℤ)(hz:Zero53 k r e w v i):((-1)*w<=0\/(-1)*w+(-1)*k<=0):=by have a7:=hz.neg;clear * - a7;omega
theorem apFd {k r e w a H c b v i p T u z L xT:ℤ}(h:uba k r e w a H 0 c b v i p T u z L xT):((-34)+8*k+(-4)*w+(-31)*i<=0\/(-104)+40*k+(-20)*w+(-155)*i+(-40)*r+(-3)*p+(-24)*T+(-12)*u<=0):=by have a7:=h.pay.large;clear * - a7;omega
theorem apFi (k r w H:ℤ)(hb:H∣2*(k-r+w)):let q_div:=2*(k-r+w)/256;(-1)*k+r+(-1)*w+128*q_div<=0:=by clear * - hb;omega
theorem apFj (k r w H:ℤ)(hb:H∣4*(k-r+w)):let q_div:=4*(k-r+w)/256;(-1)*k+r+(-1)*w+64*q_div<=0:=by clear * - hb;omega
theorem apGM (k r e w a H G b v i T:ℤ)(hi:EvenHigh66 k r e w a H G b v i T):i+v+(-1)*e<=0:=by have src:=hi.src;clear * - src;omega
theorem apGN {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):4*v+(-3)*i+b+(-2)*r+3*w<=0:=by have a7:=h.so;clear * - a7 eq;omega
theorem apGO (T:ℤ):let a7:=max (T-2) 0;((2+(-1)*T<=0/\(-2)+(-1)*a7+T<=0)\/(-1)*a7<=0):=by clear * -;omega
theorem apGU (k r e w v i:ℤ)(hz:Zero53 k r e w v i):((2+(-1)*v<=0\/v<=0)\/((e<=0/\(2+(-1)*r<=0/\(-1)*w<=0))\/(e<=0/\2+(-1)*r<=0))):=by have a7:=hz.hv;clear * - a7;omega
theorem apGV (r e w a:ℤ):let a7:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);((a+(-2)*w+(-1)*r<=0/\((-3)+a7+(-1)*a+2*e+4*w<=0/\3+(-1)*a7+a+(-2)*e+(-4)*w<=0))\/(1+(-1)*a+2*w+r<=0/\(-3)+a7+2*e+(-1)*r+2*w<=0)):=by clear * -;omega
theorem apGX (T:ℤ):let a7:=max (T-2) 0;((2+(-1)*T<=0/\(-2)+(-1)*a7+T<=0)\/(-1)*a7<=0):=by clear * -;omega
theorem apGu (r w v i u:ℤ):let a7:=max (2*r-w+2*i-4*v-u) 0;((-1)*a7+2*r+(-1)*u+(-1)*w+2*i+(-4)*v<=0\/(1+2*r+(-1)*u+(-1)*w+2*i+(-4)*v<=0/\(-1)*a7<=0)):=by clear * -;omega
theorem apHI (r e:ℤ):let r_half:=(r-e)/2;(1+r_half<=0\/(-1)*r_half<=0):=by clear * -;omega
theorem apHJ {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):(-1)*i<=0:=by have a7:=h.q.hi;clear * - a7 eq;omega
theorem apHj {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT):((G<=0\/(-1)*r+(-1)*i+w<=0)\/((-1)*r+e+2*w+(-2)*G+(-2)*i<=0\/((-33)+8*k+(-4)*w+(-31)*i+a+e<=0\/(-104)+40*k+(-10)*w+(-155)*i+(-20)*r+(-5)*a+(-3)*p+(-24)*T<=0))):=by have a7:=h.pay.mid;clear * - a7;omega
theorem apHz (k r w:ℤ):let q_div:=2*(k-r+w)/1024;(1+q_div<=0\/(-1)*q_div<=0):=by clear * -;omega
theorem apH0 (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let a7:=max q6 q12;let a8:=max (3*r-2*a+2*(1-e)-e+1) a7;(((-3)+(-3)*r+2*a+3*e+a7<=0/\(-3)+a8+(-3)*r+2*a+3*e<=0)\/(4+3*r+(-2)*a+(-3)*e+(-1)*a7<=0/\a8+(-1)*a7<=0)):=by clear * -;omega
theorem apH9 {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):(-1)*v<=0:=by have a7:=h.q.hv.1;clear * - a7 eq;omega
theorem apIL (r w v i u:ℤ):let a7:=max (2*r-w+2*i-4*v-u) 0;((-1)*a7+2*r+(-1)*u+(-1)*w+2*i+(-4)*v<=0\/1+2*r+(-1)*u+(-1)*w+2*i+(-4)*v<=0):=by clear * -;omega
theorem apIN (r e w a:ℤ):let a7:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);((a+(-2)*w+(-1)*r<=0/\(-3)+a7+(-1)*a+2*e+4*w<=0)\/(1+(-1)*a+2*w+r<=0/\(-3)+a7+2*e+(-1)*r+2*w<=0)):=by clear * -;omega
theorem apIO (k r w H:ℤ)(hb:H∣2*(k-r+w)):let q_div:=2*(k-r+w)/128;(-1)*k+r+(-1)*w+64*q_div<=0:=by clear * - hb;omega
theorem apIW {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):(-34)+8*r+(-12)*w+(-31)*i+a+e+(-1)*p<=0:=by have a7:=h.pay.floor;clear * - a7 eq;omega
theorem apIx (r e w a:ℤ):let a7:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);((a+(-2)*w+(-1)*r<=0/\(-3)+a7+(-1)*a+2*e+4*w<=0)\/(1+(-1)*a+2*w+r<=0/\((-3)+a7+2*e+(-1)*r+2*w<=0/\3+(-1)*a7+(-2)*e+r+(-2)*w<=0))):=by clear * -;omega
theorem apJA {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):(-1)+i+v<=0:=by have a7:=h.q.hv.2;clear * - a7 eq;omega
theorem apJB {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):(-1)*p<=0:=by have a7:=h.pay.pos;clear * - a7 eq;omega
theorem apJF {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):(-1)+e<=0:=by have a7:=h.q.he.2;clear * - a7 eq;omega
theorem apJH (k r w H:ℤ)(hb:H∣2*(k-r+w)):let q_div:=2*(k-r+w)/512;(-1)*k+r+(-1)*w+256*q_div<=0:=by clear * - hb;omega
theorem apJL (k r w H:ℤ)(hb:H∣2*(k-r+w)):let q_div:=2*(k-r+w)/64;(-1)*k+r+(-1)*w+32*q_div<=0:=by clear * - hb;omega
theorem apJN (k r w H:ℤ)(hb:H∣2*(k-r+w)):let q_div:=2*(k-r+w)/32;(-1)*k+r+(-1)*w+16*q_div<=0:=by clear * - hb;omega
theorem apJZ (r e w a:ℤ):let a7:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);(2+a7<=0\/(-1)+(-1)*a7<=0):=by clear * -;omega
theorem apJk (r w a:ℤ):let q_sz:=(7*a-12*w-4*r+3)/2;(1+q_sz<=0\/(-1)*q_sz<=0):=by clear * -;omega
theorem apJm (T:ℤ):let qT:=T/4;(1+qT<=0\/(-1)*qT<=0):=by clear * -;omega
theorem apJv (k r w H:ℤ)(hb:H∣4*(k-r+w)):let q_div:=4*(k-r+w)/512;(-1)*k+r+(-1)*w+128*q_div<=0:=by clear * - hb;omega
theorem apJ3 {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):b+(-1)*i<=0:=by have a7:=h.bi;clear * - a7 eq;omega
theorem apKK (k r w:ℤ):let q_div:=2*(k-r+w)/128;(1+q_div<=0\/(-1)*q_div<=0):=by clear * -;omega
theorem apKL (k r w:ℤ):let q_div:=2*(k-r+w)/512;(1+q_div<=0\/(-1)*q_div<=0):=by clear * -;omega
theorem apKO (k r w:ℤ):let q_div:=2*(k-r+w)/32;(1+q_div<=0\/(-1)*q_div<=0):=by clear * -;omega
theorem apKQ (k r w:ℤ):let q_div:=2*(k-r+w)/256;(1+q_div<=0\/(-1)*q_div<=0):=by clear * -;omega
theorem apKU (r e w a:ℤ):let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;(2+q12<=0\/(-1)+(-1)*q12<=0):=by clear * -;omega
theorem apKd (k r w H:ℤ)(hb:H∣4*(k-r+w)):let q_div:=4*(k-r+w)/1024;(-1)*k+r+(-1)*w+256*q_div<=0:=by clear * - hb;omega
theorem apLJ (G:ℤ):let mG:=G/64;let a7:=mG/2;(1+(-1)*a7<=0\/a7<=0):=by clear * -;omega
theorem apLW (k r e w v i:ℤ)(src:i+v<=e)(eq:k=r-w):i+v+(-1)*e<=0:=by clear * - src eq;omega
end ProximityPrize.SubmissionBinaryLower.ube.ubf

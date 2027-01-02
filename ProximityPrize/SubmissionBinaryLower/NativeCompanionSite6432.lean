import ProximityPrize.SubmissionBinaryLower.NativeAlphaCompanionFinite6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNonzeroScalar6432
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalPowerOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeRatio53
import ProximityPrize.SubmissionBinaryLower.Frame53Part0
import ProximityPrize.SubmissionBinaryLower.Frame53Part1
import ProximityPrize.SubmissionBinaryLower.Frame52Even
import ProximityPrize.SubmissionBinaryLower.Frame53Part4
import ProximityPrize.SubmissionBinaryLower.Frame53Part16
import ProximityPrize.SubmissionBinaryLower.Local50F
import ProximityPrize.SubmissionBinaryLower.BlockLocal50P
import ProximityPrize.SubmissionBinaryLower.Local49R
import ProximityPrize.SubmissionBinaryLower.Local49Q
import ProximityPrize.SubmissionBinaryLower.Local48R
import ProximityPrize.SubmissionBinaryLower.Local47R
import ProximityPrize.SubmissionBinaryLower.Local47T
import ProximityPrize.SubmissionBinaryLower.Local47P
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossZero41
set_option linter.all false

set_option Elab.async false

local notation:max "Q0" h:max g:max => (by clear * - h g;omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
lemma hKO{o g a y m k l R d pole₀ π₀ zd i e b H:ℤ}
  (s0:o=2*d+y)
  (B:i<=e)
  (C:H>=0)
  (D:y>=0)
  (c:(a%2)<=1)
  (f:(a%2)<=a)
  (h:m>=0)
  (j:2*(o+2*g)>=m)
  (n:k>=m-2*i)
  (p:d >=-i)
  (q:zd>=0)
  (r:4*pole₀<=π₀+1-y)
  (s:9*k-l-10*pole₀+2*a+4*d-o-3*(a%2)+31*i+3*H>=0)
  (t:17*k-l-20*pole₀+5*a+10*d-3*o-3*(a%2)+56*i-8*b+zd+2*R+4*H>=0)
  (u:π₀<=2*m+a+3*i\/π₀<=4*m+4*i-e)
  (v:4*R>=m-2*i-2*a\/2*R>=o+2*g-m-i-a)
  (w:pole₀<=0\/l=2*pole₀-o)
  (x:2*R>=2*d+2*y-2*g-2*a\/4*R>=2*y-8*g-2*a+m-2)
  (z:i=0/\b=0\/i=1/\(b=0\/b=1))
  (A:(a%2)=0\/k=-2\/k=2\/k>=6):
  0<=17*k-22*pole₀+5*a+6*d-5*(a%2)+58*i-8*b+zd+2*R+5*H:=by
 lia
lemma lRl{o g a y m k l R d pole₀ zd i e b v H:ℤ}
  (s0:o=2*d+y)
  (V:i<=e)
  (C:H+i<=1)
  (x:y<=1)
  (Q:g>=0)
  (u:(a%2)<=a)
  (S:m>=0)
  (D:2*(o+2*g)>=m)
  (z:k>=m-2*i)
  (J:2*k-3*pole₀+a+2*d-(a%2)+8*i-b+2*zd+v>=0)
  (r:10*k-2*l-10*pole₀+3*a+6*d-2*o-(a%2)+34*i-2*b+4*zd+2*v+H>=0)
  (w:3*k-5*pole₀+2*a+4*d-2*(a%2)+13*i-2*b+7*zd+3*v>=0)
  (h:l<=2*i\/l<=2*m-(o+2*g)+2*i)
  (P:a>=1\/k>=m-2*i+b)
  (f:pole₀<=0\/l=2*pole₀-o)
  (t:2*R>=2*d+2*y-2*g-2*a\/4*R>=2*y-8*g-2*a+m-2)
  (j:(a%2)=0\/(a%2)=1)
  (c:i=0/\b=0\/i=1/\(b=0\/b=1))
  (n:d=-1\/d=0\/d>=1)
  (s:zd=0\/zd>=1)
  (N:e=0\/g=0/\y=0\/g>=1/\y=1)
  (p:2*(o+2*g)>=3*m\/2*R=o+2*g-m-i-a)
  (q:g-zd=v\/g-zd=v+2)
  (M:k+2*(a%2)-4*v<=12\/k+2*(a%2)-4*v>=16)
  (A:v <=-4\/v>=0)
  (T:d<=2\/d>=3)
  (B:k+2*(a%2)-4*v<=16\/k+2*(a%2)-4*v>=20)
  (U:d<=5\/d>=6)
  (O:zd<=1\/zd>=2):
  0<=11*k-16*pole₀+4*a+8*d-2*(a%2)+40*i-4*b+8*zd+4*v:=by
 rcases f with f | f
 ·rcases c with c | c
  ·clear*-S z J f j c;lia
  ·clear*-S z J f j c;lia
 ·rcases B with B | B
  ·rcases O with O | O
   ·rcases A with A | A
    ·clear*-Q q A O;lia
    ·rcases h with h | h
     ·rcases c with c | c
      ·rcases n with n | n | n
       ·clear*-s0 C x J r w h f j c n A;lia
       ·clear*-s0 C x J r w h f j c n A;lia
       ·clear*-s0 C x u r w h f c n s A;lia
      ·rcases n with n | n | n
       ·clear*-s0 C x u r w h f c n s A;lia
       ·clear*-s0 C x u r w h f c n s A;lia
       ·clear*-s0 C x u r w h f c n s A;lia
     ·rcases j with j | j
      ·rcases p with p | p
       ·rcases c with c | c
        ·rcases n with n | n | n
         ·clear*-s0 C x z J r w h f j c n p A;lia
         ·clear*-s0 C x z J r w h f j c n p A;lia
         ·clear*-s0 C x u z r h f j c n s p A;lia
        ·clear*-s0 C x u z r w h f j c s p A;lia
       ·rcases c with c | c
        ·rcases q with q | q
         ·rcases n with n | n | n
          ·clear*-s0 x D z J h f j c n;lia
          ·clear*-s0 D z J w h f t j c n p q;lia
          ·clear*-s0 C u D r h f t j c n s p q;lia
         ·rcases M with M | M
          ·clear*-z w h f j c q M;lia
          ·rcases s with s | s
           ·clear*-s0 u D z h f t j c s p q M B U;lia
           ·clear*-s0 u D z h f t j c s p q M T B O;lia
        ·rcases q with q | q
         ·clear*-s0 C u D r w h f t j c p q;lia
         ·rcases N with N | N | N
          ·clear*-V c N;lia
          ·clear*-s N q A;lia
          ·rcases P with P | P
           ·rcases n with n | n | n
            ·clear*-s0 C x D r w h f j c n q O;lia
            ·rcases s with s | s
             ·clear*-s0 C x D r w h f j c n s q;lia
             ·clear*-s0 C r h P f t j c n s N p q;lia
            ·rcases t with t | t
             ·clear*-s0 C r w h f t j c n s N p q;lia
             ·rcases s with s | s
              ·clear*-s0 C r w h P f t j c s p q T;lia
              ·clear*-s0 C r h P f t j c n s p q;lia
           ·clear*-s0 C u D r w h P f t j c p q;lia
      ·rcases p with p | p
       ·rcases c with c | c
        ·clear*-s0 C x u z r w h f j c s p A;lia
        ·rcases s with s | s
         ·clear*-s0 C x u r w h f j c s p q A;lia
         ·clear*-s0 C x u r w h f j c s p q A;lia
       ·rcases c with c | c
        ·clear*-s0 u D z w h f t j c p q B;lia
        ·rcases M with M | M
         ·clear*-C r w f j c M;lia
         ·rcases t with t | t
          ·clear*-s0 C D r h f t j c p q M;lia
          ·clear*-s0 C u r w h f t j c p q M;lia
   ·rcases c with c | c
    ·clear*-C J r f j c B O;lia
    ·clear*-C J r f j c B O;lia
  ·rcases h with h | h
   ·rcases c with c | c
    ·clear*-s0 C x Q u J r h f j c q B;lia
    ·rcases j with j | j
     ·clear*-s0 C x Q u J r h f j c q B;lia
     ·clear*-s0 C x Q u J r h f j c q B;lia
   ·rcases p with p | p
    ·rcases c with c | c
     ·clear*-s0 x Q u z h f c p q B;lia
     ·clear*-s0 x Q u z h f c p q B;lia
    ·rcases t with t | t
     ·rcases c with c | c
      ·clear*-s0 C D z r h f t j c p q B;lia
      ·rcases j with j | j
       ·clear*-s0 C D r h f t j c p q B;lia
       ·clear*-s0 C D r h f t j c p q B;lia
     ·rcases c with c | c
      ·clear*-s0 u z h f t c p q B;lia
      ·clear*-s0 u z h f t c p q B;lia
lemma lRm{o g a y m k l R T d pole₀ zd i b v H:ℤ}
  (s0:o=2*d+y)
  (A:i>=0)
  (B:b>=0)
  (C:H>=0)
  (c:y<=1)
  (e:(a%2)<=1)
  (f:(a%2)<=a)
  (h:(a%2)<=d+y+i)
  (j:k>=m-2*i)
  (n:2*o+y-a >=-i)
  (p:l<=2*pole₀-o)
  (q:zd>=0)
  (r:4*R >=-m-2*i-2*a)
  (s:15*k-20*pole₀+3*a+6*d+2*o-(a%2)+50*i-2*b>=0)
  (t:17*k-6*l+4*a-4*(a%2)+58*i+4*zd+8*v+4*T>=0)
  (u:4*k-2*l+a+13*i+zd+2*v>=0)
  (w:v>=T-1)
  (x:4*v>=4*T+k+4*H-(o+2*g)+l-4)
  (z:pole₀<=0\/pole₀ <=-zd-R\/pole₀ <=-g-T):
  0<=4*k-2*l+a-(a%2)+14*i+zd+2*v:=by
 lia
lemma lRn{o g a y m k R T d pole₀ π₀ i e b v:ℤ}
  (s0:o=2*d+y)
  (O:i>=0)
  (A:b<=i)
  (D:i<=e)
  (N:e<=1)
  (P:m>=0)
  (r:k>=m-2*i)
  (s:2*o+y-a >=-i)
  (n:T+k+3*i>=0)
  (H:4*T >= -π₀-1)
  (J:4*R >= -π₀-1+e)
  (h:21*k-20*pole₀+6*a+4*d+68*i-4*b+8*v>=0)
  (j:2*v>=R+T-2)
  (t:π₀<=2*m+a+3*i\/π₀<=4*m+4*i-e)
  (l:4*R>=m-2*i-2*a\/2*R>=o+2*g-m-i-a)
  (M:a>=1\/k>=m-2*i+b)
  (w:2*R>=2*d+2*y-2*g-2*a\/4*R>=2*y-8*g-2*a+m-2)
  (p:y=0\/y=1)
  (u:(a%2)=0\/a>=1)
  (f:(a%2)=1\/a=0\/a>=2)
  (c:d=-1\/d=0\/d>=1)
  (B:g=0\/g>=1)
  (z:(a%2)=0\/k=-2\/k=2\/k>=6)
  (q:(a%2)=1\/k=0\/k>=4)
  (x:v-T <=-2\/v-T>=0)
  (C:v-T<=0\/v-T>=2):
  0<=6*k-3*pole₀+2*a+d+22*i-4*b+5*v:=by
 rcases u with u | u
 ·rcases q with q | q | q
  ·clear*-u q;lia
  ·rcases f with f | f | f
   ·clear*-u f;lia
   ·rcases M with M | M
    ·clear*-M f;lia
    ·rcases c with c | c | c
     ·rcases p with p | p
      ·clear*-s0 D N s p f c;lia
      ·clear*-s0 A D r s H J h j t M p f c q x;lia
     ·clear*-O A D N r n H J h j t M f c q x;lia
     ·clear*-O A D r n H J h j t M f c q x;lia
   ·rcases c with c | c | c
    ·clear*-s0 D N s p f c;lia
    ·clear*-O A D N r n J h j t f c q x;lia
    ·clear*-O A D N r n J h j t f c q x;lia
  ·rcases f with f | f | f
   ·clear*-u f;lia
   ·rcases w with w | w
    ·rcases l with l | l
     ·clear*-s0 O A P s n h j l p f q;lia
     ·clear*-s0 O A D N r s n h j l w p f q C;lia
    ·rcases M with M | M
     ·clear*-M f;lia
     ·rcases l with l | l
      ·clear*-s0 O A P s n h j l p f q;lia
      ·clear*-s0 O A s n h j l M w p f q C;lia
   ·rcases l with l | l
    ·clear*-s0 O A P s n h j l p f q;lia
    ·rcases p with p | p
     ·clear*-s0 O A r s n h j l w p f B q;lia
     ·rcases B with B | B
      ·clear*-s0 O A r s n h j l w p f B q;lia
      ·clear*-s0 O A D N r s n h j l w p f B q C;lia
 ·rcases t with t | t
  ·rcases c with c | c | c
   ·clear*-s0 D N s p u c;lia
   ·clear*-O A D N P r H J h j t u c x;lia
   ·clear*-O A D N P r n H J h j t u c x;lia
  ·rcases C with C | C
   ·rcases z with z | z | z | z
    ·rcases f with f | f | f
     ·clear*-f z;lia
     ·clear*-u f;lia
     ·rcases q with q | q | q
      ·clear*-z q;lia
      ·rcases c with c | c | c
       ·clear*-s0 D N s p f c;lia
       ·clear*-A D N r n J h j t f c q x;lia
       ·clear*-A D N r n J h j t f c q x;lia
      ·rcases l with l | l
       ·clear*-O A D r H h j t l f c q;lia
       ·rcases w with w | w
        ·clear*-s0 O A r s n h j l w p f B q C;lia
        ·clear*-s0 O A r s n h j l w p f B q C;lia
    ·rcases c with c | c | c
     ·clear*-A D N r n J h j t u c z x;lia
     ·clear*-A D N r n J h j t u c z x;lia
     ·clear*-A D N r n J h j t u c z x;lia
    ·rcases B with B | B
     ·rcases x with x | x
      ·clear*-s0 O A D r s J h j t w u B z x;lia
      ·rcases c with c | c | c
       ·clear*-s0 D N s p u c;lia
       ·clear*-s0 A D s n H h j t w p u c B z x C;lia
       ·clear*-A D n H h j t w p u c B z x;lia
     ·rcases c with c | c | c
      ·clear*-s0 D N s p u c;lia
      ·clear*-s0 O A D N r s n H h j t l p u c B z C;lia
      ·clear*-s0 O A D N r s n H h j t l u c B z;lia
    ·rcases l with l | l
     ·clear*-s0 O A D r s H h j t l p z C;lia
     ·clear*-s0 O A r s n h j l w p z C;lia
   ·rcases c with c | c | c
    ·clear*-s0 A D N r s n H h j t l w u c C;lia
    ·clear*-s0 A D N r s n H h j t l w u c C;lia
    ·clear*-s0 A D N r s n H h j t l w u c C;lia
lemma lRo{o a m k l R T d pole₀ π₀ i e b v:ℤ}
  (w:i>=0)
  (x:b<=i)
  (y:i<=e)
  (c:(a%2)<=1)
  (f:m>=0)
  (g:k>=m-2*i)
  (h:4*R >=-m-2*i-2*a)
  (j:T+k+3*i>=0)
  (n:4*R >= -π₀-1+e)
  (p:9*k-4*pole₀+3*a+2*d-(a%2)+30*i-2*b+4*v>=0)
  (q:12*k-l-6*pole₀+4*a-o-(a%2)+40*i-3*b+4*v>=0)
  (r:6*k+3*a-(a%2)+20*i-2*b+4*v>=0)
  (s:v>=R+T-1)
  (t:π₀<=2*m+a+3*i\/π₀<=4*m+4*i-e)
  (u:pole₀<=0\/l=2*pole₀-o):
  0<=9*k-4*pole₀+3*a+d-(a%2)+30*i-2*b+4*v:=by
 lia
def score(c:Bool)(t:VG)(k l pole₀ a d o z i b zd v Ex e H:ℤ):ℤ:=
 match t with
 | .even=>if c then 9*k-l-2*pole₀+3*a+3*d-2*o-z+33*i-5*b+zd+8*v else 6*k-pole₀+2*a+23*i-5*b+7*v+Ex
 | .eighth52=>if c then 9*k-l-10*pole₀+2*a+4*d-o-3*z+31*i+3*H else 17*k-l-20*pole₀+5*a+10*d-3*o-3*z+56*i-8*b+zd+2*e+4*H
 | .GW=>if c then 9*k-l-10*pole₀+2*a+4*d-o-3*z+31*i+3*H else 10*k-2*l-7*pole₀+3*a+5*d-3*o-2*z+33*i-4*b+2*zd+v+e+2*H
 | .root41=>if c then 10*k-2*l-10*pole₀+3*a+6*d-2*o-z+34*i-2*b+4*zd+2*v+H else 10*k-7*l-pole₀+4*a+9*d-7*o-2*z+39*i-6*b+10*zd+5*v
 | .bgU=>if c then 3*k-l-2*pole₀+a+4*d-2*o+9*i+zd else 3*k-l-2*pole₀+a+6*d-3*o+z+10*i-2*b+2*zd
 | .product=>if c then 12*k-l-6*pole₀+4*a-o-z+40*i-3*b+4*v else 6*k+3*a-z+20*i-2*b+4*v
 | .quotient=>if c then k-2*pole₀+a+2*d-z+6*i-2*b+4*zd+2*v else 7*k-4*l-2*pole₀+2*a+4*d-3*o+25*i-3*b+4*zd+2*v
 | .a8j=>k-l+d+5*i-b+zd+v
def ufZ(c:Bool)(t:VG)(k l pole₀ a d z i b zd v H e T:ℤ):ℤ:=
 match t with
 | .GW=>if c then 9*k-12*pole₀+2*a+4*d-2*z+30*i+2*H else 17*k-22*pole₀+5*a+6*d-5*z+58*i-8*b+zd+2*e+5*H
 | .eighth52=>if c then 7*k-2*l-5*pole₀+2*a-2*z+24*i-8*b+e else 17*k-22*pole₀+5*a+6*d-5*z+58*i-8*b+zd+2*e+5*H
 | .root41=>if c then 3*k-l-3*pole₀+2*a+2*d-3*z+13*i-b+6*zd+3*v else 11*k-16*pole₀+4*a+8*d-2*z+40*i-4*b+8*zd+4*v
 | .product=>if c then 6*k+4*a+2*d-4*z+22*i-2*b+4*v else 9*k-4*pole₀+3*a+d-z+30*i-2*b+4*v
 | .bgU=>if c then 4*k-2*l+a-z+14*i+zd+2*v else 10*k-3*l+6*a+2*d-4*z+36*i-13*b+5*zd+8*v+4*e
 | .even=>if c then 3*k-4*pole₀+2*a+2*d-4*z+12*i else 6*k-3*pole₀+2*a+d+22*i-4*b+5*v
 | _=>0
def uey(e:Bool)(f:VG)(k l s a d o c i b t R H v V:ℤ):ℤ:=
 match f with
 | .GW=>8*k-l-4*s+4*a+4*d-3*o-2*c+26*i-8*b+2*t+2*R+2*v
 | .eighth52=>22*k-9*l-10*s+9*a+14*d-12*o+69*i-30*b+t+4*R+4*H
 | .root41=>13*k-20*s+6*a+12*d-4*c+52*i-8*b+16*t+8*v
 | .even=>27*k-l-6*s+9*a+6*d-3*o-5*c+86*i+28*v
 | .product=>6*k+2*a-c+20*i-b+3*H+4*v
 | .quotient=>if e then 5*k-3*l+a+2*d-2*o+18*i-2*b+2*t+v+V else 41*k-8*l-39*s+8*a+19*d-5*o+6*c+137*i-14*b+6*t+3*v
 | .bgU=>3*k-2*l+a+2*d-o-2*c+11*i
 | _=>0
section
variable {o g a h y m k Q l R T θ g₂ j d pole₀ π₀ zd i e b:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ g₂ j d pole₀ π₀ zd i e
set_option maxHeartbeats 4500000 in
private lemma combine(p:Rows)(C:0<=b/\b<=i)
  (O:0<=g)(M:g=g₂)(yy:y=j)
  (f:e=1->y=(if 0<g then 1 else 0)/\j=(if 0<g₂ then 1 else 0))
  (w:l<=2*pole₀-o)(x:l%2=y)(V:0<=pole₀)
  (s:b=1->(a=0\/0< m)->m+1<=k+2*i)
  (r:i=0->m=0->a=3->h=1->pole₀=1->2<=k)(H:ℤ)(B:0<=H)
  (Ex:ℤ)(ex:0<=Ex)(site:e=1->i=0->0< a->1<=Ex)(S:0<=T+k+3*i)
  (F:-π₀-1+e<=4*R)
  (hc:H+i<=1)(z:H<=Ex)
  (A:b=1->a=1->k= -2->0<=R)
  (n:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (D:0< pole₀->l=2*pole₀-o):
  0<=15*k-20*pole₀+3*a+6*d+2*o-a%2+50*i-2*b/\a%2<=o-d+i /\
  ∀ (P:Bool)(t:VG)(v J W:ℤ),2*J=o-l+2*zd-2*a->2*W=k+4*H-2*a ->
   t.DJ (g-zd) J W R T v->0<=score P t k l pole₀ a d o (a%2) i b zd v Ex R H /\
   0<=ufZ P t k l pole₀ a d (a%2) i b zd v H R T:=by
 have q:b=1->a=0->m+1<=k+2*i:=fun h u=>s h (.inl u)
 have wa:a%2<=o-d+i:=by
  have hh:=p.middle
  have ha:=p.leading
  have hf:=p.factor
  have ho:=p.second_factor
  have hs:=p.source
  have N:=p.site
  clear*-hh ha hf ho hs N yy
  by_cases hz:0<a<;>lia
 refine⟨f3j p C O M yy f w x V q r,wa, ?_⟩
 intro P t v J W je we pt
 constructor
 ·cases t with
  | even =>
   obtain⟨we0,rt,go,ju,U,eq,u⟩:=pt
   have even:(k+2*a)%4=0:=by clear*-we we0;lia
   have wg:=iYx p C O M yy f w x V q r even
   have wj:=l6z p O M yy (fun e=>(f e).1) wg even n
   cases P
   ·have ha:=p.leading
    have hh:=p.middle
    have hm:=p.plane
    have hf:=p.factor
    have ho:=p.second_factor
    have hw:=p.wronskian
    have hu:=p.plane_upper
    have kd:=p.determinant
    have hy:=p.source
    have hz:=p.denominator
    have pl:=p.polar_lower
    have ft:=p.GW
    have hp:=p.quartic
    have bo:=p.leading_odd
    have hq:=p.second_wronskian
    have pc:=p.second_companion
    have N:=p.site
    have wh:=p.parity37
    let vn:ℤ:=T+U-U%2
    have de:vn=T+U-U%2:=rfl
    have vb:vn<=v:=u
    suffices wb:0<=6*k-pole₀+2*a+23*i-5*b+7*vn+Ex by
     change 0<=6*k-pole₀+2*a+23*i-5*b+7*v+Ex
     clear*-wb vb;lia
    apply lRq (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (l:=l) (R:=R) (T:=T) (d:=d) (pole₀:=pole₀) (π₀:=π₀) (zd:=zd) (i:=i) (e:=e) (b:=b) (v:=vn) (H:=H) (Ex:=Ex)
    ·clear*-ho yy;lia
    ·clear*-N;lia
    ·clear*-C;lia
    ·clear*-N;lia
    ·clear*-B;lia
    ·clear*-z;lia
    ·clear*-ha;lia
    ·clear*-ha;lia
    ·clear*-hm;lia
    ·clear*-hu hw;lia
    ·clear*-kd;lia
    ·clear*-hf hh;lia
    ·clear*-hz;lia
    ·clear*-S;lia
    ·clear*-ft;lia
    ·clear*-F;lia
    ·exact hRH (U:=U) p O M yy C (fun e=>(f e).1) w x V q r B hc ex z site S F A n even eq (show T+U-U%2<=vn from le_rfl)
    ·clear*-de eq;lia
    ·clear*-hp hm hh;lia
    ·clear*-pl hw;lia
    ·clear*-D;lia
    ·clear*-bo hw hq M ho yy;lia
    ·clear*-hy;lia
    ·clear*-ha hh hf ho hy N yy;lia
    ·have wc:=fun(h:e=1)=>(f h).1;clear*-wc N O;by_cases hg:0<g<;>simp only[hg,ite_true,ite_false] at wc<;>lia
    ·clear*-even kd N hm;lia
    ·clear*-even kd N hm;lia
    ·clear*-pc yy;lia
    ·clear*-site N ha;lia
    ·clear*-hm wh;lia
    ·clear*-C N hm s;lia
    ·clear*-B;lia
    ·clear*-B;lia
    ·clear*-B;lia
    ·clear*-de;lia
    ·clear*-ho yy je ju go;lia
    ·clear*-de;lia
    ·clear*-B;lia
   ·exact jb1 (U:=U) p O M yy C (fun e=>(f e).1) w x V s r B hc ex z site S F A n even eq u (by clear*-je ju;lia) go
  | eighth52 =>
   obtain⟨we0,_,flat,_,go,PI,til⟩:=pt
   have even:(k+2*a)%4=0:=by clear*-we we0;lia
   cases P
   ·exact cVP p O M yy C (fun e=>(f e).1) w x V s r B hc ex z site S F A n even flat go (by clear*-PI we;lia) (by clear*-til je;lia) D
   ·exact cxT p O M yy C (fun e=>(f e).1) w x V q r B hc ex z site S F A n even flat go (by clear*-PI we;lia) (by clear*-til je;lia) D
  | GW =>
   obtain⟨we0,_,flat,deep,go,PI,til⟩:=pt
   have even:(k+2*a)%4=0:=by clear*-we we0;lia
   cases P
   ·have ha:=p.leading
    have hh:=p.middle
    have hm:=p.plane
    have ho:=p.second_factor
    have hw:=p.wronskian
    have hu:=p.plane_upper
    have kd:=p.determinant
    have hy:=p.source
    have hz:=p.denominator
    have pl:=p.polar_lower
    have ft:=p.GW
    have hp:=p.quartic
    have bo:=p.leading_odd
    have hq:=p.second_wronskian
    have pc:=p.second_companion
    have N:=p.site
    let vn:ℤ:=R+T-(R-T)%8
    have de:vn=R+T-(R-T)%8:=rfl
    have vb:vn<=v:=deep
    suffices wb:0<=10*k-2*l-7*pole₀+3*a+5*d-3*o-2*(a%2)+33*i-4*b+2*zd+vn+R+2*H by
     change 0<=10*k-2*l-7*pole₀+3*a+5*d-3*o-2*(a%2)+33*i-4*b+2*zd+v+R+2*H
     clear*-wb vb;lia
    apply lRr (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (l:=l) (R:=R) (T:=T) (d:=d) (pole₀:=pole₀) (π₀:=π₀) (zd:=zd) (i:=i) (e:=e) (b:=b) (v:=vn) (H:=H)
    ·clear*-ho yy;lia
    ·clear*-N;lia
    ·clear*-B;lia
    ·clear*-hy;lia
    ·clear*-hy;lia
    ·clear*-ha;lia
    ·clear*-B;lia
    ·clear*-ha;lia
    ·clear*-wa ho yy;lia
    ·clear*-hu hw;lia
    ·clear*-kd;lia
    ·clear*-w;lia
    ·clear*-hz;lia
    ·clear*-pl hw hu hm;lia
    ·clear*-S;lia
    ·by_cases wd:0<pole₀
     ·have wf:=(pc wd).2;clear*-wf ft hz yy hy;lia
     ·clear*-wd hp N ha hy;lia
    ·clear*-ft;lia
    ·clear*-F;lia
    ·exact cxT p O M yy C (fun e=>(f e).1) w x V q r B hc ex z site S F A n even flat go (by clear*-PI we;lia) (by clear*-til je;lia) D
    ·exact cVP p O M yy C (fun e=>(f e).1) w x V s r B hc ex z site S F A n even flat go (by clear*-PI we;lia) (by clear*-til je;lia) D
    ·have c:=hRF p O M yy C (fun e=>(f e).1) w x V q r B hc ex z site S F A n even flat go (by clear*-PI we;lia) (by clear*-til je;lia) D
     linarith only[c]
    ·exact eC0 p O M yy C (fun e=>(f e).1) w x V s r B hc ex z site S F A n even flat go (by clear*-PI we;lia) (by clear*-til je;lia) D
    ·clear*-de flat;lia
    ·clear*-hp hm hh;lia
    ·clear*-pc M;lia
    ·clear*-bo hw hq M ho yy;lia
    ·clear*-N C;lia
    ·clear*-even kd hm;lia
    ·clear*-B;lia
    ·clear*-B;lia
    ·clear*-B;lia
    ·clear*-til je;lia
    ·clear*-til je go;lia
    ·clear*-de;lia
    ·clear*-de;lia
   ·exact cxT p O M yy C (fun e=>(f e).1) w x V q r B hc ex z site S F A n even flat go (by clear*-PI we;lia) (by clear*-til je;lia) D
  | root41 =>
   obtain⟨we0,flat,go,pay⟩:=pt
   have even:(k+2*a)%4=0:=by clear*-we we0;lia
   cases P
   ·have ha:=p.leading
    have hh:=p.middle
    have hm:=p.plane
    have hf:=p.factor
    have ho:=p.second_factor
    have hw:=p.wronskian
    have hu:=p.plane_upper
    have kd:=p.determinant
    have hy:=p.source
    have hz:=p.denominator
    have po:=p.polar
    have pl:=p.polar_lower
    have ft:=p.GW
    have hp:=p.quartic
    have bo:=p.leading_odd
    have hq:=p.second_wronskian
    have pc:=p.second_companion
    have N:=p.site
    let vn:ℤ:=g-zd-(g-zd)%4
    have de:vn=g-zd-(g-zd)%4:=rfl
    have vb:vn<=v:=pay
    suffices wb:0<=10*k-7*l-pole₀+4*a+9*d-7*o-2*(a%2)+39*i-6*b+10*zd+5*vn by
     change 0<=10*k-7*l-pole₀+4*a+9*d-7*o-2*(a%2)+39*i-6*b+10*zd+5*v
     clear*-wb vb;lia
    apply lRp (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (l:=l) (R:=R) (T:=T) (d:=d) (pole₀:=pole₀) (π₀:=π₀) (zd:=zd) (i:=i) (e:=e) (b:=b) (v:=vn) (H:=H)
    ·clear*-ho yy;lia
    ·clear*-N;lia
    ·clear*-C;lia
    ·clear*-N;lia
    ·clear*-B;lia
    ·clear*-hc;lia
    ·clear*-O;lia
    ·clear*-hf hh;lia
    ·clear*-w;lia
    ·clear*-pl hw hu hm;lia
    ·clear*-S;lia
    ·clear*-ft;lia
    ·exact gbw (H:=H) (Ex:=Ex) p O M yy C (fun e=>(f e).1) w x V s r B hc ex z site S F A n even flat go (show g-zd-(g-zd)%4<=vn from le_rfl)
    ·exact eCZ (H:=H) (Ex:=Ex) p O M yy C (fun e=>(f e).1) w x V q r B hc ex z site S F A n even flat go (show g-zd-(g-zd)%4<=vn from le_rfl)
    ·exact hRG (H:=H) (Ex:=Ex) p O M yy C (fun e=>(f e).1) w x V q r B hc ex z site S F A n even flat go (show g-zd-(g-zd)%4<=vn from le_rfl)
    ·exact gbx (H:=H) (Ex:=Ex) p O M yy C (fun e=>(f e).1) w x V q r B hc ex z site S F A n even flat go (show g-zd-(g-zd)%4<=vn from le_rfl)
    ·clear*-hp hm hh;lia
    ·clear*-pc M;lia
    ·clear*-bo hw hq M ho yy;lia
    ·clear*-B;lia
    ·clear*-hy;lia
    ·clear*-ha;lia
    ·clear*-ha hh hf ho hy N yy;lia
    ·clear*-hz;lia
    ·clear*-even kd N hm;lia
    ·clear*-po hw;lia
    ·clear*-kd;lia
    ·clear*-C N hm s;lia
    ·clear*-de go;lia
    ·clear*-flat de;lia
    ·clear*-de;lia
    ·clear*-even;lia
    ·clear*-B;lia
   ·exact eCZ p O M yy C (fun e=>(f e).1) w x V q r B hc ex z site S F A n even flat go pay
  | bgU =>
   obtain⟨we0,flat,go,ξ,ψ,xe,ye,lc,lv⟩:=pt
   have even:(k+2*a)%4=0:=by clear*-we we0;lia
   cases P
   ·exact jb2 p O M yy C (fun e=>(f e).1) w x V s r B hc ex z site S F A n even go
     (gbv (ξ:=ξ) (ψ:=ψ) p O M yy C (fun e=>(f e).1) w x V q r B hc ex z site S F A n even flat go (by clear*-xe we;lia) (by clear*-ye je;lia) lc lv)
   ·exact gbv (ξ:=ξ) (ψ:=ψ) p O M yy C (fun e=>(f e).1) w x V q r B hc ex z site S F A n even flat go (by clear*-xe we;lia) (by clear*-ye je;lia) lc lv
  | product =>
   have ke:k%2=0:=by clear*-we;lia
   have wg:=lun p C O M yy f w x V q r ke v pt
   cases P
   ·exact gby p O M yy C (fun e=>(f e).1) w x V s r B hc ex z site S F A n ke pt
   ·exact gbu p O M yy C (fun e=>(f e).1) w x V q r B hc ex z site S F A n ke pt
  | quotient =>
   have even:k%2=0:=by clear*-we;lia
   have b1:=itv p C O M yy f w x V q r even v pt.1 pt.2
   have b2:=luo p C O M yy f w x V q r even v pt.1 pt.2
   cases P
   ·exact jb0 p O M yy C (fun e=>(f e).1) w x V q r B hc ex z site S F A n even pt.1 pt.2
   ·exact fvS p C O M yy f w x V q r even v pt.1 pt.2
  | a8j =>
   have dw:W-W%2-J-g+zd<=v:=by
    have h:W-W%2-J-(g-zd)<=v:=pt.2.1
    clear*-h
    lia
   exact jb4 p C O M yy f w x V q r v J W H B je
    (by clear*-we;lia) pt.1 dw pt.2.2
 cases t with
 | GW =>
  obtain⟨we0,_,flat,_,go,PI,til⟩:=pt
  have even:(k+2*a)%4=0:=by clear*-we we0;lia
  cases P
  ·have ha:=p.leading
   have hh:=p.middle
   have hm:=p.plane
   have hf:=p.factor
   have ho:=p.second_factor
   have hw:=p.wronskian
   have hu:=p.plane_upper
   have kd:=p.determinant
   have hy:=p.source
   have hz:=p.denominator
   have pl:=p.polar_lower
   have ft:=p.GW
   have hp:=p.quartic
   have bo:=p.leading_odd
   have hq:=p.second_wronskian
   have pc:=p.second_companion
   have N:=p.site
   apply hKO (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (l:=l) (R:=R) (d:=d) (pole₀:=pole₀) (π₀:=π₀) (zd:=zd) (i:=i) (e:=e) (b:=b) (H:=H)
   ·clear*-ho yy;lia
   ·clear*-N;lia
   ·clear*-B;lia
   ·clear*-hy;lia
   ·clear*-B;lia
   ·clear*-ha;lia
   ·clear*-hm;lia
   ·clear*-hu hw;lia
   ·clear*-kd;lia
   ·clear*-N hy ha hf ho hh yy;lia
   ·clear*-hz;lia
   ·by_cases wd:0<pole₀
    ·have wf:=(pc wd).2;clear*-wf ft hz yy hy;lia
    ·clear*-wd hp N ha hy;lia
   ·exact cxT p O M yy C (fun e=>(f e).1) w x V q r B hc ex z site S F A n even flat go (by clear*-PI we;lia) (by clear*-til je;lia) D
   ·exact cVP p O M yy C (fun e=>(f e).1) w x V s r B hc ex z site S F A n even flat go (by clear*-PI we;lia) (by clear*-til je;lia) D
   ·clear*-hp hm hh;lia
   ·clear*-pl hw;lia
   ·clear*-D;lia
   ·clear*-bo hw hq M ho yy;lia
   ·clear*-N C;lia
   ·clear*-even kd N hm;lia
  ·have c:=hRF p O M yy C (fun e=>(f e).1) w x V q r B hc ex z site S F A n even flat go (by clear*-PI we;lia) (by clear*-til je;lia) D
   change 0<=9*k-12*pole₀+2*a+4*d-2*(a%2)+30*i+2*H
   linarith only[c]
 | eighth52 =>
  obtain⟨we0,_,flat,deep,go,PI,til⟩:=pt
  have even:(k+2*a)%4=0:=by clear*-we we0;lia
  cases P
  ·have ha:=p.leading
   have hh:=p.middle
   have hm:=p.plane
   have hf:=p.factor
   have ho:=p.second_factor
   have hw:=p.wronskian
   have hu:=p.plane_upper
   have kd:=p.determinant
   have hy:=p.source
   have hz:=p.denominator
   have pl:=p.polar_lower
   have ft:=p.GW
   have hp:=p.quartic
   have bo:=p.leading_odd
   have hq:=p.second_wronskian
   have pc:=p.second_companion
   have N:=p.site
   apply hKO (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (l:=l) (R:=R) (d:=d) (pole₀:=pole₀) (π₀:=π₀) (zd:=zd) (i:=i) (e:=e) (b:=b) (H:=H)
   ·clear*-ho yy;lia
   ·clear*-N;lia
   ·clear*-B;lia
   ·clear*-hy;lia
   ·clear*-B;lia
   ·clear*-ha;lia
   ·clear*-hm;lia
   ·clear*-hu hw;lia
   ·clear*-kd;lia
   ·clear*-N hy ha hf ho hh yy;lia
   ·clear*-hz;lia
   ·by_cases wd:0<pole₀
    ·have wf:=(pc wd).2;clear*-wf ft hz yy hy;lia
    ·clear*-wd hp N ha hy;lia
   ·exact cxT p O M yy C (fun e=>(f e).1) w x V q r B hc ex z site S F A n even flat go (by clear*-PI we;lia) (by clear*-til je;lia) D
   ·exact cVP p O M yy C (fun e=>(f e).1) w x V s r B hc ex z site S F A n even flat go (by clear*-PI we;lia) (by clear*-til je;lia) D
   ·clear*-hp hm hh;lia
   ·clear*-pl hw;lia
   ·clear*-D;lia
   ·clear*-bo hw hq M ho yy;lia
   ·clear*-N C;lia
   ·clear*-even kd N hm;lia
  ·have ha:=p.leading
   have hh:=p.middle
   have hm:=p.plane
   have hf:=p.factor
   have ho:=p.second_factor
   have hw:=p.wronskian
   have hu:=p.plane_upper
   have kd:=p.determinant
   have hy:=p.source
   have hz:=p.denominator
   have po:=p.polar
   have pl:=p.polar_lower
   have ft:=p.GW
   have hp:=p.quartic
   have bo:=p.leading_odd
   have hq:=p.second_wronskian
   have pc:=p.second_companion
   have N:=p.site
   change 0<=7*k-2*l-5*pole₀+2*a-2*(a%2)+24*i-8*b+R
   apply lRs (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (l:=l) (R:=R) (T:=T) (d:=d) (pole₀:=pole₀) (π₀:=π₀) (zd:=zd) (i:=i) (e:=e) (b:=b) (H:=H)
   ·clear*-ho yy;lia
   ·clear*-N;lia
   ·clear*-hc;lia
   ·clear*-hy;lia
   ·clear*-B;lia
   ·clear*-ha;lia
   ·clear*-wa ho yy;lia
   ·clear*-hf hh;lia
   ·clear*-w;lia
   ·clear*-hz;lia
   ·clear*-pl hw hu hm;lia
   ·clear*-S;lia
   ·clear*-ft;lia
   ·clear*-F;lia
   ·exact cVP p O M yy C (fun e=>(f e).1) w x V s r B hc ex z site S F A n even flat go (by clear*-PI we;lia) (by clear*-til je;lia) D
   ·exact i59 p O M yy even (fun e=>(f e).1) n C q A flat S F H B hc (by clear*-PI we;lia)
   ·exact eC0 p O M yy C (fun e=>(f e).1) w x V s r B hc ex z site S F A n even flat go (by clear*-PI we;lia) (by clear*-til je;lia) D
   ·clear*-hp hm hh;lia
   ·clear*-pc M;lia
   ·clear*-C N s kd hm;lia
   ·clear*-D;lia
   ·clear*-bo hw hq M ho yy;lia
   ·clear*-N C;lia
   ·clear*-even kd hm;lia
   ·have wc:=fun(h:e=1)=>(f h).1;clear*-wc N O;by_cases hg:0<g<;>simp only[hg,ite_true,ite_false] at wc<;>lia
   ·clear*-even kd N hm;lia
   ·clear*-po hw;lia
   ·clear*-x;lia
   ·clear*-B;lia
   ·clear*-til je;lia
   ·clear*-deep;lia
 | root41 =>
  obtain⟨we0,flat,go,pay⟩:=pt
  have even:(k+2*a)%4=0:=by clear*-we we0;lia
  cases P
  ·have ha:=p.leading
   have hh:=p.middle
   have hm:=p.plane
   have hf:=p.factor
   have ho:=p.second_factor
   have hw:=p.wronskian
   have hu:=p.plane_upper
   have kd:=p.determinant
   have hl:=p.OU
   have hy:=p.source
   have hz:=p.denominator
   have po:=p.polar
   have bo:=p.leading_odd
   have hq:=p.second_wronskian
   have N:=p.site
   let vn:ℤ:=g-zd-(g-zd)%4
   have de:vn=g-zd-(g-zd)%4:=rfl
   have vb:vn<=v:=pay
   suffices wb:0<=11*k-16*pole₀+4*a+8*d-2*(a%2)+40*i-4*b+8*zd+4*vn by
    change 0<=11*k-16*pole₀+4*a+8*d-2*(a%2)+40*i-4*b+8*zd+4*v
    clear*-wb vb;lia
   apply lRl (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (l:=l) (R:=R) (d:=d) (pole₀:=pole₀) (zd:=zd) (i:=i) (e:=e) (b:=b) (v:=vn) (H:=H)
   ·clear*-ho yy;lia
   ·clear*-N;lia
   ·clear*-hc;lia
   ·clear*-hy;lia
   ·clear*-O;lia
   ·clear*-ha;lia
   ·clear*-hm;lia
   ·clear*-hu hw;lia
   ·clear*-kd;lia
   ·exact gbw (H:=H) (Ex:=Ex) p O M yy C (fun e=>(f e).1) w x V s r B hc ex z site S F A n even flat go (show g-zd-(g-zd)%4<=vn from le_rfl)
   ·exact eCZ p O M yy C (fun e=>(f e).1) w x V q r B hc ex z site S F A n even flat go (show g-zd-(g-zd)%4<=vn from le_rfl)
   ·exact gbx p O M yy C (fun e=>(f e).1) w x V q r B hc ex z site S F A n even flat go (show g-zd-(g-zd)%4<=vn from le_rfl)
   ·clear*-hl hw;lia
   ·clear*-ha C N s kd;lia
   ·clear*-D;lia
   ·clear*-bo hw hq M ho yy;lia
   ·clear*-B;lia
   ·clear*-N C;lia
   ·clear*-ha hh hf ho hy N yy;lia
   ·clear*-hz;lia
   ·have wc:=fun(h:e=1)=>(f h).1;clear*-wc N O;by_cases hg:0<g<;>simp only[hg,ite_true,ite_false] at wc<;>lia
   ·clear*-po hw;lia
   ·clear*-de go;lia
   ·clear*-de even;lia
   ·clear*-de;lia
   ·clear*-B;lia
   ·clear*-de even;lia
   ·clear*-B;lia
   ·clear*-B;lia
  ·exact hRG p O M yy C (fun e=>(f e).1) w x V q r B hc ex z site S F A n even flat go pay
 | product =>
  have ke:k%2=0:=by clear*-we;lia
  cases P
  ·have hh:=p.middle
   have hm:=p.plane
   have hu:=p.plane_upper
   have kd:=p.determinant
   have pl:=p.polar_lower
   have hp:=p.quartic
   have N:=p.site
   change R+T-(R+T)%2<=v at pt
   apply lRo (o:=o) (a:=a) (m:=m) (k:=k) (l:=l) (R:=R) (T:=T) (d:=d) (pole₀:=pole₀) (π₀:=π₀) (i:=i) (e:=e) (b:=b) (v:=v)
   ·clear*-N;lia
   ·clear*-C;lia
   ·clear*-N;lia
   ·clear*-B;lia
   ·clear*-hm;lia
   ·clear*-kd;lia
   ·clear*-pl hu hm;lia
   ·clear*-S;lia
   ·clear*-F;lia
   ·exact jbZ p O M yy C (fun e=>(f e).1) w x V q r B hc ex z site S F A n ke pt
   ·exact gbu p O M yy C (fun e=>(f e).1) w x V q r B hc ex z site S F A n ke pt
   ·exact gby p O M yy C (fun e=>(f e).1) w x V s r B hc ex z site S F A n ke pt
   ·clear*-pt;lia
   ·clear*-hp hm hh;lia
   ·clear*-D;lia
  ·exact mgB p yy C ke (mgA p yy C ke S q (fun e=>(f e).1) F pt)
 | even =>
  obtain⟨we0,rt,go,ju,U,eq,u⟩:=pt
  have even:(k+2*a)%4=0:=by clear*-we we0;lia
  cases P
  ·have ha:=p.leading
   have hh:=p.middle
   have hm:=p.plane
   have hf:=p.factor
   have ho:=p.second_factor
   have hw:=p.wronskian
   have kd:=p.determinant
   have hy:=p.source
   have pl:=p.polar_lower
   have ft:=p.GW
   have hp:=p.quartic
   have bo:=p.leading_odd
   have hq:=p.second_wronskian
   have N:=p.site
   let vn:ℤ:=T+U-U%2
   have de:vn=T+U-U%2:=rfl
   have vb:vn<=v:=u
   suffices wb:0<=6*k-3*pole₀+2*a+d+22*i-4*b+5*vn by
    change 0<=6*k-3*pole₀+2*a+d+22*i-4*b+5*v
    clear*-wb vb;lia
   apply lRn (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (R:=R) (T:=T) (d:=d) (pole₀:=pole₀) (π₀:=π₀) (i:=i) (e:=e) (b:=b) (v:=vn)
   ·clear*-ho yy;lia
   ·clear*-N;lia
   ·clear*-C;lia
   ·clear*-N;lia
   ·clear*-N;lia
   ·clear*-hm;lia
   ·clear*-kd;lia
   ·clear*-hf hh;lia
   ·clear*-S;lia
   ·clear*-ft;lia
   ·clear*-F;lia
   ·exact hRH (U:=U) p O M yy C (fun e=>(f e).1) w x V q r B hc ex z site S F A n even eq (show T+U-U%2<=vn from le_rfl)
   ·clear*-de eq;lia
   ·clear*-hp hm hh;lia
   ·clear*-pl hw;lia
   ·clear*-ha C N s kd;lia
   ·clear*-bo hw hq M ho yy;lia
   ·clear*-hy;lia
   ·clear*-ha;lia
   ·clear*-ha;lia
   ·clear*-ha hh hf ho hy N yy;lia
   ·clear*-O;lia
   ·clear*-even kd N hm;lia
   ·clear*-even kd N hm;lia
   ·clear*-de;lia
   ·clear*-de;lia
  ·exact mlp (U:=U) p O M yy C (fun e=>(f e).1) w x V q r B hc ex z site S F A n even eq u
 | bgU =>
  obtain⟨we0,flat,go,ξ,ψ,xe,ye,lc,lv⟩:=pt
  have even:(k+2*a)%4=0:=by clear*-we we0;lia
  have wi:=p.wronskian
  cases P
  ·exact uDIX (ξ:=ξ) (ψ:=ψ) p O M yy C (fun e=>(f e).1) w x V q r B hc ex z site S F A n even flat go (by clear*-xe we;lia) (by clear*-ye je;lia) lc lv
  ·have ha:=p.leading
   have hh:=p.middle
   have hm:=p.plane
   have hf:=p.factor
   have ho:=p.second_factor
   have hu:=p.plane_upper
   have kd:=p.determinant
   have hy:=p.source
   have hz:=p.denominator
   have pl:=p.polar_lower
   have pc:=p.second_companion
   have N:=p.site
   apply lRm (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (l:=l) (R:=R) (T:=T) (d:=d) (pole₀:=pole₀) (zd:=zd) (i:=i) (b:=b) (v:=v) (H:=H)
   ·clear*-ho yy;lia
   ·clear*-N;lia
   ·clear*-C;lia
   ·clear*-B;lia
   ·clear*-hy;lia
   ·clear*-B;lia
   ·clear*-ha;lia
   ·clear*-wa ho yy;lia
   ·clear*-kd;lia
   ·clear*-hf hh;lia
   ·clear*-w;lia
   ·clear*-hz;lia
   ·clear*-pl hu hm;lia
   ·exact f3j p C O M yy f w x V q r
   ·exact mLj p yy M.symm O w x even S n (fun e=>(f e).1) flat go H ξ ψ B hc (by clear*-xe we;lia) (by clear*-ye je wi;lia) lc lv
   ·exact bgU p yy M.symm O w x even S n (fun e=>(f e).1) flat go H ξ ψ B hc (by clear*-xe we;lia) (by clear*-ye je wi;lia) lc lv
   ·clear*-lc;lia
   ·clear*-lv xe we ye je wi;lia
   ·clear*-pc M;lia
 | _=>exact le_rfl
set_option maxHeartbeats 22500000 in
private lemma lqW(p:Rows)(bs:0<=b/\b<=i)
  (g0:0<=g)(gg:g=g₂)(yy:y=j)
  (bmX:e=1->y=(if 0<g then 1 else 0)/\j=(if 0<g₂ then 1 else 0))
  (rel:l<=2*pole₀-o)(par:l%2=y)(z0:0<=pole₀)
  (boost48:b=1->(a=0\/0< m)->m+1<=k+2*i)
  (a4M:i=0->m=0->a=3->h=1->pole₀=1->2<=k)(H:ℤ)(hn:0<=H)
  (Ex:ℤ)(ex:0<=Ex)(site:e=1->i=0->0< a->1<=Ex)(tp:0<=T+k+3*i)
  (ro:-π₀-1+e<=4*R)
  (hc:H+i<=1)(hex:H<=Ex)
  (one:b=1->a=1->k= -2->0<=R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (OY:0< pole₀->l=2*pole₀-o)
  (tri:min (2*a+4*R) (θ-l)<=k+4*H)
  (sharper:0<g->m+i-e<=a+2*Q)
  (reduced:g=0\/zd=0)
  (ph0:l<=-o-2*(zd+R)\/l<=-o-2*(g+T))
  (ph1:-o-2*(zd+R)<=l\/zd+R>=g+T)
  (ph2:-o-2*(g+T)<=l\/g+T>=zd+R):
  0<=15*k-20*pole₀+3*a+6*d+2*o-a%2+50*i-2*b/\a%2<=o-d+i /\
  ∀ (flag:Bool)(t:VG)(v J W:ℤ),2*J=o-l+2*zd-2*a->2*W=k+4*H-2*a ->
   t.DJ (g-zd) J W R T v->(0<=score flag t k l pole₀ a d o (a%2) i b zd v Ex R H /\
   0<=ufZ flag t k l pole₀ a d (a%2) i b zd v H R T) /\
   ∀ (aux:Bool)(ww:ℤ),(t=.quotient->fvD aux R T ww) ->
   0<=uey aux t k l pole₀ a d o (a%2) i b zd R H v ww:=by
 have QZ:=combine p bs g0 gg yy bmX rel par z0 boost48 a4M H hn Ex ex site tp ro hc hex one sharp OY
 refine⟨QZ.1,QZ.2.1,?_⟩
 intro flag t v J W je we pt
 refine⟨QZ.2.2 flag t v J W je we pt,?_⟩
 intro aux ww step
 have first:=QZ.1
 have cheap:=QZ.2.1
 have lI:b=1->a=0->m+1<=k+2*i:=fun h u=>boost48 h (.inl u)
 have hi:=p.site
 have ha:=p.leading
 have hh:=p.middle
 have hm:=p.plane
 have hf:=p.factor
 have ho:=p.second_factor
 have hw:=p.wronskian
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hy:=p.source
 have hj:=p.second_source
 have hz:=p.denominator
 have pl:=p.polar_lower
 have ft:=p.GW
 have hp:=p.quartic
 have hl:=p.OU
 have hq:=p.second_wronskian
 have ke:k%2=0:=by clear*-we;omega
 have pe0:m<=a+e-i\/(a+e-i-m)%2=0:=by
  by_cases lim:m<=a+e-i
  ·exact Or.inl lim
  exact Or.inr (p.parity37 (by clear*-ha hi lim;omega) (by omega))
 have Bk:=or_iff_not_imp_left.mpr (fun nn:¬pole₀<=0=>OY (lt_of_not_ge nn))
 have pol0:2*θ>=3*m\/θ-m-i-a=2*R:=by
  by_cases lim:2*θ>=3*m
  ·exact Or.inl lim
  exact Or.inr (p.polar (by clear*-lim;omega))
 have nd:e≠1\/y=(if 0<g then 1 else 0):=or_iff_not_imp_left.mpr (fun h=>(bmX (not_not.mp h)).1)
 have bo0:b≠1\/a≠0\/m+1<=k+2*i:=by
  by_cases hb:b=1
  ·exact Or.inr (or_iff_not_imp_left.mpr (fun h=>boost48 hb (.inl (not_not.mp h))))
  exact Or.inl hb
 have bo1:b≠1\/m<=0\/m+1<=k+2*i:=by
  by_cases hb:b=1
  ·exact Or.inr (or_iff_not_imp_left.mpr (fun h=>boost48 hb (.inr (lt_of_not_ge h))))
  exact Or.inl hb
 have oo:b≠1\/a≠1\/k≠-2\/0<=R:=by
  by_cases hb:b=1
  ·by_cases ha1:a=1
   ·exact Or.inr (Or.inr (or_iff_not_imp_left.mpr fun h=>one hb ha1 (not_not.mp h)))
   exact Or.inr (Or.inl ha1)
  exact Or.inl hb
 have sc:=or_iff_not_imp_left.mpr (fun nn:¬pole₀<=0=>p.second_companion (lt_of_not_ge nn))
 have pm0:=or_iff_not_imp_left.mpr (fun nn:¬g<=0=>sharper (lt_of_not_ge nn))
 cases t with
 | a8j=>exact le_rfl
 | bgU =>
  change 0<=3*k-2*l+a+2*d-o-2*(a%2)+11*i
  apply lq7 (k:=k) (l:=l) (s:=pole₀) (a:=a) (d:=d) (o:=o) («Z»:=(a%2)) (i:=i) (b:=b) (e:=e)
  ·clear*-hi;omega
  ·clear*-bs;omega
  ·clear*-hi;omega
  ·clear*-hi;omega
  ·clear*-ho hj;omega
  ·clear*-ho yy hf hh;omega
  ·clear*-hn;omega
  ·clear*-ha;omega
  ·clear*-rel;omega
  ·clear*-cheap;omega
  ·clear*-first;omega
  ·clear*-hi;omega
  ·clear*-hi;omega
 | GW =>
  let vn:ℤ:=R+T-(R-T)%8
  have de:vn=R+T-(R-T)%8:=rfl
  obtain⟨we0,er,flat,deep,go,PI,til⟩:=pt
  have vb:vn<=v:=deep
  have can:VG.GW.DJ (g-zd) J W R T vn:=⟨we0,er,flat,le_rfl,go,PI,til⟩
  have even:(k+2*a)%4=0:=Q0 we we0
  have ar:=QZ.2.2 true .GW vn J W je we can
  have br:=QZ.2.2 false .GW vn J W je we can
  have u0:=ar.1
  have u1:=ar.2
  have u2:=br.1
  have u3:=br.2
  simp only[score,ufZ,Bool.false_eq_true,ite_true,ite_false] at u0 u1 u2 u3
  change 0<=8*k-l-4*pole₀+4*a+4*d-3*o-2*(a%2)+26*i-8*b+2*zd+2*R+2*v
  suffices cur:0<=8*k-l-4*pole₀+4*a+4*d-3*o-2*(a%2)+26*i-8*b+2*zd+2*R+2*vn by clear*-cur vb;omega
  apply lq3 (k:=k) (l:=l) (s:=pole₀) (a:=a) (d:=d) (o:=o) («Z»:=(a%2)) (i:=i) (b:=b) (t:=zd) (R:=R) (H:=H) (T:=T) (v:=vn) (g:=g) (e:=e) (m:=m) (C:=π₀) (J:=J) (W:=W)
  ·clear*-hi;omega
  ·clear*-bs;omega
  ·clear*-bs;omega
  ·clear*-hi;omega
  ·clear*-hi;omega
  ·clear*-hn;omega
  ·clear*-hc;omega
  ·clear*-ho hj;omega
  ·clear*-ho hj;omega
  ·clear*-g0;omega
  ·clear*-ha;omega
  ·clear*-ho yy hf hh;omega
  ·clear*-hn;omega
  ·clear*-hn;omega
  ·clear*-ha;omega
  ·clear*-hm;omega
  ·clear*-hu hw;omega
  ·clear*-kd;omega
  ·clear*-z0;omega
  ·clear*-hz;omega
  ·clear*-tp;omega
  ·clear*-ro;omega
  ·clear*-ft;omega
  ·clear*-rel;omega
  ·clear*-pl hu hm;omega
  ·clear*-kd hm;omega
  ·clear*-ho hj hf yy hh ha hi;omega
  ·clear*-pl hu hm;omega
  ·clear*-cheap;omega
  ·clear*-first;omega
  ·clear*-je;omega
  ·clear*-je;omega
  ·clear*-we;omega
  ·clear*-we;omega
  ·clear*-u0;omega
  ·clear*-u3;omega
  ·clear*-u1;omega
  ·clear*-u2;omega
  ·clear*-de flat;omega
  ·clear*-Bk;omega
  ·clear*-hp hf ho yy;omega
  ·clear*-hp hm hh;omega
  ·clear*-hl hw;omega
  ·clear*-pl hw;omega
  ·clear*-pol0 hw;omega
  ·clear*-nd ho yy hi g0;omega
  ·clear*-bo0 bs hi ha;omega
  ·clear*-bo1 bs hi hm;omega
  ·clear*-oo bs hi ha ke kd hm;omega
  ·clear*-pe0;omega
  ·clear*-sc gg;omega
  ·clear*-sc ho;omega
  ·clear*-sharp hw hq gg ho yy;omega
  ·clear*-pm0 hq gg;omega
  ·clear*-pe0 bs hi bo1 ke ha;omega
  ·clear*-pe0 kd ke hi;omega
  ·clear*-de flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat de;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-ke we0 even go PI til flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-ke we0 even go PI til flat;omega
  ·clear*-par yy ho we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-ke we0 even go PI til flat;omega
  ·clear*-ke we0 even go PI til flat;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-ke we0 even go PI til flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-par yy ho we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-pe0 we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-ke we0 even go PI til flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-par yy ho we0 even PI til go flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat de;omega
  ·clear*-pe0 we0 even go PI til flat;omega
  ·clear*-we0 even PI til go flat de;omega
  ·clear*-we0 even PI til go flat de;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-par yy ho we0 even PI til go flat;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-ke we0 even go PI til flat;omega
  ·clear*-ke we0 even go PI til flat;omega
  ·clear*-par yy ho we0 even PI til go flat;omega
  ·clear*-ke we0 even go PI til flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-pe0 we0 even PI til go flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-ke we0 even go PI til flat;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-ke we0 even PI til go flat de;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-ke we0 even go PI til flat;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-ke we0 even go PI til flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-pe0 we0 even PI til go flat;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-pe0 we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat de;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-ke we0 even go PI til flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-pe0 we0 even PI til go flat;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-ke we0 even PI til go flat;omega
  ·clear*-we0 even PI til go flat de;omega
  ·clear*-pe0 we0 even PI til go flat;omega
  ·clear*-we0 even go PI til flat;omega
  ·clear*-we0 even PI til go flat;omega
  ·clear*-we0 even go PI til flat;omega
 | eighth52 =>
  let vn:ℤ:=v
  have de:vn=v:=rfl
  obtain⟨we0,er,flat,deep,go,PI,til⟩:=pt
  have can:VG.eighth52.DJ (g-zd) J W R T vn:=⟨we0,er,flat,deep,go,PI,til⟩
  have even:(k+2*a)%4=0:=Q0 we we0
  have ar:=QZ.2.2 true .eighth52 vn J W je we can
  have br:=QZ.2.2 false .eighth52 vn J W je we can
  have u0:=ar.1
  have u1:=ar.2
  have u2:=br.1
  have u3:=br.2
  simp only[score,ufZ,Bool.false_eq_true,ite_true,ite_false] at u0 u1 u2 u3
  change 0<=22*k-9*l-10*pole₀+9*a+14*d-12*o+69*i-30*b+zd+4*R+4*H
  apply lq4 (k:=k) (l:=l) (s:=pole₀) (a:=a) (d:=d) (o:=o) («Z»:=(a%2)) (i:=i) (b:=b) (t:=zd) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (C:=π₀) (W:=W)
  ·clear*-bs;omega
  ·clear*-hi;omega
  ·clear*-hi;omega
  ·clear*-hn;omega
  ·clear*-hc;omega
  ·clear*-ho hj;omega
  ·clear*-ho hj;omega
  ·clear*-g0;omega
  ·clear*-ha;omega
  ·clear*-ho yy hf hh;omega
  ·clear*-hn;omega
  ·clear*-hn;omega
  ·clear*-ha;omega
  ·clear*-hm;omega
  ·clear*-hu hw;omega
  ·clear*-kd;omega
  ·clear*-z0;omega
  ·clear*-hz;omega
  ·clear*-tp;omega
  ·clear*-ro;omega
  ·clear*-ft;omega
  ·clear*-rel;omega
  ·clear*-pl hu hm;omega
  ·clear*-kd hm;omega
  ·clear*-ho hj hf yy hh ha hi;omega
  ·clear*-pl hu hm;omega
  ·clear*-first;omega
  ·clear*-we;omega
  ·clear*-we;omega
  ·clear*-u0;omega
  ·clear*-u3;omega
  ·clear*-u1;omega
  ·clear*-u2;omega
  ·clear*-Bk;omega
  ·clear*-hp hf ho yy;omega
  ·clear*-hp hm hh;omega
  ·clear*-hl hw;omega
  ·clear*-pl hw;omega
  ·clear*-pol0 hw;omega
  ·clear*-nd ho yy hi g0;omega
  ·clear*-bo0 bs hi ha;omega
  ·clear*-bo1 bs hi hm;omega
  ·clear*-oo bs hi ha ke kd hm;omega
  ·clear*-pe0;omega
  ·clear*-sc gg;omega
  ·clear*-sharp hw hq gg ho yy;omega
  ·clear*-pe0 bs hi bo1 ke ha;omega
  ·clear*-tri hw;omega
  ·clear*-ph0;omega
  ·clear*-reduced;omega
  ·clear*-we0 even PI til go flat deep;omega
  ·clear*-we0 even go PI til flat deep;omega
  ·clear*-ke we0 even PI til go flat deep;omega
  ·clear*-ke we0 even PI til go flat deep;omega
  ·clear*-ke we0 even PI til go flat deep;omega
  ·clear*-par yy ho we0 even PI til go flat deep;omega
  ·clear*-we0 even PI til go flat deep;omega
  ·clear*-we0 even PI til go flat deep;omega
  ·clear*-we0 even PI til go flat deep;omega
  ·clear*-we0 even PI til go flat deep;omega
  ·clear*-we0 even PI til go flat deep;omega
  ·clear*-ke we0 even PI til go flat deep;omega
  ·clear*-we0 even PI til go flat deep;omega
  ·clear*-we0 even PI til go flat deep;omega
  ·clear*-pe0 we0 even PI til go flat deep;omega
  ·clear*-we0 even go PI til flat deep;omega
  ·clear*-ke we0 even PI til go flat deep;omega
  ·clear*-ke we0 even PI til go flat deep;omega
  ·clear*-we0 even PI til go flat deep;omega
  ·clear*-we0 even PI til go flat deep;omega
  ·clear*-we0 even PI til go flat deep;omega
  ·clear*-we0 even go PI til flat deep;omega
  ·clear*-pe0 we0 even PI til go flat deep;omega
  ·clear*-we0 even PI til go flat deep;omega
  ·clear*-we0 even PI til go flat deep;omega
  ·clear*-pe0 we0 even PI til go flat deep;omega
  ·clear*-ke we0 even PI til go flat deep;omega
  ·clear*-we0 even PI til go flat deep;omega
  ·clear*-ke we0 even PI til go flat deep;omega
  ·clear*-we0 even PI til go flat deep;omega
  ·clear*-ke we0 even PI til go flat deep;omega
  ·clear*-we0 even PI til go flat deep;omega
  ·clear*-ke we0 even PI til go flat deep;omega
  ·clear*-ke we0 even PI til go flat deep;omega
  ·clear*-we0 even go PI til flat deep;omega
  ·clear*-we0 even PI til go flat deep;omega
  ·clear*-ke we0 even PI til go flat deep;omega
 | root41 =>
  let vn:ℤ:=g-zd-(g-zd)%4
  have de:vn=g-zd-(g-zd)%4:=rfl
  obtain⟨we0,flat,go,deep⟩:=pt
  have vb:vn<=v:=deep
  have can:VG.root41.DJ (g-zd) J W R T vn:=⟨we0,flat,go,le_rfl⟩
  have even:(k+2*a)%4=0:=Q0 we we0
  have ar:=QZ.2.2 true .root41 vn J W je we can
  have br:=QZ.2.2 false .root41 vn J W je we can
  have u0:=ar.1
  have u1:=ar.2
  have u2:=br.1
  have u3:=br.2
  simp only[score,ufZ,Bool.false_eq_true,ite_true,ite_false] at u0 u1 u2 u3
  change 0<=13*k-20*pole₀+6*a+12*d-4*(a%2)+52*i-8*b+16*zd+8*v
  suffices cur:0<=13*k-20*pole₀+6*a+12*d-4*(a%2)+52*i-8*b+16*zd+8*vn by clear*-cur vb;omega
  apply lq6 (k:=k) (l:=l) (s:=pole₀) (a:=a) (d:=d) (o:=o) («Z»:=(a%2)) (i:=i) (b:=b) (t:=zd) (R:=R) (H:=H) (T:=T) (v:=vn) (g:=g) (e:=e) (m:=m) (C:=π₀) (J:=J) (W:=W)
  ·clear*-hi;omega
  ·clear*-bs;omega
  ·clear*-bs;omega
  ·clear*-hi;omega
  ·clear*-hi;omega
  ·clear*-hn;omega
  ·clear*-hc;omega
  ·clear*-ho hj;omega
  ·clear*-ho hj;omega
  ·clear*-g0;omega
  ·clear*-ha;omega
  ·clear*-ho yy hf hh;omega
  ·clear*-hn;omega
  ·clear*-hn;omega
  ·clear*-ha;omega
  ·clear*-hm;omega
  ·clear*-hu hw;omega
  ·clear*-kd;omega
  ·clear*-z0;omega
  ·clear*-hz;omega
  ·clear*-tp;omega
  ·clear*-ft;omega
  ·clear*-rel;omega
  ·clear*-pl hu hm;omega
  ·clear*-kd hm;omega
  ·clear*-ho hj hf yy hh ha hi;omega
  ·clear*-hf hh ha hy;omega
  ·clear*-pl hu hm;omega
  ·clear*-cheap;omega
  ·clear*-first;omega
  ·clear*-je;omega
  ·clear*-je;omega
  ·clear*-we;omega
  ·clear*-we;omega
  ·clear*-u0;omega
  ·clear*-u2;omega
  ·clear*-u1;omega
  ·clear*-u3;omega
  ·clear*-de go;omega
  ·clear*-Bk;omega
  ·clear*-hp hf ho yy;omega
  ·clear*-hl hw;omega
  ·clear*-pol0 hw;omega
  ·clear*-nd ho yy hi g0;omega
  ·clear*-bo1 bs hi hm;omega
  ·clear*-pe0;omega
  ·clear*-sc gg;omega
  ·clear*-sc ho;omega
  ·clear*-sharp hw hq gg ho yy;omega
  ·clear*-pm0 hq gg;omega
  ·clear*-pe0 bs hi bo1 ke ha;omega
  ·clear*-pe0 kd ke hi;omega
  ·clear*-we0 even go flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-we0 even flat de;omega
  ·clear*-ke we0 even flat;omega
  ·clear*-ke we0 even flat;omega
  ·clear*-ke we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-ke we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-pe0 we0 even flat;omega
  ·clear*-ke we0 even go flat;omega
  ·clear*-ke we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-we0 even go flat de;omega
  ·clear*-ke we0 even go flat;omega
  ·clear*-ke par yy ho we0 even flat;omega
  ·clear*-we0 even flat de;omega
  ·clear*-we0 even go flat;omega
  ·clear*-ke we0 even flat;omega
  ·clear*-ke we0 even flat;omega
  ·clear*-pe0 we0 even flat;omega
  ·clear*-ke we0 even go flat;omega
  ·clear*-we0 even go flat;omega
  ·clear*-pe0 we0 even flat;omega
  ·clear*-ke we0 even flat;omega
  ·clear*-we0 even flat de;omega
  ·clear*-ke we0 even flat de;omega
  ·clear*-we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-ke we0 even go flat;omega
  ·clear*-pe0 we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-we0 even go flat;omega
  ·clear*-ke we0 even go flat;omega
  ·clear*-we0 even go flat;omega
  ·clear*-we0 even go flat;omega
  ·clear*-pe0 we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-pe0 we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-ke we0 even flat;omega
  ·clear*-pe0 we0 even flat;omega
  ·clear*-we0 even flat de;omega
  ·clear*-ke we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-ke we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-ke we0 even go flat;omega
  ·clear*-ke we0 even go flat;omega
  ·clear*-we0 even go flat;omega
  ·clear*-we0 even go flat;omega
  ·clear*-pe0 we0 even flat;omega
  ·clear*-ke we0 even go flat;omega
  ·clear*-ke we0 even go flat;omega
  ·clear*-ke we0 even go flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-ke we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-ke we0 even go flat;omega
  ·clear*-we0 even flat de;omega
  ·clear*-ke we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-we0 even go flat de;omega
  ·clear*-we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-ke we0 even flat de;omega
  ·clear*-we0 even flat de;omega
  ·clear*-we0 even go flat de;omega
  ·clear*-we0 even flat;omega
  ·clear*-ke we0 even flat de;omega
  ·clear*-we0 even go flat;omega
  ·clear*-we0 even go flat de;omega
  ·clear*-we0 even go flat de;omega
  ·clear*-we0 even go flat de;omega
  ·clear*-we0 even go flat;omega
  ·clear*-we0 even go flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-ke we0 even go flat;omega
  ·clear*-we0 even flat;omega
  ·clear*-ke we0 even flat de;omega
  ·clear*-we0 even flat;omega
  ·clear*-ke we0 even go flat;omega
  ·clear*-we0 even flat de;omega
  ·clear*-we0 even go flat;omega
 | even =>
  obtain⟨we0,flat,go,ju,U,eq,deep⟩:=pt
  let vn:ℤ:=T+U-U%2
  have de:vn=T+U-U%2:=rfl
  have vb:vn<=v:=deep
  have can:VG.even.DJ (g-zd) J W R T vn:=⟨we0,flat,go,ju,U,eq,le_rfl⟩
  have even:(k+2*a)%4=0:=Q0 we we0
  have ar:=QZ.2.2 true .even vn J W je we can
  have br:=QZ.2.2 false .even vn J W je we can
  have u0:=ar.1
  have u1:=ar.2
  have u2:=br.1
  have u3:=br.2
  simp only[score,ufZ,Bool.false_eq_true,ite_true,ite_false] at u0 u1 u2 u3
  change 0<=27*k-l-6*pole₀+9*a+6*d-3*o-5*(a%2)+86*i+28*v
  suffices cur:0<=27*k-l-6*pole₀+9*a+6*d-3*o-5*(a%2)+86*i+28*vn by clear*-cur vb;omega
  apply lq8 (k:=k) (l:=l) (s:=pole₀) (a:=a) (d:=d) (o:=o) («Z»:=(a%2)) (i:=i) (b:=b) (t:=zd) (R:=R) (H:=H) (T:=T) (v:=vn) (g:=g) (e:=e) (m:=m) (C:=π₀) (J:=J) (W:=W)
  ·clear*-hi;omega
  ·clear*-bs;omega
  ·clear*-hi;omega
  ·clear*-hi;omega
  ·clear*-hn;omega
  ·clear*-hc;omega
  ·clear*-ho hj;omega
  ·clear*-ho hj;omega
  ·clear*-g0;omega
  ·clear*-ha;omega
  ·clear*-ho yy hf hh;omega
  ·clear*-hn;omega
  ·clear*-hn;omega
  ·clear*-ha;omega
  ·clear*-hm;omega
  ·clear*-hu hw;omega
  ·clear*-kd;omega
  ·clear*-z0;omega
  ·clear*-hz;omega
  ·clear*-tp;omega
  ·clear*-ro;omega
  ·clear*-ft;omega
  ·clear*-rel;omega
  ·clear*-pl hu hm;omega
  ·clear*-kd hm;omega
  ·clear*-ho hj hf yy hh ha hi;omega
  ·clear*-hf hh ha hy;omega
  ·clear*-pl hu hm;omega
  ·clear*-cheap;omega
  ·clear*-first;omega
  ·clear*-je;omega
  ·clear*-je;omega
  ·clear*-we;omega
  ·clear*-we;omega
  ·clear*-u0;omega
  ·clear*-u1;omega
  ·clear*-u3;omega
  ·clear*-de eq;omega
  ·clear*-Bk;omega
  ·clear*-hp hf ho yy;omega
  ·clear*-hp hm hh;omega
  ·clear*-hl hw;omega
  ·clear*-pl hw;omega
  ·clear*-pol0 hw;omega
  ·clear*-nd ho yy hi g0;omega
  ·clear*-pe0;omega
  ·clear*-sc gg;omega
  ·clear*-sc ho;omega
  ·clear*-sharp hw hq gg ho yy;omega
  ·clear*-pm0 hq gg;omega
  ·clear*-pe0 kd ke hi;omega
  ·clear*-ph2;omega
  ·clear*-ph1;omega
  ·clear*-tri hw;omega
  ·clear*-ph0;omega
  ·clear*-reduced;omega
  ·clear*-we0 even go ju flat eq;omega
  ·clear*-we0 even go ju flat eq;omega
  ·clear*-we0 even ju flat eq de;omega
  ·clear*-we0 even go ju flat eq;omega
  ·clear*-we0 even ju flat eq de;omega
  ·clear*-we0 even go ju flat eq;omega
  ·clear*-we0 even go ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-par yy ho we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-we0 even go ju flat eq;omega
  ·clear*-par yy ho we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq de;omega
  ·clear*-pe0 we0 even go ju flat eq;omega
  ·clear*-we0 even ju flat eq de;omega
  ·clear*-we0 even go ju flat eq;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq de;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-we0 even go ju flat eq;omega
  ·clear*-we0 even go ju flat eq;omega
  ·clear*-we0 even go ju flat eq;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq de;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-we0 even go ju flat eq;omega
  ·clear*-pe0 we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq de;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq de;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-par yy ho we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-par yy ho we0 even go ju flat eq;omega
  ·clear*-par yy ho we0 even ju flat eq de;omega
  ·clear*-we0 even go ju flat eq de;omega
  ·clear*-pe0 we0 even ju flat eq de;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-ke we0 even go ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-ke we0 even go ju flat eq;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-ke we0 even go ju flat eq;omega
  ·clear*-pe0 we0 even go ju flat eq;omega
  ·clear*-pe0 we0 even ju flat eq;omega
  ·clear*-pe0 we0 even go ju flat eq;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-we0 even go ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-pe0 we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-pe0 we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq;omega
  ·clear*-pe0 we0 even ju flat eq;omega
  ·clear*-pe0 we0 even go ju flat eq;omega
  ·clear*-pe0 we0 even go ju flat eq;omega
  ·clear*-we0 even go ju flat eq;omega
  ·clear*-we0 even go ju flat eq;omega
  ·clear*-ke we0 even go ju flat eq;omega
  ·clear*-we0 even go ju flat eq;omega
  ·clear*-we0 even go ju flat eq de;omega
  ·clear*-we0 even go ju flat eq de;omega
  ·clear*-ke we0 even ju flat eq de;omega
  ·clear*-ke we0 even ju flat eq de;omega
  ·clear*-we0 even go ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq de;omega
  ·clear*-we0 even go ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-ke par yy ho we0 even ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-we0 even go ju flat eq;omega
  ·clear*-ke we0 even go ju flat eq;omega
  ·clear*-we0 even go ju flat eq;omega
  ·clear*-pe0 par yy ho we0 even ju flat eq;omega
  ·clear*-pe0 we0 even go ju flat eq;omega
  ·clear*-pe0 we0 even go ju flat eq;omega
  ·clear*-ke we0 even go ju flat eq;omega
  ·clear*-pe0 we0 even ju flat eq;omega
  ·clear*-pe0 we0 even go ju flat eq;omega
  ·clear*-pe0 we0 even go ju flat eq de;omega
  ·clear*-pe0 we0 even go ju flat eq;omega
  ·clear*-pe0 we0 even ju flat eq de;omega
  ·clear*-ke we0 even go ju flat eq;omega
  ·clear*-we0 even go ju flat eq;omega
  ·clear*-ke we0 even ju flat eq;omega
  ·clear*-we0 even ju flat eq de;omega
  ·clear*-we0 even go ju flat eq;omega
  ·clear*-we0 even ju flat eq de;omega
 | product =>
  let vn:ℤ:=R+T-(R+T)%2
  have de:vn=R+T-(R+T)%2:=rfl
  have vb:vn<=v:=pt
  have can:VG.product.DJ (g-zd) J W R T vn:=le_rfl
  have ar:=QZ.2.2 true .product vn J W je we can
  have br:=QZ.2.2 false .product vn J W je we can
  have u0:=ar.1
  have u1:=ar.2
  have u2:=br.1
  have u3:=br.2
  simp only[score,ufZ,Bool.false_eq_true,ite_true,ite_false] at u0 u1 u2 u3
  change 0<=6*k+2*a-(a%2)+20*i-b+3*H+4*v
  suffices cur:0<=6*k+2*a-(a%2)+20*i-b+3*H+4*vn by clear*-cur vb;omega
  apply lq9 (k:=k) (l:=l) (s:=pole₀) (a:=a) (d:=d) (o:=o) («Z»:=(a%2)) (i:=i) (b:=b) (R:=R) (H:=H) (T:=T) (v:=vn) (g:=g) (e:=e) (m:=m) (C:=π₀)
  ·clear*-hi;omega
  ·clear*-bs;omega
  ·clear*-bs;omega
  ·clear*-hi;omega
  ·clear*-hi;omega
  ·clear*-hn;omega
  ·clear*-hc;omega
  ·clear*-ho hj;omega
  ·clear*-ho hj;omega
  ·clear*-g0;omega
  ·clear*-ho yy hf hh;omega
  ·clear*-hn;omega
  ·clear*-hn;omega
  ·clear*-ha;omega
  ·clear*-hm;omega
  ·clear*-kd;omega
  ·clear*-tp;omega
  ·clear*-ro;omega
  ·clear*-ft;omega
  ·clear*-rel;omega
  ·clear*-pl hu hm;omega
  ·clear*-kd hm;omega
  ·clear*-cheap;omega
  ·clear*-first;omega
  ·clear*-u2;omega
  ·clear*-u0;omega
  ·clear*-u1;omega
  ·clear*-u3;omega
  ·clear*-de;omega
  ·clear*-tri hw;omega
  ·clear*-hp hf ho yy;omega
  ·clear*-hp hm hh;omega
  ·clear*-bo1 bs hi hm;omega
  ·clear*-pe0;omega
  ·clear*-de;omega
  ·clear*-hn;omega
  ·clear*-hn;omega
  ·clear*-de;omega
  ·clear*-hn;omega
  ·clear*-ke;omega
  ·clear*-ke;omega
  ·clear*-ke;omega
  ·clear*-ke;omega
  ·clear*-de;omega
  ·clear*-hn;omega
  ·clear*-ke;omega
  ·clear*-de;omega
  ·clear*-hn;omega
 | quotient =>
  cases aux with
  | false =>
   have flat:(R-T)%4=0:=step rfl
   let vn:ℤ:=g-zd-(g-zd)%2
   have de:vn=g-zd-(g-zd)%2:=rfl
   obtain⟨er,deep⟩:=pt
   have vb:vn<=v:=deep
   have can:VG.quotient.DJ (g-zd) J W R T vn:=⟨er,le_rfl⟩
   have ar:=QZ.2.2 true .quotient vn J W je we can
   have br:=QZ.2.2 false .quotient vn J W je we can
   have u0:=ar.1
   have u1:=ar.2
   have u2:=br.1
   have u3:=br.2
   simp only[score,ufZ,Bool.false_eq_true,ite_true,ite_false] at u0 u1 u2 u3
   change 0<=41*k-8*l-39*pole₀+8*a+19*d-5*o+6*(a%2)+137*i-14*b+6*zd+3*v
   suffices cur:0<=41*k-8*l-39*pole₀+8*a+19*d-5*o+6*(a%2)+137*i-14*b+6*zd+3*vn by clear*-cur vb;omega
   apply lra (k:=k) (l:=l) (s:=pole₀) (a:=a) (d:=d) (o:=o) («Z»:=(a%2)) (i:=i) (b:=b) (t:=zd) (R:=R) (H:=H) (T:=T) (v:=vn) (g:=g) (e:=e) (m:=m) (C:=π₀) (W:=W)
   ·clear*-hi;omega
   ·clear*-bs;omega
   ·clear*-bs;omega
   ·clear*-hi;omega
   ·clear*-hi;omega
   ·clear*-hn;omega
   ·clear*-hc;omega
   ·clear*-ho hj;omega
   ·clear*-ho hj;omega
   ·clear*-g0;omega
   ·clear*-ha;omega
   ·clear*-ho yy hf hh;omega
   ·clear*-hn;omega
   ·clear*-hm;omega
   ·clear*-hu hw;omega
   ·clear*-kd;omega
   ·clear*-hz;omega
   ·clear*-tp;omega
   ·clear*-ro;omega
   ·clear*-ft;omega
   ·clear*-rel;omega
   ·clear*-pl hu hm;omega
   ·clear*-kd hm;omega
   ·clear*-ho hj hf yy hh ha hi;omega
   ·clear*-first;omega
   ·clear*-we;omega
   ·clear*-we;omega
   ·clear*-u0;omega
   ·clear*-u2;omega
   ·clear*-de;omega
   ·clear*-Bk;omega
   ·clear*-hp hf ho yy;omega
   ·clear*-hp hm hh;omega
   ·clear*-hl hw;omega
   ·clear*-pol0 hw;omega
   ·clear*-nd ho yy hi g0;omega
   ·clear*-bo0 bs hi ha;omega
   ·clear*-bo1 bs hi hm;omega
   ·clear*-oo bs hi ha ke kd hm;omega
   ·clear*-pe0;omega
   ·clear*-sc gg;omega
   ·clear*-sc ho;omega
   ·clear*-sharp hw hq gg ho yy;omega
   ·clear*-ph2;omega
   ·clear*-tri hw;omega
   ·clear*-reduced;omega
   ·clear*-flat de;omega
   ·clear*-flat;omega
   ·clear*-flat de;omega
   ·clear*-flat;omega
   ·clear*-flat;omega
   ·clear*-flat;omega
   ·clear*-flat;omega
   ·clear*-flat;omega
   ·clear*-ke flat;omega
   ·clear*-flat;omega
   ·clear*-ke flat;omega
   ·clear*-flat;omega
   ·clear*-flat;omega
   ·clear*-pe0 flat;omega
   ·clear*-flat;omega
   ·clear*-ke flat;omega
   ·clear*-ke flat;omega
   ·clear*-ke flat;omega
   ·clear*-flat de;omega
   ·clear*-flat;omega
   ·clear*-flat;omega
   ·clear*-flat;omega
   ·clear*-ke flat;omega
   ·clear*-flat;omega
   ·clear*-pe0 flat;omega
   ·clear*-flat de;omega
   ·clear*-flat;omega
  | true =>
   have uu: ∃ u:ℤ,2*u=R-T/\T+u-u%2<=ww:=step rfl
   obtain⟨U,eq,ub⟩:=uu
   let wn:=T+U-U%2
   have de2:wn=T+U-U%2:=rfl
   have wb:wn<=ww:=ub
   let vn:ℤ:=g-zd-(g-zd)%2
   have de:vn=g-zd-(g-zd)%2:=rfl
   obtain⟨er,deep⟩:=pt
   have vb:vn<=v:=deep
   have can:VG.quotient.DJ (g-zd) J W R T vn:=⟨er,le_rfl⟩
   have ar:=QZ.2.2 true .quotient vn J W je we can
   have br:=QZ.2.2 false .quotient vn J W je we can
   have u0:=ar.1
   have u1:=ar.2
   have u2:=br.1
   have u3:=br.2
   simp only[score,ufZ,Bool.false_eq_true,ite_true,ite_false] at u0 u1 u2 u3
   change 0<=5*k-3*l+a+2*d-2*o+18*i-2*b+2*zd+v+ww
   suffices cur:0<=5*k-3*l+a+2*d-2*o+18*i-2*b+2*zd+vn+wn by clear*-cur vb wb;omega
   apply lq5 (k:=k) (l:=l) (s:=pole₀) (a:=a) (d:=d) (o:=o) («Z»:=(a%2)) (i:=i) (b:=b) (t:=zd) (R:=R) (H:=H) (T:=T) (v:=vn) (g:=g) (e:=e) (m:=m) (C:=π₀) (V:=wn)
   ·clear*-hi;omega
   ·clear*-bs;omega
   ·clear*-hi;omega
   ·clear*-hi;omega
   ·clear*-hn;omega
   ·clear*-hc;omega
   ·clear*-ho hj;omega
   ·clear*-ho hj;omega
   ·clear*-g0;omega
   ·clear*-ho yy hf hh;omega
   ·clear*-hn;omega
   ·clear*-hu hw;omega
   ·clear*-kd;omega
   ·clear*-hz;omega
   ·clear*-tp;omega
   ·clear*-ro;omega
   ·clear*-ft;omega
   ·clear*-rel;omega
   ·clear*-pl hu hm;omega
   ·clear*-kd hm;omega
   ·clear*-ho hj hf yy hh ha hi;omega
   ·clear*-pl hu hm;omega
   ·clear*-first;omega
   ·clear*-u0;omega
   ·clear*-u2;omega
   ·clear*-de;omega
   ·clear*-de2 eq;omega
   ·clear*-hp hf ho yy;omega
   ·clear*-hl hw;omega
   ·clear*-pol0 hw;omega
   ·clear*-nd ho yy hi g0;omega
   ·clear*-bo1 bs hi hm;omega
   ·clear*-sc gg;omega
   ·clear*-sharp hw hq gg ho yy;omega
   ·clear*-er eq de2;omega
   ·clear*-er eq;omega
   ·clear*-er eq;omega
   ·clear*-er eq;omega
   ·clear*-er eq de;omega
   ·clear*-er eq;omega
   ·clear*-er eq;omega
   ·clear*-er eq;omega
   ·clear*-er eq de;omega
   ·clear*-er eq de2;omega
   ·clear*-er eq;omega
end
open Polynomial ubl lY Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2800000
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
attribute [local irreducible] jF
noncomputable def cLm (D:kA):Finset L:=
 (ujU D).map
  ⟨fun i=>jK (BinaryIRSProfile.domain i),(jK).injective.comp BinaryIRSProfile.domain.injective⟩
noncomputable def uwp (D:kA)(x:L):ℤ:=
 if x∈cLm D then 1 else 0
lemma lM9(D:kA)(s:Finset L):
  (∑ x∈s,uwp D x)<=(Ef.HV D:ℤ):=by
 unfold uwp
 rw[<-Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have a:s.filter (·∈cLm D)⊆cLm D:=fun _ h=>(Finset.mem_filter.mp h).2
 have n:=Finset.card_le_card a
 have b:(cLm D).card=Ef.HV D:=by
  unfold cLm Ef.HV
  rw[Finset.card_map,urY]
 exact Int.ofNat_le.mpr (le_trans n (le_of_eq b))
private lemma lXj{D:kA}(cap:∀ i,D.k i<=3)(x:L)
  (l:ord x (ext (ji jF))=1)(ix:Fb D x=0)
  (b:0<ord x (ext (ji (D.gj 2)))):
  1<=uwp D x+PA D x:=by
 have c:∃ j:I,x=jK (BinaryIRSProfile.domain j):=by
  by_contra h
  have m:=usX x h
  exact one_ne_zero (l.symm.trans m)
 obtain⟨j,hj⟩:=c
 have n:2<=D.k j:=by
  by_contra! h
  have e:x∈uxJ D:=
   Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,hj.symm⟩
  rw[Fb,if_pos e] at ix
  exact one_ne_zero ix
 have o:0<=uwp D x:=by unfold uwp;split<;>decide
 rw[upg D j x hj]
 by_cases a:D.k j=3
 ·rw[if_pos a];omega
 have f:D.k j=2:=by have:=cap j;omega
 rw[hj,LD,<-eq_rootMultiplicity_map (jK).injective] at b
 have d:(D.gj 2).eval (BinaryIRSProfile.domain j)=0:=
  (rootMultiplicity_pos D.GV).mp (by exact_mod_cast b)
 have g:x∈cLm D:=Finset.mem_map.mpr
  ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f,d⟩,hj.symm⟩
 rw[uwp,if_pos g,if_neg a]
 decide
private lemma djE(x:L)(p q:K[X])(d:p≠0)(j:q≠0)
  (h:IsCoprime p q):ord x (ext (ji p))=0\/ord x (ext (ji q))=0:=by
 rw[LD,LD]
 by_contra! b
 have c:=(Polynomial.map_ne_zero_iff (jK).injective).mpr d
 have g:=(Polynomial.map_ne_zero_iff (jK).injective).mpr j
 have f:(p.map jK).eval x=0:=(rootMultiplicity_pos c).mp (by omega)
 have k:(q.map jK).eval x=0:=(rootMultiplicity_pos g).mp (by omega)
 obtain⟨u,v,e⟩:=h
 have a:=congrArg (fun z:K[X]=>(z.map jK).eval x) e
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_one,eval_add,
  eval_mul,eval_one,f,k,mul_zero,add_zero] at a
 exact zero_ne_one a
lemma site{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)(r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (U:q^2=(D.gj 2*D.gj 1).derivative)(V:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0)(Tn:T≠0)(Φn:A.ag5 B≠0)
  (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap:∀ i,D.k i<=3)
  (n:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L):
  let k:=ord x (ext (PE p q r))-4*PA D x
  let l:= -ord x (ext (Uy s q r))
  let c:=max 0 (-ord x (ext (A.ag5 B)))
  let i:=Fb D x
  let a:=ord x (ext (ji (D.gj 2)))
  let d:=ord x (ext B.next)
  let o:=ord x (ext A.lU.next)
  let b:=TN D x
  let zd:=ord x (ext (ji B.den))
  let g:=ord x (ext (ji A.G))
  (A.P≠0->0<=6*k-4*l-2*c+a+11*d-4*o-a%2+28*i-6*b+3*ord x (ext A.P)) /\
  (A.P=0 ->
   0<=15*k-20*c+3*a+6*d+2*o-a%2+50*i-2*b/\a%2<=o-d+i /\
   ∀ (H:Bool)(t:VG)(v J W:ℤ),2*J=o-l+2*zd-2*a ->
    2*W=ord x (ext (PE p q r))-2*a ->
    t.DJ (g-zd) J W (ord x (ext R)) (ord x (ext T)) v ->
    (0<=score H t k l c a d o (a%2) i b zd v (uwp D x+PA D x) (ord x (ext R)) (PA D x) /\
    0<=ufZ H t k l c a d (a%2) i b zd v (PA D x) (ord x (ext R)) (ord x (ext T))) /\
    ∀ (aux:Bool)(ww:ℤ),(t=.quotient->fvD aux (ord x (ext R)) (ord x (ext T)) ww) ->
     0<=uey aux t k l c a d o (a%2) i b zd (ord x (ext R)) (PA D x) v ww):=by
 obtain⟨e,m,piBound,data,sharp,right41,sharper,me,pay,node,lI⟩:=ft5 A B p0 bn qn r p2 U V
  Rn Tn Φn norm width cap n x
 have N:=(_root_.map_ne_zero ext).mpr (A.bQE r p0 p2 U V norm)
 have wk:=congrArg ext (A.bsm r p2 U V norm)
 rw[map_mul,map_pow] at wk
 have w:=congrArg (ord x) wk
 rw[sC x ((_root_.map_ne_zero ext).mpr A.lU.next_ne) (pow_ne_zero 2 N),tI x N] at w
 have bs:=u0v D x
 have wf:=data.second_factor
 have wo:=data.second_source
 have g0:0<=ord x (ext (ji A.G)):=by rw[LD];positivity
 have wg:(-ord x (ext (Uy s q r)))%2 =
   ord x (ext (ji (Kr (C A.eta) B.num B.den))):=by
  clear*-wf wo w
  omega
 refine⟨?_,?_⟩
 ·intro Pn
  have ab7:=A.aIC B
  have Wn:ext (ji (A.ab7 B))≠0:=by
   intro z
   have aux:=congrArg ext ab7
   simp only[map_mul,map_pow,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at aux
   exact(_root_.map_ne_zero ext).mpr Pn aux
  have wd:ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (ji (A.ab7 B))):=by
   have h:=congrArg ext ab7
   simp only[map_mul,map_pow] at h
   rw[h,sC x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ Wn),tI x Wn]
   rfl
  have wn:0<=ord x (ext (ji (A.ab7 B))):=by rw[LD];positivity
  have g1:0<=ord x (ext (ji (A.tA B))):=by
   rw[LD];positivity
  exact iBj data bs g0 g1 node wg (le_max_left _ _) (fun b z=>lI b (.inl z)) _ _ wn wd (pay Pn)
 ·intro wa
  obtain⟨u,un,_,_,Gprop,Yprop,phiProp⟩:=A.u1t B wa
  have uN:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr un))
  have u0:ord x (ext (ji (C u)))=0:=uiZ x u
  have Gn:ext (ji A.G)≠0:=(_root_.map_ne_zero ext).mpr (nz _
   (fun z=>qn ((IsFractionRing.injective K[X] E) (by
    have h:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
    rw[h,z,map_zero,zero_pow (by decide:(2:ℕ)≠0),mul_zero]))))
  have Yn:ext (ji A.Y)≠0:=(_root_.map_ne_zero ext).mpr (nz _ (uic A.lU.coprime).ne_zero)
  have wc:ord x (ext (ji A.G))=ord x (ext (ji (A.tA B))):=by
   rw[Gprop,map_mul,map_mul,sC x uN Gn,u0,zero_add]
  have wl:ord x (ext (ji A.Y))=ord x (ext (ji (Kr (C A.eta) B.num B.den))):=by
   rw[Yprop,map_mul,map_mul,map_pow,map_pow,sC x (pow_ne_zero _ uN) Yn,tI x uN,u0,mul_zero,zero_add]
  have y:ord x (ext (A.ag5 B))=ord x (ext A.phi):=by
   rw[phiProp,map_mul,sC x uN N,u0,zero_add]
  have wj:-ord x (ext (Uy s q r)) <=
    2*max 0 (-ord x (ext (A.ag5 B)))-ord x (ext A.lU.next):=Q0 w y
  have h0:0<=PA D x:=by unfold PA;split<;>decide
  have te:ord x (ext T)+(ord x (ext (PE p q r))-4*PA D x)+
    3*Fb D x>=0:=by
   have O:=u7t s p0 bn p q r qn p2 U V R T Tn norm cap x
   change max 0 (-ord x (ext T))+4*PA D x <=
    ord x (ext (PE p q r))+3*Fb D x at O
   clear*-O
   omega
  have kn:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 U V)
  have un:=(_root_.map_ne_zero ext).mpr (ukT s p0 q r U V)
  have zn:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr Hv.ue4.2.1))
  have an:=(_root_.map_ne_zero ext).mpr (nz _ D.GV)
  have rn:=(_root_.map_ne_zero ext).mpr Rn
  have wh:=(_root_.map_ne_zero ext).mpr (nz _ qn)
  have eq:=congrArg ext (utn s p q r p2 U V R T norm)
  simp only[map_add,map_mul,map_pow] at eq
  have h:=(u44 x kn
   (mul_ne_zero (mul_ne_zero zn (pow_ne_zero 2 an)) (pow_ne_zero 4 rn))
   (mul_ne_zero wh un) eq.symm).2.2
  rw[sC x wh un,sC x (mul_ne_zero zn (pow_ne_zero 2 an)) (pow_ne_zero 4 rn),
   sC x zn (pow_ne_zero 2 an),tI x an,tI x rn,uiZ] at h
  have gn:ext (ji (A.tA B))≠0:=by
   rw[Gprop,map_mul,map_mul]
   exact mul_ne_zero uN Gn
  have F:=(_root_.map_ne_zero ext).mpr (nz _ B.abU)
  have tn:=(_root_.map_ne_zero ext).mpr Tn
  have wb:=(_root_.map_ne_zero ext).mpr Φn
  have wi:=djE x (A.tA B) B.den (fun hz=>gn (by rw[hz,map_zero,map_zero])) B.abU (A.u8l B)
  have S:=u44 x (mul_ne_zero F rn) (mul_ne_zero gn tn) wb
   (show ext (ji B.den)*ext R+ext (ji (A.tA B))*ext T=ext (A.ag5 B) by
     unfold CQ.ag5
     rw[map_add,map_mul,map_mul])
  rw[sC x F rn,sC x gn tn,<-wc,y] at S
  rw[<-wc] at wi
  have M:=lqW data bs g0 wc wl node wj (wg.trans wl.symm) (le_max_left _ _) lI
   (by
    intro i0 m0 a3 h1 z1
    have f:=data.factor
    have so:=data.source
    have wr:=data.wronskian
    have wm:=data.polar_lower
    apply eim s p0 p q r qn p2 U V R T Rn norm n x a3<;>
     clear*-g0 i0 m0 a3 h1 z1 wj f so wr wm<;>omega)
   _ h0 (uwp D x+PA D x)
   (add_nonneg (by unfold uwp;split<;>decide) h0)
   (fun he hi ha=>lXj cap x (me.trans he) hi ha)
   (by clear*-te;omega) right41
   (by
    unfold Fb
    split
    ·rename_i O
     obtain⟨j,hj,hx⟩:=Finset.mem_map.mp O
     have l:=(Finset.mem_filter.mp hj).2
     rw[upg D j x hx.symm,if_neg (by omega)]
     decide
    ·unfold PA;split<;>decide)
   (by
     have z:0<=uwp D x:=by unfold uwp;split<;>decide
     exact le_add_of_nonneg_left z)
   (eg8 A qn r p2 U V Rn x) sharp (by intro hp;clear*-y w hp;omega)
   (by clear*-h;omega) sharper wi
   (Q0 S w)
   (Q0 S w)
   (Q0 S w)
  refine⟨M.1,M.2.1, ?_⟩
  intro H t v J W je we pt
  exact M.2.2 H t v J W je (by rw[sub_add_cancel];exact we) pt

import Mathlib.Algebra.Order.Ring.Int
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000
namespace ProximityPrize.SubmissionBinaryLower.G4Even77
theorem parity (r e u T:ℤ) (hr:0<=r) (he:e<=1) (hp:(r-e)%2=0)
 (ht:0<=T) (hu:u=0\/u=1) (odd:u=1->T%4=2):e<=r/\2*u<=T:=by
 omega
private theorem qEven (G H c:ℤ) (p:0 < H) (nn:0<=G)
 (div:H ∣ G) (hc:c=G-H*((G/H)%2)):0<=c/\G-H<=c:=by
 have h0:=Int.ediv_nonneg nn (le_of_lt p)
 have h1:(G/H)%2<=G/H:=by omega
 have h2:=Int.emod_lt_of_pos (G/H) (by decide:(0:ℤ)<2)
 have h3:=Int.mul_ediv_cancel' div
 have h4:=Int.mul_le_mul_of_nonneg_left h1 (le_of_lt p)
 have h5:=Int.mul_le_mul_of_nonneg_left (show (G/H)%2<=1 by omega) (le_of_lt p)
 omega
private theorem pcgp128x2b00 (C G T a e i k p r u v w:ℤ)
 (h3:(e>=0))
 (h6:(v>=0))
 (h7:((i+v)<=1))
 (h20:(a<=(((2*r)+i)+1)))
 (h21:(p>=0))
 (h25:((u=0)\/((u=1)/\(a>=3)/\((k+i)>=1)/\((r+i)>=2))))
 (h27:(((((((8*k)-(4*w))-34)-(31*i))+a)+e)<=p))
 (h30:((G=0)->(((2*w)-(2*i))<=a)))
 (h34:(((4*((k-r)+w)) % 128)=0))
 (h36:(C>=0))
 (h38:(G=0))
 (h40:(T>=(2*u)))
 (h43:(e<=r))
 : 0<=((((((0+((-28)*k))+(65*(r-u)))+((-28)*(w-u)))+(28*C))+(6*p))+(12*T)):=by
 by_cases split0:(4*((k-r)+w)) / 128<=0
 ·omega
 ·omega
private theorem pcgp128x2b10 (C T a e i k p r u v w:ℤ)
 (h6:(v>=0))
 (h7:((i+v)<=1))
 (h9:(a>=0))
 (h21:(p>=0))
 (h22:(T>=0))
 (h25:((u=0)\/((u=1)/\(a>=3)/\((k+i)>=1)/\((r+i)>=2))))
 (h27:(((((((8*k)-(4*w))-34)-(31*i))+a)+e)<=p))
 (h35:(((4*((k-r)+w)) % 256)=0))
 (h36:(C>=0))
 (h39:((i+v)<=e))
 (h40:(w<=(r+i)))
 (h44:(e<=r))
 : 0<=((((((0+((-28)*k))+(65*(r-u)))+((-28)*(w-u)))+(28*C))+(6*p))+(12*T)):=by
 by_cases split0:(4*((k-r)+w)) / 256<=0
 ·by_cases split1:i<=-1
  ·omega
  ·omega
 ·omega
private theorem pcgp128x2b20dry0 (C G T a b e i k p r u v w:ℤ)
 (h4:(e<=1))
 (h6:(v>=0))
 (h9:(a>=0))
 (h15:(b>=0))
 (h17:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h21:(p>=0))
 (h22:(T>=0))
 (h35:(((4*((k-r)+w)) % 256)=0))
 (h36:(C>=0))
 (h38:(G=128))
 (h40:((i+v)<=e))
 (h42:(w=(((2*G)+a)-r)))
 (h44:((5*w)<=(((((4*G)+(4*r))-(2*e))+(5*i))+2)))
 (h50:(u=0))
 (h51:(((((((2*r)-w)+e)-a) < 0)/\((((3*e)+v)-(2*i))<=1))->(((((5*((((8*k)-(4*w))+a)+e))+(35*e))-25)-(21*i))<=p)))
 (h52:(((e=1)/\(i=0)/\(a > 1)/\(((2*r)-w) < a))->((((80*k)+(5*w))+(40*a))<=(((4*p)+(90*r))+152))))
 (h53:((((((((5*((((8*k)-(4*w))+a)+e))-(42*i))-31)-(15*a))+(15*e))-(20*(((((2*r)-w)+1)+e)-a)))+(if (a ≠ 1) then 10 else 0))<=(2*p)))
 : 0<=((((((0+((-28)*k))+(65*(r-u)))+((-28)*(w-u)))+(28*C))+(6*p))+(12*T)):=by
 by_cases split0:e<=0
 ·by_cases split1:v<=0
  ·by_cases split2:i<=-1
   ·by_cases split3:(4*((k-r)+w)) / 256<=2
    ·omega
    ·omega
   ·by_cases split3:(4*((k-r)+w)) / 256<=2
    ·omega
    ·omega
  ·by_cases split2:i<=-3
   ·by_cases split3:(4*((k-r)+w)) / 256<=2
    ·omega
    ·omega
   ·by_cases split3:(4*((k-r)+w)) / 256<=2
    ·omega
    ·omega
 ·by_cases split1:v<=0
  ·by_cases split2:i<=0
   ·by_cases split3:b<=38
    ·by_cases split4:(4*((k-r)+w)) / 256<=2
     ·omega
     ·omega
    ·by_cases split4:(4*((k-r)+w)) / 256<=2
     ·omega
     ·omega
   ·by_cases split3:b<=5
    ·by_cases split4:(4*((k-r)+w)) / 256<=2
     ·omega
     ·omega
    ·by_cases split4:(4*((k-r)+w)) / 256<=2
     ·omega
     ·omega
  ·by_cases split2:(4*((k-r)+w)) / 256<=2
   ·omega
   ·omega
private theorem pcgp128x2b20dry1 (C G T a b e i k p r u v w:ℤ)
 (h4:(e<=1))
 (h6:(v>=0))
 (h9:(a>=0))
 (h15:(b>=0))
 (h16:(b<=i))
 (h17:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h21:(p>=0))
 (h22:(T>=0))
 (h35:(((4*((k-r)+w)) % 256)=0))
 (h36:(C>=0))
 (h38:(G=128))
 (h40:((i+v)<=e))
 (h42:(w=(((2*G)+a)-r)))
 (h44:((5*w)<=(((((4*G)+(4*r))-(2*e))+(5*i))+2)))
 (h50:(u=0))
 (h51:(((((((2*r)-w)+e)-a) < 0)/\((((3*e)+v)-(2*i))<=1))->(((((5*((((8*k)-(4*w))+a)+e))+(35*e))-25)-(21*i))<=p)))
 (h52:(((e=1)/\(i=0)/\(a > 1)/\(((2*r)-w) < a))->((((80*k)+(5*w))+(40*a))<=(((4*p)+(90*r))+152))))
 (h53:((((((((5*((((8*k)-(4*w))+a)+e))-(42*i))-31)-(15*a))+(15*e))-(20*(((3*e)+v)-(2*i))))+(if (a ≠ 1) then 10 else 0))<=(2*p)))
 : 0<=((((((0+((-28)*k))+(65*(r-u)))+((-28)*(w-u)))+(28*C))+(6*p))+(12*T)):=by
 by_cases split0:v<=0
 ·by_cases split1:i<=0
  ·by_cases split2:e<=0
   ·by_cases split3:(4*((k-r)+w)) / 256<=2
    ·omega
    ·omega
   ·by_cases split3:(4*((k-r)+w)) / 256<=2
    ·omega
    ·omega
  ·by_cases split2:(4*((k-r)+w)) / 256<=2
   ·omega
   ·omega
 ·by_cases split1:(4*((k-r)+w)) / 256<=2
  ·omega
  ·omega
private theorem pcgp128x2b20wet (C G T a b e i k p r u v w:ℤ)
 (h3:(e>=0))
 (h6:(v>=0))
 (h7:((i+v)<=1))
 (h9:(a>=0))
 (h15:(b>=0))
 (h17:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h21:(p>=0))
 (h35:(((4*((k-r)+w)) % 256)=0))
 (h36:(C>=0))
 (h38:(G=128))
 (h42:(w=(((2*G)+a)-r)))
 (h44:((5*w)<=(((((4*G)+(4*r))-(2*e))+(5*i))+2)))
 (h47:(u<=1))
 (h51:((((((5*((((8*k)-(4*w))+a)+e))-(4*T))+(10*u))+(48*i))-28)<=p))
 : 0<=((((((0+((-28)*k))+(65*(r-u)))+((-28)*(w-u)))+(28*C))+(6*p))+(12*T)):=by
 by_cases split0:(4*((k-r)+w)) / 256<=2
 ·omega
 ·omega
private theorem pcgp128x2b21 (C G T a e i k p r u v w:ℤ)
 (h3:(e>=0))
 (h6:(v>=0))
 (h7:((i+v)<=1))
 (h21:(p>=0))
 (h27:(((((((8*k)-(4*w))-34)-(31*i))+a)+e)<=p))
 (h37:(C>=(G-128)))
 (h38:(G>=256))
 (h42:(w=(((2*G)+a)-r)))
 (h43:(w<=(((2*r)+i)-(4*v))))
 (h44:((5*w)<=(((((4*G)+(4*r))-(2*e))+(5*i))+2)))
 (h45:(T>=(2*u)))
 (h47:(u<=1))
 : 0<=((((((0+((-28)*k))+(65*(r-u)))+((-28)*(w-u)))+(28*C))+(6*p))+(12*T)):=by
 omega
private theorem pcgp1024x0b00 (C T a e i k p r u v w:ℤ)
 (h3:(e>=0))
 (h6:(v>=0))
 (h7:((i+v)<=1))
 (h9:(a>=0))
 (h21:(p>=0))
 (h25:((u=0)\/((u=1)/\(a>=3)/\((k+i)>=1)/\((r+i)>=2))))
 (h27:(((((((8*k)-(4*w))-34)-(31*i))+a)+e)<=p))
 (h35:(((4*((k-r)+w)) % 2048)=0))
 (h36:(C>=0))
 (h39:(w<=(r+i)))
 (h40:(T>=(2*u)))
 (h43:(e<=r))
 : 0<=((((((0+((-14)*k))+(32*(r-u)))+((-14)*(w-u)))+(14*C))+(3*p))+(4*T)):=by
 by_cases split0:(4*((k-r)+w)) / 2048<=0
 ·omega
 ·omega
private theorem pcgp1024x0b10 (C T a e i k p r u v w:ℤ)
 (h6:(v>=0))
 (h7:((i+v)<=1))
 (h9:(a>=0))
 (h21:(p>=0))
 (h25:((u=0)\/((u=1)/\(a>=3)/\((k+i)>=1)/\((r+i)>=2))))
 (h27:(((((((8*k)-(4*w))-34)-(31*i))+a)+e)<=p))
 (h35:(((4*((k-r)+w)) % 2048)=0))
 (h36:(C>=0))
 (h39:((i+v)<=e))
 (h40:(w<=(r+i)))
 (h41:(T>=(2*u)))
 (h44:(e<=r))
 : 0<=((((((0+((-14)*k))+(32*(r-u)))+((-14)*(w-u)))+(14*C))+(3*p))+(4*T)):=by
 by_cases split0:(4*((k-r)+w)) / 2048<=0
 ·by_cases split1:i<=-1
  ·omega
  ·omega
 ·omega
private theorem pcgp1024x0b20dry0 (C G T a b e i k p r u v w:ℤ)
 (h4:(e<=1))
 (h6:(v>=0))
 (h9:(a>=0))
 (h15:(b>=0))
 (h16:(b<=i))
 (h17:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h21:(p>=0))
 (h22:(T>=0))
 (h35:(((4*((k-r)+w)) % 2048)=0))
 (h36:(C>=0))
 (h38:(G=1024))
 (h40:((i+v)<=e))
 (h42:(w=(((2*G)+a)-r)))
 (h44:((5*w)<=(((((4*G)+(4*r))-(2*e))+(5*i))+2)))
 (h47:(u<=1))
 (h51:(((((((2*r)-w)+e)-a) < 0)/\((((3*e)+v)-(2*i))<=1))->(((((5*((((8*k)-(4*w))+a)+e))+(35*e))-25)-(21*i))<=p)))
 (h52:(((e=1)/\(i=0)/\(a > 1)/\(((2*r)-w) < a))->((((80*k)+(5*w))+(40*a))<=(((4*p)+(90*r))+152))))
 (h53:((((((((5*((((8*k)-(4*w))+a)+e))-(42*i))-31)-(15*a))+(15*e))-(20*(((((2*r)-w)+1)+e)-a)))+(if (a ≠ 1) then 10 else 0))<=(2*p)))
 : 0<=((((((0+((-14)*k))+(32*(r-u)))+((-14)*(w-u)))+(14*C))+(3*p))+(4*T)):=by
 by_cases split0:i<=0
 ·by_cases split1:u<=-380
  ·by_cases split2:v<=0
   ·by_cases split3:e<=0
    ·by_cases split4:(4*((k-r)+w)) / 2048<=2
     ·omega
     ·omega
    ·by_cases split4:(4*((k-r)+w)) / 2048<=2
     ·omega
     ·omega
   ·omega
  ·by_cases split2:(4*((k-r)+w)) / 2048<=2
   ·omega
   ·omega
 ·by_cases split1:(4*((k-r)+w)) / 2048<=2
  ·omega
  ·omega
private theorem pcgp1024x0b20dry1 (C G T a b e i k p r u v w:ℤ)
 (h4:(e<=1))
 (h6:(v>=0))
 (h15:(b>=0))
 (h16:(b<=i))
 (h17:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h21:(p>=0))
 (h22:(T>=0))
 (h35:(((4*((k-r)+w)) % 2048)=0))
 (h36:(C>=0))
 (h38:(G=1024))
 (h40:((i+v)<=e))
 (h42:(w=(((2*G)+a)-r)))
 (h44:((5*w)<=(((((4*G)+(4*r))-(2*e))+(5*i))+2)))
 (h47:(u<=1))
 (h51:(((((((2*r)-w)+e)-a) < 0)/\((((3*e)+v)-(2*i))<=1))->(((((5*((((8*k)-(4*w))+a)+e))+(35*e))-25)-(21*i))<=p)))
 (h52:(((e=1)/\(i=0)/\(a > 1)/\(((2*r)-w) < a))->((((80*k)+(5*w))+(40*a))<=(((4*p)+(90*r))+152))))
 (h53:((((((((5*((((8*k)-(4*w))+a)+e))-(42*i))-31)-(15*a))+(15*e))-(20*(((3*e)+v)-(2*i))))+(if (a ≠ 1) then 10 else 0))<=(2*p)))
 : 0<=((((((0+((-14)*k))+(32*(r-u)))+((-14)*(w-u)))+(14*C))+(3*p))+(4*T)):=by
 by_cases split0:u<=-382
 ·by_cases split1:v<=0
  ·by_cases split2:i<=0
   ·by_cases split3:(4*((k-r)+w)) / 2048<=2
    ·omega
    ·omega
   ·by_cases split3:(4*((k-r)+w)) / 2048<=2
    ·omega
    ·omega
  ·omega
 ·by_cases split1:i<=0
  ·by_cases split2:e<=0
   ·by_cases split3:u<=-379
    ·by_cases split4:(4*((k-r)+w)) / 2048<=2
     ·omega
     ·omega
    ·by_cases split4:(4*((k-r)+w)) / 2048<=2
     ·omega
     ·omega
   ·by_cases split3:v<=0
    ·by_cases split4:(4*((k-r)+w)) / 2048<=2
     ·omega
     ·omega
    ·by_cases split4:(4*((k-r)+w)) / 2048<=2
     ·omega
     ·omega
  ·by_cases split2:(4*((k-r)+w)) / 2048<=2
   ·omega
   ·omega
private theorem pcgp1024x0b20wet (C G T a b e i k p r u v w:ℤ)
 (h3:(e>=0))
 (h6:(v>=0))
 (h7:((i+v)<=1))
 (h9:(a>=0))
 (h15:(b>=0))
 (h17:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h27:(((((((8*k)-(4*w))-34)-(31*i))+a)+e)<=p))
 (h35:(((4*((k-r)+w)) % 2048)=0))
 (h36:(C>=0))
 (h38:(G=1024))
 (h42:(w=(((2*G)+a)-r)))
 (h44:((5*w)<=(((((4*G)+(4*r))-(2*e))+(5*i))+2)))
 (h47:(u<=1))
 (h51:((((((5*((((8*k)-(4*w))+a)+e))-(4*T))+(10*u))+(48*i))-28)<=p))
 : 0<=((((((0+((-14)*k))+(32*(r-u)))+((-14)*(w-u)))+(14*C))+(3*p))+(4*T)):=by
 by_cases split0:(4*((k-r)+w)) / 2048<=2
 ·omega
 ·omega
private theorem pcgp1024x0b21 (C G T a b e i k p r u v w:ℤ)
 (h3:(e>=0))
 (h6:(v>=0))
 (h7:((i+v)<=1))
 (h15:(b>=0))
 (h17:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h27:(((((((8*k)-(4*w))-34)-(31*i))+a)+e)<=p))
 (h37:(C>=(G-1024)))
 (h38:(G>=2048))
 (h42:(w=(((2*G)+a)-r)))
 (h43:(w<=(((2*r)+i)-(4*v))))
 (h44:((5*w)<=(((((4*G)+(4*r))-(2*e))+(5*i))+2)))
 (h45:(T>=(2*u)))
 (h47:(u<=1))
 : 0<=((((((0+((-14)*k))+(32*(r-u)))+((-14)*(w-u)))+(14*C))+(3*p))+(4*T)):=by
 omega
theorem assembled128 (C G T a b e i k p r u v w:ℤ)
 (he:0<=e) (he1:e<=1) (hv:0<=v) (hi:i+v<=1)
 (ha:0<=a) (hb:0<=b) (hb1:b<=i) (hs:4*v-3*i+b<=2*k-w)
 (limit:a<=2*r+i+1) (pos:0<=p) (ht:0<=T)
 (pole:u=0\/(u=1/\a>=3/\k+i>=1/\r+i>=2))
 (floor:8*k-4*w-34-31*i+a+e<=p) (tight:G=0->2*w-2*i<=a)
 (q:128 ∣ 2*(k-r+w)) (gn:0<=G) (hg:128 ∣ G)
 (hc:C=G-128*((G/128)%2))
 (er:e<=r) (tu:2*u<=T)
 (fixed:0 < T->5*(8*k-4*w+a+e)-4*T+10*u+48*i-28<=p)
 (dry:0 < G->r < w->w=2*G+a-r->T=0->
  5*(8*k-4*w+a+e)+15*e-42*i-31-15*a-20*max (2*r-w+1+e-a) (3*e+v-2*i)
   +(if a≠1 then 10 else 0)<=2*p/\
  (2*r-w+e-a<0->3*e+v-2*i<=1->5*(8*k-4*w+a+e)+35*e-25-21*i<=p)/\
  (e=1->i=0->1<a->2*r-w<a->80*k+5*w+40*a<=4*p+90*r+152))
 (cases:(G=0/\w<=r+i)\/
  (128<=G/\i+v<=e/\(w<=r+i\/(r<w/\w=2*G+a-r/\w<=2*r+i-4*v/\5*w<=4*G+4*r-2*e+5*i+2)))) :
 0<=0+(-28)*k+65*(r-u)+(-28)*(w-u)+28*C+6*p+12*T:=by
 obtain ⟨cn,cg⟩:=qEven G 128 C (by decide) gn hg hc
 have q0:(4*(k-r+w)) % 128=0:=by omega
 have q1:(4*(k-r+w)) % 256=0:=by omega
 have u1:u<=1:=by omega
 have dryu:T=0->u=0:=by omega
 rcases cases with ⟨g0,small⟩ | ⟨big,bit,small | ⟨rw0,we,w2,w5⟩⟩
 ·apply pcgp128x2b00 C G T a e i k p r u v w <;> first | assumption | omega
 ·apply pcgp128x2b10 C T a e i k p r u v w <;> first | assumption | omega
 ·by_cases eq:G=128
  ·by_cases wt:0<T
   ·have fw:=fixed wt
    apply pcgp128x2b20wet C G T a b e i k p r u v w <;> first | assumption | omega
   ·have tt:T=0:=by omega
    have uu:=dryu tt
    obtain ⟨cost,low,side⟩:=dry (by omega) rw0 we tt
    have side1:(2*r-w+e-a<0/\3*e+v-2*i<=1)->5*(8*k-4*w+a+e)+35*e-25-21*i<=p:=
     fun h => low h.1 h.2
    have side2:(e=1/\i=0/\a>1/\2*r-w<a)->80*k+5*w+40*a<=4*p+90*r+152:=
     fun h => side h.1 h.2.1 h.2.2.1 h.2.2.2
    by_cases h:3*e+v-2*i<=2*r-w+1+e-a
    ·rw [max_eq_left h] at cost
     apply pcgp128x2b20dry0 C G T a b e i k p r u v w <;> first | assumption | omega
    ·rw [max_eq_right (le_of_not_ge h)] at cost
     apply pcgp128x2b20dry1 C G T a b e i k p r u v w <;> first | assumption | omega
  ·have multi:G>=256:=by omega
   apply pcgp128x2b21 C G T a e i k p r u v w <;> first | assumption | omega
theorem assembled1024 (C G T a b e i k p r u v w:ℤ)
 (he:0<=e) (he1:e<=1) (hv:0<=v) (hi:i+v<=1)
 (ha:0<=a) (hb:0<=b) (hb1:b<=i) (hs:4*v-3*i+b<=2*k-w)
 (limit:a<=2*r+i+1) (pos:0<=p) (ht:0<=T)
 (pole:u=0\/(u=1/\a>=3/\k+i>=1/\r+i>=2))
 (floor:8*k-4*w-34-31*i+a+e<=p) (tight:G=0->2*w-2*i<=a)
 (q:1024 ∣ 2*(k-r+w)) (gn:0<=G) (hg:1024 ∣ G)
 (hc:C=G-1024*((G/1024)%2))
 (er:e<=r) (tu:2*u<=T)
 (fixed:0 < T->5*(8*k-4*w+a+e)-4*T+10*u+48*i-28<=p)
 (dry:0 < G->r < w->w=2*G+a-r->T=0->
  5*(8*k-4*w+a+e)+15*e-42*i-31-15*a-20*max (2*r-w+1+e-a) (3*e+v-2*i)
   +(if a≠1 then 10 else 0)<=2*p/\
  (2*r-w+e-a<0->3*e+v-2*i<=1->5*(8*k-4*w+a+e)+35*e-25-21*i<=p)/\
  (e=1->i=0->1<a->2*r-w<a->80*k+5*w+40*a<=4*p+90*r+152))
 (cases:(G=0/\w<=r+i)\/
  (1024<=G/\i+v<=e/\(w<=r+i\/(r<w/\w=2*G+a-r/\w<=2*r+i-4*v/\5*w<=4*G+4*r-2*e+5*i+2)))) :
 0<=0+(-14)*k+32*(r-u)+(-14)*(w-u)+14*C+3*p+4*T:=by
 obtain ⟨cn,cg⟩:=qEven G 1024 C (by decide) gn hg hc
 have q0:(4*(k-r+w)) % 1024=0:=by omega
 have q1:(4*(k-r+w)) % 2048=0:=by omega
 have u1:u<=1:=by omega
 have dryu:T=0->u=0:=by omega
 rcases cases with ⟨g0,small⟩ | ⟨big,bit,small | ⟨rw0,we,w2,w5⟩⟩
 ·apply pcgp1024x0b00 C T a e i k p r u v w <;> first | assumption | omega
 ·apply pcgp1024x0b10 C T a e i k p r u v w <;> first | assumption | omega
 ·by_cases eq:G=1024
  ·by_cases wt:0<T
   ·have fw:=fixed wt
    apply pcgp1024x0b20wet C G T a b e i k p r u v w <;> first | assumption | omega
   ·have tt:T=0:=by omega
    have uu:=dryu tt
    obtain ⟨cost,low,side⟩:=dry (by omega) rw0 we tt
    have side1:(2*r-w+e-a<0/\3*e+v-2*i<=1)->5*(8*k-4*w+a+e)+35*e-25-21*i<=p:=
     fun h => low h.1 h.2
    have side2:(e=1/\i=0/\a>1/\2*r-w<a)->80*k+5*w+40*a<=4*p+90*r+152:=
     fun h => side h.1 h.2.1 h.2.2.1 h.2.2.2
    by_cases h:3*e+v-2*i<=2*r-w+1+e-a
    ·rw [max_eq_left h] at cost
     apply pcgp1024x0b20dry0 C G T a b e i k p r u v w <;> first | assumption | omega
    ·rw [max_eq_right (le_of_not_ge h)] at cost
     apply pcgp1024x0b20dry1 C G T a b e i k p r u v w <;> first | assumption | omega
  ·have multi:G>=2048:=by omega
   apply pcgp1024x0b21 C G T a b e i k p r u v w <;> first | assumption | omega
end ProximityPrize.SubmissionBinaryLower.G4Even77

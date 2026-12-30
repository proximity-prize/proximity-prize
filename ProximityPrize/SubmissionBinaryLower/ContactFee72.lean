import ProximityPrize.SubmissionBinaryLower.FlatRatio72
import ProximityPrize.SubmissionBinaryLower.ContactLog72
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
local notation "∂" => rationalDerivative
private lemma uBhP (x:L) {a b f d:EL}(i:a≠0)(m:b≠0)(q:f≠0)(p:f+1=a+b)(o:d≠0)(t:∂ a/a+d≠0)(r:0<ord x f)(n:0<ord x b) :
 min (min (ord x f-1) (ord x b-1)) (ord x d)<=ord x (∂ a/a+d):=by
 by_cases z:∂ a=0
 .rw[z,zero_div,zero_add];exact min_le_right _ _
 have e:f+b=a+1:=by
   rw[<-add_zero (f+b),<-Z5.add_zero 1,<-add_assoc,add_right_comm f b 1,p,add_assoc a,Z5.add_zero,add_zero]
 have c:∂ (a+1)=∂ a:=by
  rw[ufR,<-map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero,add_zero]
 have h:a+1≠0:=Z5.nz (by rw[c];exact z)
 have g:=ulG x q m (show f+b≠0 by rw[e];exact h)
 rw[e] at g;have s:0<ord x (a+1):=lt_of_lt_of_le (lt_min r n) g;have l:=(uiJ x (one_ne_zero:(1:EL)≠0) h (by simpa only [ord_one] using s)).2
 rw[add_comm 1,add_assoc,Z5.add_zero,add_zero,ord_one] at l;have j:=ugV x h (by rw[c];exact z)
 rw[c] at j;have k:=ulG x (div_ne_zero z i) o t;rw[ord_div x z i,l] at k;clear*-k j g;omega
lemma uBhV (data:A.TerminalData B r)(x:L)(m:ℤ) :
 ord x (ext data.direction)=(data.pointNumbers x m).firstDirection-(data.pointNumbers x m).secondNumerator:=by
 change _=ord x (ext R)-ord x (ext (planeMap (A.secondG B)));have z:=congrArg (ord x) (congrArg ext data.R_eq);rw[map_mul,ord_mul x (extN5 data.secondG_ne) (extend_ne data.direction_ne)] at z;exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans z.symm))
lemma uBhg (data:A.TerminalData B r)(b:NativeInputs A r)(x:L)(m:ℤ) :
 ord x (ext (planeMap (D.gj 1)/planeMap Ndom))=(data.pointNumbers x m).middle:=by
 have d:Ndom≠0:=by intro c;have a:=ucP.udu;rw[c,natDegree_zero] at a;omega
 rw[map_div₀,ord_div x (extN5 b.bn) (extN5 d)]
 rfl
lemma uBhW (data:A.TerminalData B r)(aa:NativeInputs A r)(x:L)(e:K[X])(ab:B.den=e^(2^5)) {f:EL}(hf:rho data=f^((2:ℕ)^0))
 {k:TerminalSiteKind} {m:ℤ}(j:TerminalPointRows k (data.pointNumbers x m))(o:∂ (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)≠0) :
 let n:=data.pointNumbers x m;let i:=k.lowAllowance;let g:=n.secondNumerator;let r:=2*n.terminalDenominator+n.finalSource;let w:=g-n.firstDirection;let l:=ext (planeMap (D.gj 1)/planeMap Ndom);let h:=ord x (∂ (l*ext data.direction)/(l*ext data.direction))+ord x l
 ∀ b:ℤ,b<=n.middle ->
   b-(b-w)%2<=h /\
   (0<ord x f -> r+i<2*g ->
    min (min (b+ord x f-1) (b+g-(r+i)/2-1)) (2*r-n.finalSource-n.leading)<=h):=by
 intro n i g t w l h b low;have q:ord x l=n.middle:=uBhg data aa x m;have ud:ord x (ext data.direction)= -w:=by rw[uBhV data x m];dsimp only[w,g,n];omega
 have nz:=Z5.nz o;constructor
 .have lo:=ugV x nz o
  have h1:ord x (l*ext data.direction)=n.middle-w:=by
    rw[ord_mul x (left_ne_zero_of_mul nz) (extend_ne data.direction_ne),q,ud];omega
  change ord x (l*ext data.direction)-ord x (l*ext data.direction)%2<=_ at lo;dsimp only[h];rw[ord_div x o nz,q,h1];rw[h1] at lo;clear*-lo low;omega
 intro fp gap;let a:=ext (rhoErrorA data);let c:=ext (rhoErrorB A B);let d:=(ext (A.terminalCross B))^4/((ext (planeMap (C A.gamma)))^4*ext (A.terminalY B)*ext (planeMap A.Y));have bn:c≠0:=extend_ne (div_ne_zero (mul_ne_zero (plane_ne data.secondG_ne) (plane_ne A.layer.den_ne)) data.terminalCross_ne);have ng:=extN5 (C_ne_zero.mpr A.gamma_ne);have s:ext (planeMap A.Y)≠0:=extN5 (uic A.layer.coprime).ne_zero;have nt:=extend_ne (A.ulL B);have nc:=extend_ne data.terminalCross_ne;have nd:d≠0:=div_ne_zero (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) s);have hm:=j.middle_lower;have z:=j.first_factor;have ss:=j.second_factor;have er:=j.D_eq;have ii:=j.first_source_simple;have fr:=j.first_denominator_nonneg;have co:ord x c=g+n.firstDenominator-n.crossPolynomial:=(u2r data x).2
 have y:g-(t+i)/2<=ord x c:=by
   rw[co];dsimp only[t,n,i];have nn:=j.leading_nonneg;have ni:0<=k.lowAllowance:=by cases k <;> decide
   clear*-hm z ss er ii fr nn ni;omega
 have bp:0<ord x c:=by clear*-y gap;omega
 have dc:ord x d=4*n.crossPolynomial-n.finalSource-n.initialSource:=by
  have zg:ord x (ext (planeMap (C A.gamma)))=0:=by
   rw[ucj];simp [A.gamma_ne]
  dsimp only[d]
  rw[ord_div x (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) s),ord_pow x nc,
     ord_mul x (mul_ne_zero (pow_ne_zero _ ng) nt) s,ord_mul x (pow_ne_zero _ ng) nt,ord_pow x ng,zg]
  change (↑(4:ℕ):ℤ)*n.crossPolynomial-((↑(4:ℕ):ℤ)*0+n.finalSource+n.initialSource)=_;norm_num;ring
 have ac:ord x d+n.middle=2*t-n.finalSource-n.leading:=by
  rw[dc];dsimp only[t,n];clear*-z ss er;omega
 have he:∂ a/a+d=∂ (l*ext data.direction)/(l*ext data.direction):=uAsH data e ab
 have e1:f+1=a+c:=by
  have p:rho data=f:=by simpa using hf
  rw[<-p];exact uwA data
 have fn:f≠0:=by
  have p:rho data=f:=by simpa using hf
  rw[<-p];exact rho_ne data
 have v:=uBhP x (u39 data) bn fn e1 nd (by rw[he];exact div_ne_zero o nz) fp bp
 rw[he] at v;dsimp only[h];rw[q]
 clear*-v ac low y;omega
def ContactOrder72 (a b c:ℤ) : Prop :=
 (c=a /\ a<=b) \/ (c=b /\ b<=a) \/ (a=b /\ a<=c)
private lemma contact_order (x:L) {a b c:EL}(d:a≠0)(e:b≠0)(f:c≠0)(g:c=a+b) : ContactOrder72 (ord x a) (ord x b) (ord x c):=by
 subst c;unfold ContactOrder72;rcases lt_trichotomy (ord x a) (ord x b) with lo|tie|hi
 . left
   rw[(uiJ x d e lo).2];exact ⟨rfl,lo.le⟩
 . right
   right
   exact ⟨tie,by simpa only [<-tie,min_self] using ulG x d e f⟩
 right
 left
 rw[add_comm,(uiJ x e d hi).2];exact ⟨rfl,hi.le⟩
private lemma contact_even (x:L) {a:EL}(h:∂ a≠0) : ord x (∂ a)%2=0:=by
 have b:rationalOdd a≠0:=by
  intro c;apply h;rw[rationalDerivative,c,zero_pow (by decide)]
 rw[rationalDerivative,ord_pow x b,Nat.cast_ofNat];omega
structure LogContact72 (r e w g a z mid fd cross u n D chi h:ℤ) : Prop where
 unit:ContactOrder72 u 0 n
 value:ContactOrder72 (z+a+2*g-w-r) (g+fd-cross) n
 parity : (h-w)%2=0 /\ (D+u)%2=0
 chi_lower : fd-cross-1<=chi /\ chi%2=0
 derivative :
  (h=2*r-e-a /\ D+u=g+chi) \/
  ∃ order:ℤ,ContactOrder72 h (2*r-e-a) order /\
   (z+a+2*g-w-r+order-mid)%2=0 /\ -1<=order-mid /\
   ContactOrder72 (z+a+2*g-w-r+order-mid) (g+chi) (D+u)
structure LogContactZero72 (r e w g a z mid fd cross u n D h:ℤ) : Prop where
 unit:ContactOrder72 u 0 n
 value:ContactOrder72 (z+a+2*g-w-r) (g+fd-cross) n
 parity : (h-w)%2=0 /\ (D+u)%2=0
 derivative :
  ContactOrder72 h (2*r-e-a) (D+u-(z+a+2*g-w-r)+mid) /\
   -1<=D+u-(z+a+2*g-w-r)
lemma contact_derivative (data:A.TerminalData B r)(ak:NativeInputs A r)(x:L)(J e:K[X])(an:A.secondG B=J^(2^5))(am:B.den=e^(2^5))
 {f:EL}(g:∂ f≠0)(hf:rho data=f^((2:ℕ)^0))
 {ao:TerminalSiteKind} {m:ℤ}(k:TerminalPointRows ao (data.pointNumbers x m))(v:∂ (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)≠0) :
 let s:=data.pointNumbers x m;let t:=2*s.terminalDenominator+s.finalSource;let w:=s.secondNumerator-s.firstDirection;let u:=ord x f;let n:=ord x (f+1);let o:=ord x (∂ f/f);let l:=ext (planeMap (D.gj 1)/planeMap Ndom);let h:=ord x (∂ (l*ext data.direction)/(l*ext data.direction))+ord x l
 (∂ (uuL A B)=0 ->
  LogContactZero72 t s.finalSource w s.secondNumerator s.leading s.secondDenominator
   s.middle s.firstDenominator s.crossPolynomial u n o h) /\
 (∂ (uuL A B)≠0 ->
  LogContact72 t s.finalSource w s.secondNumerator s.leading s.secondDenominator
   s.middle s.firstDenominator s.crossPolynomial u n o (ord x (∂ (uuL A B))) h):=by
 intro s t w u n o l h;let H:=ext (rhoErrorA data);let G:=ext (planeMap (A.secondG B));let U:=uuL A B;let V:=l*ext data.direction;let c:=∂ V/V;let C₀:=(ext (A.terminalCross B))^4/((ext (planeMap (C A.gamma)))^4*ext (A.terminalY B)*ext (planeMap A.Y));have hn:H≠0:=u39 data;have z:G≠0:=extN5 data.secondG_ne;have fd:planeMap A.layer.den≠0:=plane_ne A.layer.den_ne;have cross:A.terminalCross B≠0:=right_ne_zero_of_mul data.den_ne;have un:U≠0:=extend_ne (div_ne_zero fd cross);have ng:=extN5 (C_ne_zero.mpr A.gamma_ne);have ny:ext (planeMap A.Y)≠0:=extN5 (uic A.layer.coprime).ne_zero;have nt:=extend_ne (A.ulL B);have nc:=extend_ne cross;have cn:C₀≠0:=div_ne_zero (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny);have vn:V≠0:=Z5.nz v;have Ln:c≠0:=div_ne_zero v vn;have fn:f≠0:=Z5.nz g
 have fw:f+1≠0:=by
  intro hz;have i:f=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _);apply g;rw[i,Z5.derivative_one]
 have ap:rho data=f:=by simpa using hf
 have ai:f+1=H+G*U:=by
  rw[<-ap,uwA];change _=ext (rhoErrorA data)+ext (planeMap (A.secondG B))*ext (planeMap A.layer.den/A.terminalCross B);rw[<-map_mul,<-mul_div_assoc]
  rfl
 have lm:ord x l=s.middle:=uBhg data ak x m;have gd:ord x G=s.secondNumerator:=rfl
 have vd:ord x V=s.middle-w:=by
  dsimp only[V];rw[ord_mul x (left_ne_zero_of_mul vn) (extend_ne data.direction_ne),lm,uBhV data x m];change s.middle+(s.firstDirection-s.secondNumerator)=_;dsimp only[w];omega
 have ag:ord x c=h-s.middle:=by
  change ord x c=ord x c+ord x l-s.middle;rw[lm];omega
 have ac:ContactOrder72 u 0 n:=by
  simpa only [ord_one] using contact_order x fn one_ne_zero fw rfl
 have ho:ord x H=s.secondDenominator+s.leading+2*s.secondNumerator-w-t:=by
  have q:ord x H=s.secondDenominator+s.leading+
    2*(s.secondNumerator-3*s.terminalDenominator)+s.resultantDirection-
      2*s.terminalVOrder-s.finalSource:=(u2r data x).1
  have ve:=k.V_eq;have se:=k.S_eq;have de:=k.det_eq;dsimp only[s,t,w] at *;clear*-q ve se de;omega
 have uo:ord x U=s.firstDenominator-s.crossPolynomial:=by
  dsimp only[U,uuL];rw[map_div₀,ord_div x (extend_ne fd) nc]
  rfl
 have co:ord x C₀=2*t-s.finalSource-s.leading-s.middle:=by
  have zg:ord x (ext (planeMap (C A.gamma)))=0:=by
   rw[ucj];simp [A.gamma_ne]
  dsimp only[C₀]
  rw[ord_div x (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny),ord_pow x nc,
    ord_mul x (mul_ne_zero (pow_ne_zero _ ng) nt) ny,ord_mul x (pow_ne_zero _ ng) nt,ord_pow x ng,zg]
  change ↑(4:ℕ)*s.crossPolynomial-(↑(4:ℕ)*0+s.finalSource+s.initialSource)=_;norm_num;have ff:=k.first_factor;have sf:=k.second_factor;have te:=k.D_eq;dsimp only[s,t] at *;clear*-ff sf te;omega
 have aa:ContactOrder72 (s.secondDenominator+s.leading+2*s.secondNumerator-w-t)
     (s.secondNumerator+s.firstDenominator-s.crossPolynomial) n:=by
  have b:=contact_order x hn (mul_ne_zero z un) fw ai;rw[ord_mul x z un,ho,gd,uo,<-add_sub_assoc] at b;exact b
 have y:ord x (∂ f)=o+u:=by
  dsimp only[o,u];rw[ord_div x g fn,sub_add_cancel]
 have ab:(h-w)%2=0 /\ (o+u)%2=0:=by
  constructor
  .have he:=contact_even x v
   have ho:h=ord x c+ord x l:=rfl;have hv:ord x c=ord x (∂ V)-(s.middle-w):=ord_div x v vn |>.trans (by rw[vd])
   have e:h-w=ord x (∂ V):=by clear*-ho hv lm;omega
   rwa[e]
  rw[<-y];exact contact_even x g
 have dg:∂ G=0:=by
  dsimp only[G];rw[an,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,Z5.uzS]
 have ad:∂ f=∂ H+G*∂ U:=by
  have p:=congrArg rationalDerivative ai;rw[ufR,Z5.derivative_one,add_zero,ufR,ugO,dg,zero_mul,zero_add] at p;exact p
 have lg:∂ H/H+C₀=c:=uAsH data e am
 have ae (dh:∂ H≠0) :
   ContactOrder72 h (2*t-s.finalSource-s.leading) (ord x (∂ H)-ord x H+s.middle) /\
   -1<=ord x (∂ H)-ord x H:=by
  have aj:∂ H/H=c+C₀:=by
   rw[<-lg,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have b:=contact_order x Ln cn (div_ne_zero dh hn) aj;rw[ord_div x dh hn,ag,co] at b;have al:=ugV x hn dh;change ord x H-ord x H%2<=_ at al;constructor
  .unfold ContactOrder72 at b ⊢
   omega
  omega
 constructor
 .intro d
  change ∂ U=0 at d;have de:∂ f=∂ H:=by rwa[d,mul_zero,add_zero] at ad
  have dh:∂ H≠0:=by rw[<-de];exact g
  have i:ord x (∂ H)=o+u:=de ▸ y;have b:=ae dh;rw[i,ho] at b;exact ⟨ac,aa,ab,b⟩
 intro d;change ∂ U≠0 at d;have ah:=ord_mul x z d
 have af: s.firstDenominator-s.crossPolynomial-1<=ord x (∂ U) /\ ord x (∂ U)%2=0:=by
  have b:=ugV x un d;change ord x U-ord x U%2<=_ at b;rw[uo] at b;exact ⟨by omega,contact_even x d⟩
 by_cases dh:∂ H=0
 .have a:ord x C₀=ord x c:=by
   rw[dh,zero_div,zero_add] at lg;rw[lg]
  have b:=congrArg (ord x) ad;rw[dh,zero_add,y,ah,gd] at b;refine ⟨ac,aa,ab,af,.inl ⟨?_,b⟩⟩;clear*-a co ag;omega
 have p:=ae dh;have aq:=contact_even x dh;have T:=contact_order x dh (mul_ne_zero z d) g ad;rw[y,ah,gd] at T;let j:=ord x (∂ H)-ord x H+s.middle
 have i:s.secondDenominator+s.leading+2*s.secondNumerator-w-t+j-s.middle=ord x (∂ H):=by
  dsimp only[j];clear*-ho;omega
 refine ⟨ac,aa,ab,af,.inr ⟨j,p.1,?_,?_,?_⟩⟩
 .rwa[i]
 .dsimp only[j]
  omega
 rwa[i]
end
end ProximityPrize.SubmissionBinaryLower.T60

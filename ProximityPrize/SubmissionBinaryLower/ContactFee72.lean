import ProximityPrize.SubmissionBinaryLower.FlatRatio72
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
section
open jZ ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA} {s:pX D} {p q r:K[X]} {R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}

local notation "∂" => rationalDerivative

private lemma lrM (x:L) {a b f d:EL} (j:a≠0) (n:b≠0) (r:f≠0)
 (q:f+1=a+b) (p:d≠0) (u:∂ a/a+d≠0) (s:0<ord x f) (o:0<ord x b):
 min (min (ord x f-1) (ord x b-1)) (ord x d)≤ord x (∂ a/a+d):=by
 by_cases z:∂ a=0
 ·rw[z,zero_div,zero_add];exact min_le_right _ _
 have e:f+b=a+1:=by
   rw[←add_zero (f+b),←Z5.add_zero 1,←add_assoc,add_right_comm f b 1,q,add_assoc a,Z5.add_zero,add_zero]
 have c:∂ (a+1)=∂ a:=by
  rw[ufR,←map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero,add_zero]
 have h:a+1≠0:=Z5.nz (by rw[c];exact z)
 have g:=ulG x r n (show f+b≠0 by rw[e];exact h)
 rw[e] at g
 have t:0<ord x (a+1):=lt_of_lt_of_le (lt_min s o) g
 have m:=(uiJ x (one_ne_zero:(1:EL)≠0) h (by simpa only[ord_one] using t)).2
 rw[add_comm 1,add_assoc,Z5.add_zero,add_zero,ord_one] at m
 have k:=ugV x h (by rw[c];exact z)
 rw[c] at k
 have l:=ulG x (div_ne_zero z j) p u
 rw[Xq x z j,m] at l
 clear*-l k g;omega

lemma hUZ (data:A.OR B r) (x:L) (m:ℤ):
 ord x (ext data.direction)=(data.Em x m).firstDirection-(data.Em x m).secondNumerator:=by
 change _=ord x (ext R)-ord x (ext (ji (A.tA B)))
 have z:=congrArg (ord x) (congrArg ext data.R_eq)
 rw[map_mul,sC x (agf data.secondG_ne) (agx data.direction_ne)] at z
 exact(eq_sub_iff_add_eq.mpr ((add_comm _ _).trans z.symm))

lemma hU0 (data:A.OR B r) (b:aeF A r) (x:L) (m:ℤ):
 ord x (ext (ji (D.gj 1)/ji jF))=(data.Em x m).middle:=by
 have d:jF≠0:=by intro c;have a:=Hv.UZ;rw[c,natDegree_zero] at a;omega
 rw[map_div₀,Xq x (agf b.bn) (agf d)]
 rfl

lemma lrS (data:A.OR B r) (o:aeF A r) (x:L) (e:K[X])
 (q:B.den=e^(2^5)) {f:EL} (T:rho data=f^((2:ℕ)^0))
 {j:oY} {m:ℤ} (p:aaH j (data.Em x m))
 (y:∂ (ext (ji (D.gj 1)/ji jF)*ext data.direction)≠0):
 let n:=data.Em x m
 let i:=j.qW
 let g:=n.secondNumerator
 let r:=2*n.terminalDenominator+n.finalSource
 let w:=g-n.firstDirection
 let l:=ext (ji (D.gj 1)/ji jF)
 let h:=ord x (∂ (l*ext data.direction)/(l*ext data.direction))+ord x l
 ∀ b:ℤ,b≤n.middle →
   b-(b-w)%2≤h ∧
   (0<ord x f->r+i<2*g →
    min (min (b+ord x f-1) (b+g-(r+i)/2-1)) (2*r-n.finalSource-n.leading)≤h):=by
 intro n i g t w l h b u
 have I:ord x l=n.middle:=hU0 data o x m
 have ud:ord x (ext data.direction)= -w:=by rw[hUZ data x m];dsimp only[w,g,n];omega
 have nz:=Z5.nz y
 constructor
 ·have J:=ugV x nz y
  have R:ord x (l*ext data.direction)=n.middle-w:=by
    rw[sC x (left_ne_zero_of_mul nz) (agx data.direction_ne),I,ud];omega
  change ord x (l*ext data.direction)-ord x (l*ext data.direction)%2≤_ at J
  dsimp only[h]
  rw[Xq x y nz,I,R]
  rw[R] at J
  clear*-J u;omega
 intro fp G
 let a:=ext (apk data)
 let c:=ext (aQ5 A B)
 let d:=(ext (A.arz B))^4/((ext (ji (C A.gamma)))^4*ext (A.Rq B)*ext (ji A.Y))
 have V:c≠0:=agx (div_ne_zero (mul_ne_zero (adZ data.secondG_ne) (adZ A.lU.abU)) data.aOH)
 have v:=agf (C_ne_zero.mpr A.gamma_ne)
 have N:ext (ji A.Y)≠0:=agf (uic A.lU.coprime).ne_zero
 have z:=agx (A.ulL B)
 have M:=agx data.aOH
 have nd:d≠0:=div_ne_zero (pow_ne_zero _ M) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ v) z) N)
 have hm:=p.middle_lower
 have Q:=p.first_factor
 have U:=p.second_factor
 have P:=p.D_eq
 have ii:=p.first_source_simple
 have fr:=p.first_denominator_nonneg
 have F:ord x c=g+n.firstDenominator-n.crossPolynomial:=(u2r data x).2
 have O:g-(t+i)/2≤ord x c:=by
   rw[F]
   dsimp only[t,n,i]
   have nn:=p.leading_nonneg
   have ni:0≤j.qW:=by cases j <;> decide
   clear*-hm Q U P ii fr nn ni;omega
 have W:0<ord x c:=by clear*-O G;omega
 have dc:ord x d=4*n.crossPolynomial-n.finalSource-n.initialSource:=by
  have zg:ord x (ext (ji (C A.gamma)))=0:=by
   rw[LD]
   simp[A.gamma_ne]
  dsimp only[d]
  rw[Xq x (pow_ne_zero _ M) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ v) z) N),tI x M,
     sC x (mul_ne_zero (pow_ne_zero _ v) z) N,sC x (pow_ne_zero _ v) z,tI x v,zg]
  change (↑(4:ℕ):ℤ)*n.crossPolynomial-((↑(4:ℕ):ℤ)*0+n.finalSource+n.initialSource)=_
  norm_num;ring
 have s:ord x d+n.middle=2*t-n.finalSource-n.leading:=by
  rw[dc]
  dsimp only[t,n]
  clear*-Q U P;omega
 have S:∂ a/a+d=∂ (l*ext data.direction)/(l*ext data.direction):=ejb data e q
 have e1:f+1=a+c:=by
  have H:rho data=f:=by simpa using T
  rw[←H];exact uwA data
 have fn:f≠0:=by
  have H:rho data=f:=by simpa using T
  rw[←H];exact aXd data
 have k:=lrM x (u39 data) V fn e1 nd (by rw[S];exact div_ne_zero y nz) fp W
 rw[S] at k
 dsimp only[h];rw[I]
 clear*-k s u O;omega
/-- The order of a nonzero sum follows the smaller summand unless the orders TG. -/
def blV (a b c:ℤ):Prop:=
 (c=a/\a≤b)\/(c=b/\b≤a)\/(a=b/\a≤c)

private lemma dvT (x:L) {a b c:EL} (e:a≠0) (f:b≠0) (j:c≠0)
 (k:c=a+b):blV (ord x a) (ord x b) (ord x c):= by
 subst c
 unfold blV
 rcases lt_trichotomy (ord x a) (ord x b) with h|d|g
 · left
   rw[(uiJ x e f h).2]
   exact⟨rfl,h.le⟩
 · right
   right
   exact⟨d,by simpa only[←d,min_self] using ulG x e f j⟩
 right
 left
 rw[add_comm,(uiJ x f e g).2]
 exact⟨rfl,g.le⟩

private lemma dwD (x:L) {a:EL} (h:∂ a≠0):ord x (∂ a)%2=0:= by
 have b:Hj a≠0:=by
  intro c
  apply h
  rw[rationalDerivative,c,zero_pow (by decide)]
 rw[rationalDerivative,tI x b,Nat.cast_ofNat]
 omega

/-- dFs from the two summands of the aed identity and their derivatives. -/
structure dwo (r e w g a z mid fd ab7 u n D chi h:ℤ):Prop where
 unit:blV u 0 n
 value:blV (z+a+2*g-w-r) (g+fd-ab7) n
 agX:(h-w)%2=0/\(D+u)%2=0
 chi_lower:fd-ab7-1≤chi/\chi%2=0
 derivative:
  (h=2*r-e-a/\D+u=g+chi) ∨
  ∃ order:ℤ,blV h (2*r-e-a) order ∧
   (z+a+2*g-w-r+order-mid)%2=0 ∧ -1≤order-mid ∧
   blV (z+a+2*g-w-r+order-mid) (g+chi) (D+u)

/-- Equal zero derivative is handled before introducing a charge for its order. -/
structure dt9 (r e w g a z mid fd ab7 u n D h:ℤ):Prop where
 unit:blV u 0 n
 value:blV (z+a+2*g-w-r) (g+fd-ab7) n
 agX:(h-w)%2=0/\(D+u)%2=0
 derivative:
  blV h (2*r-e-a) (D+u-(z+a+2*g-w-r)+mid) ∧
   -1≤D+u-(z+a+2*g-w-r)

lemma ibG (data:A.OR B r) (W:aeF A r) (x:L)
 (J e:K[X]) (wb:A.tA B=J^(2^5)) (wa:B.den=e^(2^5))
 {f:EL} (F:∂ f≠0) (hf:rho data=f^((2:ℕ)^0))
 {wc:oY} {m:ℤ} (pr:aaH wc (data.Em x m))
 (dl:∂ (ext (ji (D.gj 1)/ji jF)*ext data.direction)≠0):
 let s:=data.Em x m
 let t:=2*s.terminalDenominator+s.finalSource
 let w:=s.secondNumerator-s.firstDirection
 let u:=ord x f
 let n:=ord x (f+1)
 let o:=ord x (∂ f/f)
 let l:=ext (ji (D.gj 1)/ji jF)
 let h:=ord x (∂ (l*ext data.direction)/(l*ext data.direction))+ord x l
 (∂ (uuL A B)=0 →
  dt9 t s.finalSource w s.secondNumerator s.leading s.secondDenominator
   s.middle s.firstDenominator s.crossPolynomial u n o h) ∧
 (∂ (uuL A B)≠0 →
  dwo t s.finalSource w s.secondNumerator s.leading s.secondDenominator
   s.middle s.firstDenominator s.crossPolynomial u n o (ord x (∂ (uuL A B))) h):= by
 intro s t w u n o l h
 let H:=ext (apk data)
 let G:=ext (ji (A.tA B))
 let U:=uuL A B
 let V:=l*ext data.direction
 let N:=∂ V/V
 let d:=(ext (A.arz B))^4/((ext (ji (C A.gamma)))^4*ext (A.Rq B)*ext (ji A.Y))
 have hn:H≠0:=u39 data
 have gn:G≠0:=agf data.secondG_ne
 have fd:ji A.lU.den≠0:=adZ A.lU.abU
 have v:A.arz B≠0:=right_ne_zero_of_mul data.abU
 have un:U≠0:=agx (div_ne_zero fd v)
 have ng:=agf (C_ne_zero.mpr A.gamma_ne)
 have ny:ext (ji A.Y)≠0:=agf (uic A.lU.coprime).ne_zero
 have nt:=agx (A.ulL B)
 have nc:=agx v
 have cn:d≠0:=div_ne_zero (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny)
 have vn:V≠0:=Z5.nz dl
 have Ln:N≠0:=div_ne_zero dl vn
 have fn:f≠0:=Z5.nz F
 have fw:f+1≠0:=by
  intro hz
  have eq:f=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  apply F
  rw[eq,Z5.derivative_one]
 have wd:rho data=f:=by simpa using hf
 have Q:f+1=H+G*U:=by
  rw[←wd,uwA]
  change _=ext (apk data)+ext (ji (A.tA B))*ext (ji A.lU.den/A.arz B)
  rw[←map_mul,←mul_div_assoc]
  rfl
 have lm:ord x l=s.middle:=hU0 data W x m
 have gd:ord x G=s.secondNumerator:=rfl
 have vd:ord x V=s.middle-w:=by
  dsimp only[V]
  rw[sC x (left_ne_zero_of_mul vn) (agx data.direction_ne),lm,hUZ data x m]
  change s.middle+(s.firstDirection-s.secondNumerator)=_
  dsimp only[w]
  omega
 have M:ord x N=h-s.middle:=by
  change ord x N=ord x N+ord x l-s.middle
  rw[lm]
  omega
 have I:blV u 0 n:=by
  simpa only[ord_one] using dvT x fn one_ne_zero fw rfl
 have ho:ord x H=s.secondDenominator+s.leading+2*s.secondNumerator-w-t:=by
  have q:ord x H=s.secondDenominator+s.leading+
    2*(s.secondNumerator-3*s.terminalDenominator)+s.resultantDirection-
      2*s.terminalVOrder-s.finalSource:=(u2r data x).1
  have ve:=pr.V_eq
  have se:=pr.S_eq
  have de:=pr.det_eq
  dsimp only[s,t,w] at *
  clear*-q ve se de
  omega
 have uo:ord x U=s.firstDenominator-s.crossPolynomial:=by
  dsimp only[U,uuL]
  rw[map_div₀,Xq x (agx fd) nc]
  rfl
 have co:ord x d=2*t-s.finalSource-s.leading-s.middle:=by
  have zg:ord x (ext (ji (C A.gamma)))=0:=by
   rw[LD]
   simp[A.gamma_ne]
  dsimp only[d]
  rw[Xq x (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny),tI x nc,
    sC x (mul_ne_zero (pow_ne_zero _ ng) nt) ny,sC x (pow_ne_zero _ ng) nt,tI x ng,zg]
  change ↑(4:ℕ)*s.crossPolynomial-(↑(4:ℕ)*0+s.finalSource+s.initialSource)=_
  norm_num
  have ff:=pr.first_factor
  have sf:=pr.second_factor
  have te:=pr.D_eq
  dsimp only[s,t] at *
  clear*-ff sf te
  omega
 have c:blV (s.secondDenominator+s.leading+2*s.secondNumerator-w-t)
     (s.secondNumerator+s.firstDenominator-s.crossPolynomial) n:=by
  have b:=dvT x hn (mul_ne_zero gn un) fw Q
  rw[sC x gn un,ho,gd,uo,←add_sub_assoc] at b
  exact b
 have fo:ord x (∂ f)=o+u:=by
  dsimp only[o,u]
  rw[Xq x F fn,sub_add_cancel]
 have z:(h-w)%2=0/\(o+u)%2=0:=by
  constructor
  ·have he:=dwD x dl
   have ho:h=ord x N+ord x l:=rfl
   have hv:ord x N=ord x (∂ V)-(s.middle-w):=Xq x dl vn |>.trans (by rw[vd])
   have e:h-w=ord x (∂ V):=by clear*-ho hv lm;omega
   rwa[e]
  rw[←fo]
  exact dwD x F
 have dg:∂ G=0:=by
  dsimp only[G]
  rw[wb,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,Z5.uzS]
 have R:∂ f=∂ H+G*∂ U:=by
  have p:=congrArg rationalDerivative Q
  rw[ufR,Z5.derivative_one,add_zero,ufR,TA,dg,zero_mul,zero_add] at p
  exact p
 have lg:∂ H/H+d=N:=ejb data e wa
 have g (y:∂ H≠0):
   blV h (2*t-s.finalSource-s.leading) (ord x (∂ H)-ord x H+s.middle) ∧
   -1≤ord x (∂ H)-ord x H:=by
  have S:∂ H/H=N+d:=by
   rw[←lg,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have b:=dvT x Ln cn (div_ne_zero y hn) S
  rw[Xq x y hn,M,co] at b
  have i:=ugV x hn y
  change ord x H-ord x H%2≤_ at i
  constructor
  ·unfold blV at b ⊢
   omega
  omega
 constructor
 ·intro P
  change ∂ U=0 at P
  have de:∂ f=∂ H:=by rwa[P,mul_zero,add_zero] at R
  have y:∂ H≠0:=by rw[←de];exact F
  have eq:ord x (∂ H)=o+u:=de ▸ fo
  have b:=g y
  rw[eq,ho] at b
  exact⟨I,c,z,b⟩
 intro P
 change ∂ U≠0 at P
 have O:=sC x gn P
 have k:s.firstDenominator-s.crossPolynomial-1≤ord x (∂ U)/\ord x (∂ U)%2=0:=by
  have b:=ugV x un P
  change ord x U-ord x U%2≤_ at b
  rw[uo] at b
  exact⟨by omega,dwD x P⟩
 by_cases y:∂ H=0
 ·have a:ord x d=ord x N:=by
   rw[y,zero_div,zero_add] at lg
   rw[lg]
  have b:=congrArg (ord x) R
  rw[y,zero_add,fo,O,gd] at b
  refine⟨I,c,z,k,.inl ⟨?_,b⟩⟩
  clear*-a co M
  omega
 have p:=g y
 have we:=dwD x y
 have T:=dvT x y (mul_ne_zero gn P) F R
 rw[fo,O,gd] at T
 let j:=ord x (∂ H)-ord x H+s.middle
 have eq:s.secondDenominator+s.leading+2*s.secondNumerator-w-t+j-s.middle=ord x (∂ H):=by
  dsimp only[j]
  clear*-ho
  omega
 refine⟨I,c,z,k,.inr ⟨j,p.1,?_,?_,?_⟩⟩
 ·rwa[eq]
 ·dsimp only[j]
  omega
 rwa[eq]

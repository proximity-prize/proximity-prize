import ProximityPrize.SubmissionLower.Multiplicity19
import ProximityPrize.SubmissionLower.Sprout19
import ProximityPrize.SubmissionLower.SproutInputs20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 75000000
set_option maxRecDepth 45000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn8
open Finset MvPolynomial abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
namespace dPx
variable{A R:Type} [CommRing A][CommRing R]
def low(i:J):
  Derivation ℤ (Polynomial (Poly A)) (Polynomial (Poly A)):=
 PolynomialModule.equivPolynomialSelf.compDer
  ((MvPolynomial.pderiv i:Derivation A (Poly A) (Poly A)).restrictScalars ℤ).mapCoeffs
def diff(i:Fin 5):
  Derivation ℤ (Polynomial (Poly A)) (Polynomial (Poly A)):=
 if h:i.val<4 then low ⟨i.val,h⟩ else Polynomial.derivative'.restrictScalars ℤ
def part(u:List (Fin 5))(Q:Polynomial (Poly A)):=
 u.foldl (fun P i=>diff i P) Q
def mass:List (Fin 5)→ℕ
 | []=>0
 | i :: u=>i.val+mass u
theorem fz3(i:J)(P:Polynomial (Poly A))(k:ℕ):
  (low i P).coeff k=pderiv i (P.coeff k):=rfl
theorem fQz(i:J)(P:Polynomial (Poly A)):
  diff i.castSucc P=low i P:=by simp[diff]
theorem fQD(P:Polynomial (Poly A)):
  diff 4 P=Polynomial.derivative P:=by
 rw[diff,dif_neg (by decide)]
 rfl
theorem fQB(f:A →+* R)(i:Fin 5)(P:Polynomial (Poly A)):
  diff i (P.map (MvPolynomial.map f))=(diff i P).map (MvPolynomial.map f):=by
 unfold diff
 split
 · ext k
   rw[fz3,Polynomial.coeff_map,Polynomial.coeff_map,fz3,pderiv_map]
 exact Polynomial.derivative_map _ _
theorem fQG(f:A →+* R)(u:List (Fin 5))(P:Polynomial (Poly A)):
  part u (P.map (MvPolynomial.map f))=(part u P).map (MvPolynomial.map f):=by
 induction u generalizing P with
 | nil=>rfl
 | cons i u ih=>
  change part u (diff i (P.map _))=(part u (diff i P)).map _
  rw[fQB,ih]
theorem fQE(u v:List (Fin 5))(P:Polynomial (Poly A)):
  part (u++v) P=part v (part u P):=by simp[part,List.foldl_append]
theorem dPz(u:List (Fin 5))(P:Polynomial (Poly A))(i:ℕ):
  part (u ++ List.replicate i 4) P=Polynomial.derivative^[i] (part u P):=by
 rw[fQE]
 generalize part u P=Q
 induction i generalizing Q with
 | zero=>rfl
 | succ i ih=>
  rw[List.replicate_succ,Function.iterate_succ_apply]
  change part _ (diff 4 Q)=_
  rw[fQD,ih]
theorem fQA(i:Fin 5)(P:Polynomial (Poly A)):
  (diff i P).natDegree≤P.natDegree:=by
 unfold diff
 split
 · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
   intro n hn
   rw[fz3,Polynomial.coeff_eq_zero_of_natDegree_lt hn,map_zero]
 exact(Polynomial.natDegree_derivative_le P).trans (Nat.sub_le ..)
theorem fQF(u:List (Fin 5))(P:Polynomial (Poly A)):
  (part u P).natDegree≤P.natDegree:=by
 induction u generalizing P with
 | nil=>exact le_rfl
 | cons i u ih=>exact(ih (diff i P)).trans (fQA i P)
theorem fQC{w:J→ℕ}{n:ℕ}{P:Poly E}{i:J}
  (h:abo w n P)(hne:pderiv i P≠0):w i≤n:=by
 obtain⟨a,ha⟩:=support_nonempty.mpr hne
 have hx:a+Finsupp.single i 1∈P.support:=by
  rw[mem_support_iff]
  exact left_ne_zero_of_mul (by rw[←coeff_pderiv];exact mem_support_iff.mp ha)
 have hu:=h _ hx
 rw[map_add,Finsupp.weight_single,one_smul] at hu
 omega
end dPx
variable{R:Polynomial (Poly E)}{n w:ℕ}
theorem Bidegree.fQy(h:Bidegree R n w)(i:J):
  Bidegree (dPx.low i R) (n-1) (w-i.val):=by
 intro k hk
 rw[dPx.fz3] at hk ⊢
 have hc:R.coeff k≠0:=fun he=>hk (by rw[he,map_zero])
 obtain⟨ha,hb,hd,hw⟩:=h k hc
 have h₁:1≤n-k:=dPx.fQC hd hk
 have h₂:i.val≤w-4*k:=dPx.fQC hw hk
 refine⟨by omega,by omega,?_,?_⟩
 · exact(hd.pd i).mono (by show n-k-1≤n-1-k;omega)
 exact(hw.pd i).mono (by omega)
theorem Bidegree.step(h:Bidegree R n w)(i:Fin 5):
  Bidegree (dPx.diff i R) (n-1) (w-i.val):=by
 by_cases hi:i.val<4
 · rw[dPx.diff,dif_pos hi]
   exact h.fQy ⟨i.val,hi⟩
 have hi':i=4:=by apply Fin.ext;change i.val=4;omega
 subst i
 rw[dPx.fQD]
 exact h.dOR 1
theorem Bidegree.mixed(h:Bidegree R n w)(u:List (Fin 5)):
  Bidegree (dPx.part u R) (n-u.length) (w-dPx.mass u):=by
 induction u generalizing R n w with
 | nil=>simpa[dPx.mass,dPx.part] using h
 | cons i u ih=>
  have hh:=ih (h.step i)
  rw[List.length_cons,dPx.mass,show n-(u.length+1)=n-1-u.length by omega,
    show w-(i.val+dPx.mass u)=w-i.val-dPx.mass u by omega]
  exact hh
end aaa.bn8
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn8
open Finset MvPolynomial abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{I:Ideal (Poly E)}{ι:Type}{T T₀:Finset ι}{j:ι→J→E}
  {M:aeH E J}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}{u:ℚ}
  {l s v S V n m w r p:ℕ}{R:Polynomial (Poly E)}
/-- Nonzero polynomial of bounded bidegree whose mixed partials below
order r vanish at the designated samples in the coefficient field. -/
structure Origin(d:Derivation ℤ E E) (T:Finset ι) (j:ι→J→E)
  (R:Polynomial (Poly E))(n w r:ℕ):Prop where
 akE:R≠0
 degree:Bidegree R n w
 akt:∀a:List (Fin 5),a.length<r→ ∀z∈T,
  (dPx.part a R).eval₂ (eval (j z)) (d (j z 3))=0
namespace Origin
open aaa.adI
section Lift
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
theorem read(hd:afS k d)(P:Polynomial k)(Q:Polynomial (ahI k)):
  (Q.map toE).eval₂ (eval (point E P)) (d (point E P 3)) =
   ν (Q.eval₂ (eval (state P)) (Polynomial.derivative (state P 3))):=by
 change (Q.map toE).eval₂ (eval (point E P)) (d (ν (state P 3)))=_
 rw[hd]
 induction Q using Polynomial.induction_on' with
 | add Q R hQ hR=>
  rw[Polynomial.map_add,Polynomial.eval₂_add,hQ,hR,Polynomial.eval₂_add,map_add]
 | monomial i F=>
  rw[Polynomial.map_monomial,Polynomial.eval₂_monomial,Polynomial.eval₂_monomial,
   aK0,map_mul,map_pow]
/-- The support condition is definitionally Spring.Qualified.  The input
evaluation uses the original polynomial coefficients and ordinary derivatives. -/
theorem lift{Q:Polynomial (ahI k)}(hd:afS k d)
  (P:ι→ Polynomial k)(hne:Q≠0)
  (hq:∀i,Q.coeff i≠0→i≤n∧4*i≤w ∧
   Q.coeff i∈box k (n-i) (w-4*i) (w-4*i))
  (hit:∀a:List (Fin 5),a.length<r→ ∀z∈T,
   (dPx.part a Q).eval₂ (eval (state (P z))) (Polynomial.derivative (state (P z) 3))=0):
  Origin d T (fun z=>point E (P z)) (Q.map toE) n w r:=by
 have hinj:Function.Injective toE:=MvPolynomial.map_injective _ (IsFractionRing.injective ..)
 refine⟨?_,?_,?_⟩
 · intro he
   apply hne
   exact Polynomial.map_injective toE hinj (by rw[he,Polynomial.map_zero])
 · intro i hi
   rw[Polynomial.coeff_map] at hi ⊢
   obtain⟨ha,hb,hc⟩:=hq i ((map_ne_zero_iff _ hinj).mp hi)
   obtain⟨hf,hg⟩:=aF7.mp hc
   refine⟨ha,hb,bov.acJ ?_ ?_⟩
   · rw[Raw.ajn];exact hf
   rw[←Raw.ajo (E:=E)] at hg
   exact fun a ha=>(Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hg
 intro a ha z hz
 rw[dPx.fQG,read hd,hit a ha z hz,map_zero]
end Lift
theorem restrict(o:Origin d T₀ j R n w r)(ht:T⊆T₀):
  Origin d T j R n w r:=
 ⟨o.akE,o.degree,fun a ha z hz=>o.akt a ha z (ht hz)⟩
theorem descend(o:Origin d T j R n w r){a:List (Fin 5)}(he:dPx.part a R≠0):
  Origin d T j (dPx.part a R) (n-a.length) (w-dPx.mass a) (r-a.length):=by
 refine⟨he,o.degree.mixed a,?_⟩
 intro b hb z hz
 rw[←dPx.fQE]
 exact o.akt _ (by rw[List.length_append];omega) z hz
theorem transfer(o:Origin d T j R n w r)
  (agl:afQ B I T j s v l u m)(hs:af0 B l s v)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)
  (ha:n+R.natDegree*S≤ m*s)(hb:w+R.natDegree*V≤ m*v)
  (hreg:∀z∈T,M.Regular d (j z))
  (path:dPq φ d δ M)(hy:Coordinates φ δ)(hk:RingHom.ker φ=I)
  (a:List (Fin 5))(hl:a.length<r):
  ((dPx.part a R).map φ).eval (boL φ δ 4)=0:=by
 have hn:=dPx.fQF a R
 exact(o.degree.mixed a).aum agl hs h₁ h₂
  ((Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_right S hn)).trans ha)
  ((Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_right V hn)).trans hb)
  hreg path hy hk (o.akt a hl)
/-- After an arbitrary word of ordinary partials, all remaining W derivatives
vanish through the indicated order. The statement includes the zero polynomial. -/
theorem roots[CharP E p](o:Origin d T j R n w r)
  (agl:afQ B I T j s v l u m)(hs:af0 B l s v)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)
  (ha:n+R.natDegree*S≤ m*s)(hb:w+R.natDegree*V≤ m*v)
  (hreg:∀z∈T,M.Regular d (j z))
  (path:dPq φ d δ M)(hy:Coordinates φ δ)(hk:RingHom.ker φ=I)
  (hp:p≠0)(hr:r≤p)(a:List (Fin 5)):
  (Polynomial.X-Polynomial.C (boL φ δ 4))^(r-a.length) ∣
   (dPx.part a R).map φ:=by
 letI:CharP F p:=dOQ hp φ
 apply dPB (by omega:r-a.length≤p)
 intro i hi
 have hx:=o.transfer agl hs h₁ h₂ ha hb hreg path hy hk (a++List.replicate i 4)
  (by rw[List.length_append,List.length_replicate];omega)
 rwa[Polynomial.iterate_derivative_map,←dPx.dPz]
end Origin
end aaa.bn8
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn8
open Finset MvPolynomial abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{R Q:Polynomial (Poly E)}{n w r i k j t q:ℕ}{W:F}{P:Poly E}
def Normal(a:List J):Prop:= ∀i∈a,2≤ i.val
def bow(a:List J)(P:Poly E):=
 a.foldl (fun f i=>pderiv i f) P
/-- Normal order at the generic point, using only the last two coordinates. -/
def boY(φ:Poly E →+* F)(P:Poly E)(k:ℕ):Prop:=
 ∀a:List J,Normal a→a.length<k→φ (bow a P)=0
theorem boY.mono(h:boY φ P k)(ht:t≤k):boY φ P t:=
 fun a ha hl=>h a ha (hl.trans_le ht)
theorem boY.zero(h:boY φ P k)(hk:0<k):φ P=0:=
 h [] (by simp[Normal]) hk
theorem Normal.tail{a:List J}{j:J}(h:Normal (j::a)):Normal a:=
 fun i hi=>h i (List.mem_cons_of_mem _ hi)
theorem Normal.mass{a:List J}(h:Normal a):
  2*a.length≤dPx.mass (a.map Fin.castSucc):=by
 induction a with
 | nil=>exact le_rfl
 | cons i a ih=>
  rw[List.length_cons,List.map_cons,dPx.mass,Fin.val_castSucc]
  have hi:=h i (List.mem_cons_self ..)
  have hh:=ih h.tail
  omega
theorem nps(a:List J)(R:Polynomial (Poly E))(i:ℕ):
  (dPx.part (a.map Fin.castSucc) R).coeff i=bow a (R.coeff i):=by
 induction a generalizing R with
 | nil=>rfl
 | cons j a ih=>
  change (dPx.part (a.map Fin.castSucc) (dPx.diff j.castSucc R)).coeff i =
   bow a (pderiv j (R.coeff i))
  rw[dPx.fQz,ih,dPx.fz3]
theorem Bidegree.npr(h:Bidegree R n w)(hn:n≤ i)(hw:w≤j):Bidegree R i j:=by
 intro k hk
 obtain⟨ha,hb,hc⟩:=h k hk
 exact⟨ha.trans hn,hb.trans hw,hc.mono (by omega) (by omega)⟩
/-- All mixed jets vanish. This is obtained directly by Origin.roots. -/
def npp(φ:Poly E →+* F)(W:F)(R:Polynomial (Poly E))(r:ℕ):Prop:=
 ∀a:List (Fin 5),(Polynomial.X-Polynomial.C W)^(r-a.length)∣(dPx.part a R).map φ
/-- A nonvanishing auxiliary equation recovered at normal order t.
Its effective W-degree q may exceed the monitored coefficient index i. -/
structure Slice(φ:Poly E →+* F) (W:F) (Q:Polynomial (Poly E))
  (n w r i t q:ℕ):Prop where
 degree:Bidegree Q (n-t) (w-2*t)
 akE:Q.map φ≠0
 root:(Polynomial.X-Polynomial.C W)^(r-t)∣Q.map φ
 a9j:(Q.map φ).natDegree=q
 index:i≤q
 mult:r-t≤q
theorem Slice.cost(h:Slice φ W Q n w r i t q):
  φ (Q.coeff q)≠0∧q≤n-t∧4*q≤w-2*t ∧
   bov (Q.coeff q) (n-t-q) (w-2*t-4*q):=by
 have ha:=npq h.akE
 rw[h.a9j] at ha
 exact⟨ha,h.degree.dOO ha⟩
theorem npp.choose(h:npp φ W R r)(hd:Bidegree R n w)
  (i k:ℕ)(hk:k≤r):
  boY φ (R.coeff i) k∨ ∃t<k, ∃Q q,q≤R.natDegree∧Slice φ W Q n w r i t q:=by
 by_cases hf:boY φ (R.coeff i) k
 · exact Or.inl hf
 right
 unfold boY at hf
 push Not at hf
 obtain⟨a,ha,hl,he⟩:=hf
 let Q:=dPx.part (a.map Fin.castSucc) R
 have hq:(Q.map φ).coeff i≠0:=by
  rw[Polynomial.coeff_map,show Q.coeff i=_ from nps a R i]
  exact he
 have hn:Q.map φ≠0:=fun hz=>hq (by rw[hz,Polynomial.coeff_zero])
 have hd':Bidegree Q (n-a.length) (w-2*a.length):=by
  have hg:=hd.mixed (a.map Fin.castSucc)
  rw[List.length_map] at hg
  exact hg.npr le_rfl (Nat.sub_le_sub_left ha.mass _)
 have hr:(Polynomial.X-Polynomial.C W)^(r-a.length)∣Q.map φ:=by
  simpa only[List.length_map] using h (a.map Fin.castSucc)
 have hu:=Polynomial.natDegree_le_of_dvd hr hn
 rw[Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] at hu
 exact⟨a.length,hl,Q,(Q.map φ).natDegree,
  (Polynomial.natDegree_map_le ..).trans (dPx.fQF _ R),
  hd',hn,hr,rfl,Polynomial.le_natDegree_of_ne_zero hq,hu⟩
theorem npp.forced(h:npp φ W R r)(hd:Bidegree R n w)(i:ℕ):
  boY φ (R.coeff i) (r-R.natDegree):=by
 refine(h.choose hd i _ (Nat.sub_le r R.natDegree)).resolve_right ?_
 rintro ⟨t,ht,Q,q,hq,he⟩
 have:=he.mult
 omega
theorem npp.leading(h:npp φ W R r)(hd:Bidegree R n w)
  (hlive:R≠0)(hk:k≤r):
  (∃P:Poly E,P≠0∧bov P (n-R.natDegree) (w-4*R.natDegree)∧boY φ P k) ∨
   (∃t<k, ∃Q,Slice φ W Q n w r R.natDegree t R.natDegree):=by
 rcases h.choose hd R.natDegree k hk with htop|⟨t,ht,Q,q,hq,he⟩
 · left
   have hn:R.coeff R.natDegree≠0:=by
    rw[Polynomial.coeff_natDegree,Polynomial.leadingCoeff_ne_zero];exact hlive
   exact⟨_,hn,(hd _ hn).2.2,htop⟩
 have:=le_antisymm hq he.index
 subst q
 exact Or.inr ⟨t,ht,Q,he⟩
end aaa.bn8
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.nFt
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => ahI k
local notation "T" => Polynomial (ahI k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
variable{P Q:T}
def low(i:Fin 4):Derivation ℤ T T:=
 PolynomialModule.equivPolynomialSelf.compDer
  ((MvPolynomial.pderiv i:Derivation (Polynomial k) Form₄ Form₄).restrictScalars ℤ).mapCoeffs
theorem fz3(i:Fin 4)(P:T)(j:ℕ):
  (low i P).coeff j=MvPolynomial.pderiv i (P.coeff j):=rfl
theorem uKC(i:Fin 4)(f:Form₄):
  low i (C f)=C (MvPolynomial.pderiv i f):=by
 ext j
 simp only[fz3,coeff_C]
 split<;>simp
theorem uKD(i:Fin 4):
  low i (Polynomial.X:T)=0:=by
 ext j
 simp only[fz3,coeff_X,coeff_zero]
 split<;>simp
def diff(i:Fin 5):Derivation ℤ T T:=
 if h:i.val<4 then low ⟨i.val,h⟩ else derivative'.restrictScalars ℤ
theorem uKz(i:Fin 4):
  (diff i.castSucc:Derivation ℤ T T)=low i:=by simp[diff]
theorem uKA(P:T):diff 4 P=derivative P:=by
 rw[diff,dif_neg (by decide)]
 rfl
theorem uKB(i:Fin 5)(f:Polynomial k):
  diff i (C (cc f))=0:=by
 rw[diff]
 split
 · rw[uKC,MvPolynomial.pderiv_C,map_zero]
 · exact derivative_C
end aaa.adI.nFt
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.nFt
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => ahI k
local notation "T" => Polynomial (ahI k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
variable{P Q:T}
def mult{R:Type} [CommRing R](P:R)(d:Derivation ℤ R R):Derivation ℤ R R:=P•d
theorem uKO{R:Type} [CommRing R](P:R)(d:Derivation ℤ R R)(Q:R):
  mult P d Q=P*d Q:=rfl
def uKQ(α:k)(i:Fin 5):Derivation ℤ T T:=
 mult (C (aGg α)) (diff i)+if h:(i:ℕ)+1<5 then
  mult (((i:ℕ)+1:ℕ):T) (diff ⟨(i:ℕ)+1,h⟩) else 0
def minus{R:Type} [CommRing R](x y:Derivation ℤ R R):Derivation ℤ R R:=
 x+mult (-1) y
theorem uKN{R:Type} [CommRing R](x y:Derivation ℤ R R)(P:R):
  minus x y P=x P-y P:=by
 change x P+(-1)*y P=x P-y P
 ring
def direct(α:k)(i:Fin 5):Derivation ℤ T T:=
 ![low (k:=k) 0,minus (mult (C (aGg α)) (low 0)) (low 1),
   minus (mult (C (aGg α)) (low 1)) (low 2),minus (mult (C (aGg α)) (low 2)) (low 3),diff (k:=k) 4] i
def scale(i:Fin 5):ℤ:= ![1,1,-2,6,-24] i
theorem uKR(α:k)(i:Fin 5)(P:T):
  uKQ α i P=C (aGg α)*diff i P +
   if h:(i:ℕ)+1<5 then ((((i:ℕ)+1:ℕ):T)*diff ⟨(i:ℕ)+1,h⟩ P) else 0:=by
 unfold uKQ
 split<;>simp[Derivation.add_apply,uKO]
theorem uKM(α:k)(i:Fin 5)(f:Polynomial k):
  direct α i (C (cc f))=0:=by
 have hx (j:Fin 4):low j (C (cc f))=0:=by rw[uKC,MvPolynomial.pderiv_C,map_zero]
 fin_cases i
 · exact hx 0
 · change minus (mult (C (aGg α)) (low 0)) (low 1) (C (cc f))=0
   rw[uKN,uKO,hx,hx,mul_zero];exact sub_self _
 · change minus (mult (C (aGg α)) (low 1)) (low 2) (C (cc f))=0
   rw[uKN,uKO,hx,hx,mul_zero];exact sub_self _
 · change minus (mult (C (aGg α)) (low 2)) (low 3) (C (cc f))=0
   rw[uKN,uKO,hx,hx,mul_zero];exact sub_self _
 · exact uKB 4 f
theorem uKP(α:k)(i:Fin 5)(f:Polynomial k):
  uKQ α i (C (cc f))=0:=by
 rw[uKR]
 split<;>simp[uKB]
theorem uKL(i:Fin 5)(f:Polynomial k)(P:T):
  diff i (C (cc f)*P)=C (cc f)*diff i P:=by
 rw[Derivation.leibniz,uKB,smul_eq_mul,smul_eq_mul,mul_zero,add_zero]
end aaa.adI.nFt
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.nFt
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => ahI k
local notation "T" => Polynomial (ahI k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
variable{u:Fin 5}
def uKW(α β:k)(u:Fin 5)(P:T):Prop:=
 direct α u (mWl α β P)=(scale u:T)*mWl α β (uKQ α u P)
theorem uKW.add{P Q:Polynomial (ahI k)}(h:uKW α β u P)(g:uKW α β u Q):uKW α β u (P+Q):=by
 unfold uKW at h g ⊢
 rw[map_add,map_add,h,g,map_add,map_add,mul_add]
theorem uKW.mul{P Q:Polynomial (ahI k)}(h:uKW α β u P)(g:uKW α β u Q):uKW α β u (P*Q):=by
 unfold uKW at h g ⊢
 rw[map_mul,Derivation.leibniz,h,g,Derivation.leibniz]
 simp only[smul_eq_mul,map_add,map_mul]
 ring
theorem uKW.num(α β:k)(u:Fin 5)(p:Polynomial k):
  uKW α β u (C (cc p)):=by
 rw[uKW,uKx,aHo,uKM,uKP,map_zero,mul_zero]
theorem uLa(u:Fin 5):
  diff u (Polynomial.X:T)=if u.val<4 then 0 else 1:=by
 rw[diff]
 split
 · rw[uKD]
 · exact derivative_X
theorem uK7(u:Fin 5)(j:Fin 4):
  diff u (C (xx j):T)=if u.val=j.val then 1 else 0:=by
 rw[diff]
 split
 next h=>
  rw[uKC,MvPolynomial.pderiv_X]
  simp[Pi.single_apply,Fin.ext_iff,eq_comm]
 next h=>
  rw[if_neg (by omega)]
  exact derivative_C
theorem uK6{R:Type} [CommRing R](D:Derivation ℤ R R)(n:ℕ) [n.AtLeastTwo]:
  D (OfNat.ofNat n:R)=0:=D.map_natCast n
theorem uKW.outer(α β:k)(u:Fin 5):uKW α β u Polynomial.X:=by
 have h₂₄ (v:Fin 4):low v (24:T)=0:=(low v).map_natCast 24
 rw[uKW,uKy,uKR]
 simp only[uLa]
 fin_cases u <;>
  norm_num[h₂₄,scale,direct,uKN,uKO,top,uKC,uKD,
   MvPolynomial.pderiv_X,MvPolynomial.pderiv_C,uKA,
   Derivation.leibniz,Derivation.map_natCast,uK6,_root_.map_ofNat,
   smul_eq_mul,derivative_mul,uKx,aGg,aHo]<;>ring
end aaa.adI.nFt
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.nFt
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => ahI k
local notation "T" => Polynomial (ahI k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
theorem uKW.inner(α β:k)(u:Fin 5)(j:Fin 4):uKW α β u (C (xx j)):=by
 have h₂ (v:Fin 4):low v (2:T)=0:=(low v).map_natCast 2
 have h₆ (v:Fin 4):low v (6:T)=0:=(low v).map_natCast 6
 rw[uKW,uKx,aHp,uKR]
 simp only[uK7]
 fin_cases j<;>fin_cases u <;>
  norm_num[h₂,h₆,scale,direct,uKN,uKO,uKC,uKD,
   MvPolynomial.pderiv_X,MvPolynomial.pderiv_C,uKA,aGe,
   Derivation.leibniz,Derivation.map_natCast,uK6,_root_.map_ofNat,
   smul_eq_mul,derivative_pow,derivative_mul,uKx,aGg,aHo]<;>ring
theorem uKX(α β:k)(u:Fin 5)(P:T):uKW α β u P:=by
 have hF (f:Form₄):uKW α β u (C f):=by
  induction f using MvPolynomial.induction_on with
  | C f=>exact uKW.num α β u f
  | add f g hf hg=>rw[map_add];exact hf.add hg
  | mul_X f j hf=>rw[map_mul];exact hf.mul (uKW.inner α β u j)
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>exact hp.add hq
 | monomial n f=>
  rw[←C_mul_X_pow_eq_monomial]
  induction n with
  | zero=>rw[pow_zero,mul_one];exact hF f
  | succ n h=>rw[pow_succ,←mul_assoc];exact h.mul (uKW.outer α β u)
end aaa.adI.nFt
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.nFt
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => ahI k
local notation "T" => Polynomial (ahI k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
variable[CharP k 2130706433]
theorem nt7(u:Fin 5):IsUnit (scale u:T):=by
 let φ:k →+* T:=C.comp ((cc).comp (C:k →+* Polynomial k))
 have hn (i:ℕ) (hi:0< i) (he:i≤24):(i:k)≠0:=by
  exact(CharP.cast_eq_zero_iff k 2130706433 i).not.mpr
   (fun h=>by have:=Nat.le_of_dvd hi h;omega)
 have hu:(scale u:k)≠0:=by
  have h₂:(2:k)≠0:=hn 2 (by decide) (by decide)
  have h₆:(6:k)≠0:=hn 6 (by decide) (by decide)
  have h₂₄:(24:k)≠0:=hn 24 (by decide) (by decide)
  fin_cases u<;>norm_num[scale,h₂,h₆,h₂₄]
 have:=(isUnit_iff_ne_zero.mpr hu).map φ
 rw[map_intCast] at this
 exact this
theorem Flat.step{P:Polynomial (ahI k)}(h:Flat α β m P)(u:Fin 5):
  Flat α β m (uKQ α u P):=by
 unfold Flat at *
 apply(nt7 (k:=k) u).dvd_mul_left.mp
 have hh:=uKX α β u P
 unfold uKW at hh
 rw[←hh]
 obtain⟨Q,hQ⟩:=h
 rw[hQ,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
 have hm:direct α u (C (aGg α^m))=0:=by
  rw[aGg,←map_pow (cc),uKM]
 rw[hm,mul_zero,add_zero]
 exact dvd_mul_right _ _
def mixed(l:List (Fin 5))(P:T):T:=l.foldl (fun Q u=>diff u Q) P
def aef(α:k)(l:List (Fin 5))(P:T):T:=
 l.foldl (fun Q u=>uKQ α u Q) P
theorem Flat.iter{P:Polynomial (ahI k)}(h:Flat α β m P)(l:List (Fin 5)):
  Flat α β m (aef α l P):=by
 induction l generalizing P with
 | nil=>exact h
 | cons i l ih=>exact ih (h.step i)
theorem uKY(l:List (Fin 5))(P Q:T):
  mixed l (P+Q)=mixed l P+mixed l Q:=by
 induction l generalizing P Q with
 | nil=>rfl
 | cons i l ih=>
  change mixed l (diff i (P+Q))=mixed l (diff i P)+mixed l (diff i Q)
  rw[map_add,ih]
theorem uKZ(l:List (Fin 5))(F:Polynomial k)(P:T):
  mixed l (C (cc F)*P)=C (cc F)*mixed l P:=by
 induction l generalizing P with
 | nil=>rfl
 | cons i l ih=>
  change mixed l (diff i (C (cc F)*P))=C (cc F)*mixed l (diff i P)
  rw[uKL,ih]
end aaa.adI.nFt
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.nFt
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => ahI k
local notation "T" => Polynomial (ahI k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
variable[CharP k 2130706433]
def aqL:List (Fin 5)→ℕ
 | []=>0
 | x :: u=>x.val+aqL u
theorem kZK(u:List (Fin 5)):mixed u (0:T)=0:=by
 induction u with
 | nil=>rfl
 | cons i u ih=>
  change mixed u (diff i (0:T))=0
  rw[map_zero,ih]
theorem uLh(u:List (Fin 5))(n:ℕ)(P:T):
  mixed u ((n:T)*P)=(n:T)*mixed u P:=by
 have he:=uKZ u n P
 simpa only[map_natCast] using he
theorem uLi(α:k)(u:List (Fin 5))(i:Fin 5)(P:T):
  mixed u (uKQ α i P) =
  C (aGg α)*mixed (i::u) P +
  if h:i.val+1<5 then ((i.val+1:ℕ):T)*mixed (⟨i.val+1,h⟩::u) P else 0:=by
 rw[uKR,uKY,aGg,uKZ]
 split
 · rw[uLh]
   rfl
 · rw[kZK]
   rfl
variable{R:Type} [CommRing R]
theorem uLj(f:T →+* R)(α:k)(u:List (Fin 5))(i:Fin 5)(P:T)
  (hz:∀j:Fin 5,i.val<j.val→f (mixed (j::u) P)=0):
  f (mixed u (uKQ α i P))=f (C (aGg α))*f (mixed (i::u) P):=by
 rw[uLi,map_add,map_mul]
 split
 next h=>rw[map_mul,hz ⟨i.val+1,h⟩ (by simp),mul_zero,add_zero]
 · rw[map_zero,add_zero]
theorem triangle(f:T →+* R)(α:k)(u:List (Fin 5))(P:T)
  (hz:∀v:List (Fin 5),v.length=u.length→aqL u<aqL v→f (mixed v P)=0):
  f (aef α u P)=f (C (aGg α))^u.length*f (mixed u P):=by
 induction u generalizing P with
 | nil=>simp[aef,mixed]
 | cons i u ih=>
  have hz' (v:List (Fin 5)) (he:v.length=u.length) (hm:aqL u<aqL v):
    f (mixed v (uKQ α i P))=0:=by
   rw[uLj f _ _ _ _ (fun j hj=>hz (j::v)
    (by simp[he]) (by simp only[aqL];omega)),hz (i::v) (by simp[he])
      (by simp only[aqL];omega),mul_zero]
  change f (aef α u (uKQ α i P))=_
  rw[ih _ hz',uLj f _ _ _ _ (fun j hj=>hz (j::u) rfl
   (by simp only[aqL];omega)),List.length_cons,pow_succ,mul_assoc]
theorem puu(u:List (Fin 5)):aqL u≤4*u.length:=by
 induction u with
 | nil=>simp[aqL]
 | cons i u ih=>
  rw[aqL,List.length_cons]
  omega
end aaa.adI.nFt
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.nFt
open Finset
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => ahI k
local notation "T" => Polynomial (ahI k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
open abk.Geometry abk.agR abk.asb aeP Raw aae
open MvPolynomial
/- The order-five contact identity and the change of variables below use
the corresponding parts of FourthEquation18 and ExtraEquation18 from the
Harry0597 certificate #1020, adapting espitau #1015, a12a547da9757db47b87bd1545a094bec36fa519.
Here the interpolation polynomial and both order parameters are arbitrary. -/
def last(P:Polynomial k):=Polynomial.derivative (state P 3)
theorem higher(α:k)(P:Polynomial k):
  aGn α^5∣4*defect (aGn α) (Polynomial.C (P.eval α)) (state P)+aGn α^4*last P:=by
 induction P using Polynomial.induction_on with
 | C x=>simp[last,defect,state]
 | add P Q hp hq=>
  convert dvd_add hp hq using 1
  simp only[last,Polynomial.eval_add,aI8,defect,map_add,Pi.add_apply]
  ring
 | monomial n x hp=>
  generalize he:Polynomial.C x*Polynomial.X^n=P at hp
  rw[pow_succ _ n,←mul_assoc,he,Polynomial.eval_mul,Polynomial.eval_X]
  have h:4*defect (aGn α) (Polynomial.C (P.eval α*α)) (state (P*Polynomial.X)) +
    aGn α^4*last (P*Polynomial.X)=Polynomial.C α *
    (4*defect (aGn α) (Polynomial.C (P.eval α)) (state P)+aGn α^4*last P) +
    aGn α^5*last P:=by
   rw[last,last,aJa]
   simp only[defect,tick,Matrix.cons_val,Pi.add_apply,aGn,map_mul,
    Polynomial.derivative_add,Polynomial.derivative_mul,Polynomial.derivative_X,state,
    Polynomial.derivative_ofNat]
   ring
  rw[h]
  exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_right ..)
def uK2(P:Polynomial k):T →+* Polynomial k:=
 Polynomial.eval₂RingHom (eval (state P)) (last P)
theorem uLg(P:Polynomial k)(f:Polynomial k):
  uK2 P (Polynomial.C (cc f))=f:=by simp[uK2]
theorem uK3(P:Polynomial k)(α:k):
  uK2 P (Polynomial.C (aGg α))=aGn α:=uLg P _
variable[CharP k 2130706433]
theorem uK4{P:Polynomial k}(hp:P.eval α=β)
  {Q:Polynomial (ahI k)}(hF:Flat α β m Q):
  aGn α^m∣uK2 P Q:=by
 subst β
 obtain⟨y,h₁,h₂,h₃,h₄⟩:=
  (aI9 α P).output (aI7 (RingHom.id (Polynomial k)))
 have ht (U:ahI k):eval y (aHn α (P.eval α) U)=eval (state P) U:=by
  induction U using MvPolynomial.induction_on with
  | C p=>rw[aHo,eval_C,eval_C]
  | add U V h k=>rw[map_add,map_add,map_add,h,k]
  | mul_X U i ih=>
   rw[map_mul,map_mul,map_mul,ih,aHp,eval_X]
   congr 1
   fin_cases i<;>simp[aGe,aGg,eval_C,eval_X,h₁,h₂,h₃,h₄]
 have h:=higher α P
 rw[defect,h₁,h₂,h₃,h₄,show aGn α^5=aGn α^4*aGn α by ring] at h
 have he:aGn α∣24*y 3+last P:=by
  apply(mul_dvd_mul_iff_left (pow_ne_zero 4 (show aGn α≠0 from Polynomial.X_sub_C_ne_zero α))).mp
  convert h using 1
  ring
 obtain⟨z,hz⟩:=he
 let w:=Polynomial.C (24:k)⁻¹
 have hn:(24:k)≠0:=by
  simpa only[Nat.cast_ofNat] using (CharP.cast_eq_zero_iff k 2130706433 24).not.mpr (by decide)
 have hw:24*w=1:=by
  rw[show w=Polynomial.C (24:k)⁻¹ by rfl,←map_ofNat (Polynomial.C (R:=k)),←map_mul,
   mul_inv_cancel₀ hn,map_one]
 let r:= -(w*z)
 have hs: -(last P)=24*(y 3+aGn α*r):=by
  change -last P=24*(y 3+aGn α * -(w*z))
  calc
   _=24*y 3-aGn α*z:=by rw[←hz];ring
   _=24*y 3-aGn α*(24*w)*z:=by rw[hw,mul_one]
   _=_:=by ring
 let ev:T →+* Polynomial k:=(eval y).comp (Polynomial.evalRingHom (cc r))
 have ev_C (F:ahI k):ev (Polynomial.C F)=eval y F:=by simp[ev]
 have ev_X:ev Polynomial.X=r:=by simp[ev]
 have hh:=_root_.map_dvd ev (show Polynomial.C (aGg α^m)∣mWl α (P.eval α) Q from hF)
 rw[ev_C,map_pow,aGg,eval_C] at hh
 have c (f:ahI k):ev (mWl α (P.eval α) (Polynomial.C f))=uK2 P (Polynomial.C f):=by
  rw[uKx,ev_C,ht]
  simp[uK2]
 have d:ev (mWl α (P.eval α) Polynomial.X)=uK2 P Polynomial.X:=by
  rw[uKy,top,map_mul,map_neg,_root_.map_ofNat,map_add,map_mul,ev_C,ev_C,ev_X,
   eval_X,aGg,eval_C]
  rw[neg_mul,←hs,neg_neg]
  simp[uK2]
 have he (V:T):ev (mWl α (P.eval α) V)=uK2 P V:=by
  induction V using Polynomial.induction_on' with
  | add F G hf hg=>rw[map_add,map_add,hf,hg,map_add]
  | monomial i x=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_mul,c,map_pow,map_pow,d,map_mul,map_pow]
 rw[he] at hh
 exact hh
end aaa.adI.nFt
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.nFt
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => ahI k
local notation "T" => Polynomial (ahI k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
open Raw
def Below(d H t:ℕ)(Q:T):Prop:=
 ∀i,Q.coeff i≠0→altitude d (Q.coeff i)+i*d+t*d<H
variable{H:ℕ}
theorem uK5(d a:ℕ):altitude d (a:Form₄)=0:=by
 have he:(a:Form₄)=cc (C (a:k)):=by simp
 apply Nat.eq_zero_of_le_zero
 rw[he,aFw]
 intro x hx
 have h':=MvPolynomial.mem_support_iff.mp hx
 by_cases h:x=0
 · subst x
   simp
 · simp[MvPolynomial.coeff_C,h,Ne.symm h] at h'
theorem Below.next{Q:Polynomial (ahI k)}(h:Below d H t Q)(u:Fin 5):
  Below d H (t+1) (diff u Q):=by
 intro i hi
 rw[diff] at hi ⊢
 split at hi
 next hu=>
  rw[dif_pos hu,fz3]
  rw[fz3] at hi
  have hh:=aKW _ hi d
  have hf:Q.coeff i≠0:=fun he=>hi (by rw[he,map_zero])
  rw[Nat.add_mul,one_mul]
  have:=h i hf
  omega
 next hu=>
  rw[dif_neg hu]
  change (derivative Q).coeff i≠0 at hi
  change altitude d ((derivative Q).coeff i)+i*d+(t+1)*d<H
  rw[coeff_derivative] at hi ⊢
  have hl:=left_ne_zero_of_mul hi
  have hr:=right_ne_zero_of_mul hi
  have ht:=h (i+1) hl
  rw[aFy hl hr,←Nat.cast_succ,uK5,Nat.add_mul,one_mul]
  rw[Nat.add_mul,one_mul] at ht
  omega
theorem Below.uK1{Q:Polynomial (ahI k)}(h:Below d H t Q)
  (u:List (Fin 5)):Below d H (t+u.length) (mixed u Q):=by
 induction u generalizing t Q with
 | nil=>exact h
 | cons i u ih=>
  rw[List.length_cons,show t+(u.length+1)=t+1+u.length by omega]
  exact ih (h.next i)
theorem Below.aNp{Q:Polynomial (ahI k)}(h:Below d H t Q)
  {P:Polynomial k}(hp:P.natDegree≤d)(hn:uK2 P Q≠0):
  (uK2 P Q).natDegree+t*d<H:=by
 have hn':Q≠0:=fun he=>hn (by rw[he,map_zero])
 obtain⟨b,hb⟩:=Polynomial.support_nonempty.mpr hn'
 have ht:=h b (Polynomial.mem_support_iff.mp hb)
 have hd:(last P).natDegree≤d:=
  (natDegree_derivative_le ..).trans ((Nat.sub_le ..).trans (aKb hp 3))
 suffices (uK2 P Q).natDegree≤H-1-t*d by omega
 change (Q.eval₂ (MvPolynomial.eval (state P)) (last P)).natDegree≤_
 rw[eval₂_eq_sum,Polynomial.sum_def]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro i hi
 refine Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (aKZ hp _)
  (Polynomial.natDegree_pow_le_of_le i hd)).trans ?_)
 have hv:=h i (Polynomial.mem_support_iff.mp hi)
 omega
end aaa.adI.nFt
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.nFt
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => ahI k
local notation "T" => Polynomial (ahI k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
open ProximityPrize.Benchmark abk.Protocol
open abk.Geometry abk.agR abk.asb aeP Raw aae
variable[CharP k 2130706433]{H:ℕ}
/-- At a hit, a step in a direction tangent to the interpolation tube
can be exchanged for an ordinary partial after spending one local zero. -/
theorem gV2{Q:Polynomial (ahI k)}{P:Polynomial k}
  (hp:P.eval α=β)(h:Flat α β m Q)(u:List (Fin 5))(hm:u.length≤ m)
  (hz:∀v:List (Fin 5),v.length=u.length→aqL u<aqL v →
     uK2 P (mixed v Q)=0):
  aGn α^(m-u.length)∣uK2 P (mixed u Q):=by
 have he:=uK4 hp (h.iter u)
 rw[triangle _ _ _ _ hz,uK3] at he
 apply(mul_dvd_mul_iff_left (pow_ne_zero u.length
  (show aGn α≠0 from Polynomial.X_sub_C_ne_zero α))).mp
 rw[←pow_add,Nat.add_sub_of_le hm]
 exact he
theorem afN{ι:Type}{pin msg:ι→k}(hi:Function.Injective pin)
  (J:Finset ι)(hj:J.card=178276){P:Polynomial k}(hd:P.natDegree≤132167)
  (akt:∀z∈J,P.eval (pin z)=msg z){Q:Polynomial (ahI k)}
  (hc:∀z∈J,Flat (pin z) (msg z) m Q)
  (hh:Below 132167 H 0 Q)(hm:r≤ m)
  (hb:H+(r-1)*46109≤ m*178276)(u:List (Fin 5))(hu:u.length<r):
  uK2 P (mixed u Q)=0:=by
 suffices hh':∀a:ℕ, ∀v:List (Fin 5),v.length<r →
   4*v.length-aqL v=a→uK2 P (mixed v Q)=0 from hh' _ u hu rfl
 intro a
 induction a using Nat.strong_induction_on with
 | ind a ih=>
  intro v hv ha
  have hv':=puu v
  have hz (w:List (Fin 5)) (hw:w.length=v.length) (hy:aqL v<aqL w):
    uK2 P (mixed w Q)=0:=
   ih (4*w.length-aqL w) (by have:=puu w;omega) w (by omega) rfl
  by_contra hn
  have low:=aLh (J:=J) (μ:=fun _=>m-v.length) hi hn
   (fun j hj=>gV2 (akt j hj) (hc j hj) v (by omega) hz)
  rw[sum_const,hj,smul_eq_mul] at low
  have high:=(hh.uK1 v).aNp hd hn
  omega
theorem uK0(ρ:K →+* k)(fam:Family)(fit:ajh fam 132167)
  {Q:Polynomial (ahI k)}(hc:∀z,Flat (aSW ρ z) (word ρ fam z) m Q)
  (hh:Below 132167 H 0 Q)(hm:r≤ m)
  (hb:H+(r-1)*46109≤ m*178276)(u:List (Fin 5))(hu:u.length<r)
  {z:K}(hz:z∈fam.aaR):
  uK2 ((fam.g z).map ρ) (mixed u Q)=0:=by
 obtain⟨J,hj,akt⟩:=aTj ρ fam hz
 exact afN (aTl ρ) J hj ((natDegree_map_le ..).trans (fit _ hz)) akt
  (fun j _=>hc j) hh hm hb u hu
end aaa.adI.nFt
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.nFt
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => ahI k
local notation "T" => Polynomial (ahI k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
open Mix Raw
def uKJ(k:Type)[Field k]:ahI k:=
 MvPolynomial.C (C ((-24:k)⁻¹))
def aLv{N:ℕ}(V:Fin N→ahI k):T:=
 Polynomial.ofFn N (fun i=>V i*(uKJ k)^i.val)
theorem uKE{N:ℕ}(V:Fin N→ahI k)(hi:i<N):
  (aLv V).coeff i=V ⟨i,hi⟩*(uKJ k)^i:=
 ofFn_coeff_eq_val_of_lt _ hi
theorem uKH{N:ℕ}(V:Fin N→ahI k)(hi:N≤ i):
  (aLv V).coeff i=0:=ofFn_coeff_eq_zero_of_ge _ hi
theorem uKK(d i:ℕ):altitude d (uKJ k^i)=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[uKJ,←map_pow (cc),←map_pow C,aFw]
 intro x hx
 have h':=MvPolynomial.mem_support_iff.mp hx
 by_cases h:x=0
 · subst x
   simp only[MvPolynomial.coeff_C,if_true,natDegree_C]
   simp
 · exfalso
   apply h'
   simp only[MvPolynomial.coeff_C,h,Ne.symm h,if_false]
def rNW(Q:T)(n w:ℕ):Prop:=
 ∀i,Q.coeff i≠0→i≤n∧4*i≤w∧Q.coeff i∈box k (n-i) (w-4*i) (w-4*i)
def af6(A:m5r):=A.M*178276-(A.depth-1)*46109
end aaa.adI.nFt
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.nFt
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => ahI k
local notation "T" => Polynomial (ahI k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
open Raw Mix
theorem bundled(A:m5r)(V:Fin (A.N+1)→ahI k)
  (hV:∀i,V i∈m5r.d3f k A i.val):
  rNW (aLv V) A.D A.W∧Below 132167 (af6 A) 0 (aLv V):=by
 have he (i:ℕ) (hi:(aLv V).coeff i≠0):
   i≤A.D∧4*i≤A.W∧(aLv V).coeff i∈box k (A.D-i) (A.W-4*i) (A.W-4*i) ∧
   altitude 132167 ((aLv V).coeff i)<af6 A-i*132167:=by
  have hil:i<A.N+1:=by
   by_contra! hh
   exact hi (uKH V hh)
  rw[uKE V hil] at hi ⊢
  have h₁:=left_ne_zero_of_mul hi
  have h₂:=right_ne_zero_of_mul hi
  obtain⟨x,hx⟩:=MvPolynomial.support_nonempty.mpr h₁
  have hv:V ⟨i,hil⟩∈m5r.d3f k A i:=hV ⟨i,hil⟩
  have hh:=aG7.mp hv x hx
  have ht:=m5r.afH.mp hh.1
  have hm:0<A.af6 i:=by have:=hh.2;omega
  have hx':=(aGA hm).mp (m5r.bfH hv)
  rw[aFy h₁ h₂,uKK,add_zero]
  refine⟨?_,?_,?_,hx'.2⟩
  · unfold m5r.Ok at ht;omega
  · unfold m5r.Ok at ht;omega
  have hq:V ⟨i,hil⟩∈box k (A.D-i) (A.W-4*i) (A.W-4*i):=by
   apply mem_box.mpr
   intro x hx
   obtain⟨ha,hb,_⟩:=entry.mp (mem_box.mp hx'.1 x hx)
   exact entry.mpr ⟨ha,hb,by rw[ad8] at hb;omega⟩
  rw[mul_comm (V ⟨i,hil⟩) _,uKJ,←map_pow (cc)]
  exact aFG (C ((-24:k)⁻¹)^i) hq
 refine⟨fun i hi=>⟨(he i hi).1,(he i hi).2.1,(he i hi).2.2.1⟩,?_⟩
 intro i hi
 have:=(he i hi).2.2.2
 omega
variable[CharP k 2130706433]
theorem unit_mul:uKJ k*(-24)=(1:Form₄):=by
 have hn:(-24:k)≠0:=neg_ne_zero.mpr (by
  simpa only[Nat.cast_ofNat] using (CharP.cast_eq_zero_iff k 2130706433 24).not.mpr (by decide))
 let φ:k →+* ahI k:=(cc).comp C
 have he:φ ((-24:k)⁻¹)*φ (-24)=1:=by rw[←map_mul,inv_mul_cancel₀ hn,map_one]
 rw[map_neg,map_ofNat] at he
 exact he
theorem uKF{N:ℕ}{V:Fin N→ahI k}(h:∃i,V i≠0):aLv V≠0:=by
 obtain⟨i,hi⟩:=h
 have hu:uKJ k≠0:=left_ne_zero_of_mul (show uKJ k*(-24)≠0 by rw[unit_mul];exact one_ne_zero)
 intro he
 have hx:=uKE V i.isLt
 rw[he,coeff_zero] at hx
 exact(mul_ne_zero hi (pow_ne_zero i.val hu)) hx.symm
theorem uKI(α β:k):
  mWl α β (C (uKJ k))*mWl α β Polynomial.X=top α:=by
 rw[uKy,uKx,uKJ,aHo,←mul_assoc]
 have he:=congrArg C (unit_mul (k:=k))
 rw[map_mul,map_neg,map_ofNat,map_one] at he
 rw[uKJ] at he
 rw[he,one_mul]
theorem uKG{N:ℕ}(V:Fin N→ahI k)(y:ahI k):
  eval y (mWl α β (aLv V)) =
   ∑i:Fin N,(xx 3+aGg α*y)^i.val*aHn α β (V i):=by
 rw[aLv,ofFn_eq_sum_monomial,map_sum,eval_finsetSum]
 apply sum_congr rfl
 intro i _
 rw[←C_mul_X_pow_eq_monomial,map_mul C,map_pow C,map_mul,map_mul,map_pow,map_pow,
  mul_assoc,←mul_pow,uKI,uKx,eval_mul,eval_C,eval_pow,top,eval_add,eval_C,
  eval_mul,eval_C,eval_X,mul_comm]
end aaa.adI.nFt
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.nFt
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => ahI k
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
open Mix ProximityPrize.Benchmark abk.Protocol abk.Geometry abk.agR abk.asb
variable[CharP k 2130706433][Infinite k]
structure nLi(ρ:K →+* k) (fam:Family) (n w r H:ℕ)
  (Q:Polynomial (ahI k)):Prop where
 akE:Q≠0
 fit:rNW Q n w
 level:Below 132167 H 0 Q
 akt:∀u:List (Fin 5),u.length<r→ ∀z∈fam.aaR,
  uK2 ((fam.g z).map ρ) (mixed u Q)=0
theorem acquire(ρ:K →+* k)(fam:Family)(fit:ajh fam 132167)
  (A:m5r)(hm:A.depth≤A.M)
  (hs:262144*(∑i∈range (A.N+1),A.aav i) < ∑i∈range (A.N+1),A.size i):
  ∃Q,nLi ρ fam A.D A.W A.depth (af6 A) Q:=by
 obtain⟨V,hV,hne,hc⟩:=m5r.interpolate (T:=A) (aSW ρ) (word ρ fam)
  IRSProfile.card_index hs
 obtain⟨hq,hh⟩:=bundled A V hV
 have ht (i):Flat (aSW ρ i) (word ρ fam i) A.M (aLv V):=by
  refine flat_iff.mpr (fun y=> ?_)
  rw[uKG]
  exact hc i y
 have hb:af6 A+(A.depth-1)*46109≤A.M*178276:=by unfold af6;omega
 refine⟨aLv V,uKF hne,hq,hh,?_⟩
 intro u hu z hz
 exact uK0 ρ fam fit ht hh hm hb u hu hz
/-- The new agreement and degree give a smaller vertical bound.  Keep the
    previous height in the downstream interface by monotonicity. -/
theorem uKT(ρ:K →+* k)(fam:Family)(fit:ajh fam 132167)
  (A:m5r)(H:ℕ)(hH:af6 A≤H)(hm:A.depth≤A.M)
  (hs:262144*(∑i∈range (A.N+1),A.aav i) < ∑i∈range (A.N+1),A.size i):
  ∃Q,nLi ρ fam A.D A.W A.depth H Q:=by
 obtain⟨Q,hQ⟩:=acquire ρ fam fit A hm hs
 exact⟨Q,hQ.akE,hQ.fit,fun i hi=>lt_of_lt_of_le (hQ.level i hi) hH,hQ.akt⟩
end aaa.adI.nFt
end
end
section
namespace aaa.adI.Mix.m5r
theorem m5N:Fast.run m5G 202 273=26612083007007101328878:=by decide+kernel
end aaa.adI.Mix.m5r
end
section
open Finset
noncomputable section
namespace aaa.adI.Mix.m5r
open Raw aae
theorem m54:
  262144*(∑i∈range (m5G.N+1),m5G.aav i) < ∑i∈range (m5G.N+1),m5G.size i:=by
 have h0:loop (Fast.entry m5G) 0=0:=rfl
 have h1:=Fast.next h0 m5J
 have h2:=Fast.next h1 m5K
 have h3:=Fast.next h2 m5L
 have h4:=Fast.next h3 m5M
 have h5:=Fast.next h4 m5N
 have hT:Fast.Regular m5G:=by constructor<;>decide
 apply Fast.win m5G hT 55166590154732 210400273 _ (by decide) (by decide)
 exact(Fast.g6D m5G (m5G.N+1)).symm.trans h5
end aaa.adI.Mix.m5r
end
end
section
open Finset
noncomputable section
namespace aaa.adI.Mix.m5r
open Raw aae
theorem m53:
  262144*(∑i∈range (m5F.N+1),m5F.aav i) < ∑i∈range (m5F.N+1),m5F.size i:=by
 have h0:loop (Fast.entry m5F) 0=0:=rfl
 have h1:=Fast.next h0 m5I
 have hT:Fast.Regular m5F:=by constructor<;>decide
 apply Fast.win m5F hT 6206024786010 23673542 _ (by decide) (by decide)
 exact(Fast.g6D m5F (m5F.N+1)).symm.trans h1
end aaa.adI.Mix.m5r
end
end
section

end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.nFt
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => ahI k
local notation "T" => Polynomial (ahI k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
open Mix mZK
namespace dRW
def uKU:m5r:=⟨703,368,102,175,889,204,92,525,15⟩
def H:ℕ:=525*178276-14*46109
variable{b c g l:ℕ}
def gaW:Prop:=
 ∀i d c b:ℕ,i+d≤102→i+d+c≤175→2*(i+d)+c≤204 →
  4*i+3*d+2*c+b≤368 →
  20*(aQ9 (368-4*i) (102-i) (175-i) (204-2*i) b c d).sum 525
   (889-2*(i+d+c+b)) (min (703-(i+d+c+b)) (889-2*(i+d+c+b))+1) i
   + mZK.minus i d c b≤plus i d c b
def uK8:Prop:= ∀i d c:ℕ,i+d≤102→i+d+c≤175→2*(i+d)+c≤204 →
  4*i+3*d+2*c≤368→mZK.upper i d c=mZQ i d c
theorem uK9(f:ℕ→ℕ)(n:ℕ):mZK.loop f n= ∑i∈range n,f i:=by
 induction n with
 | zero=>simp[mZK.loop]
 | succ n ih=>rw[mZK.loop,ih,sum_range_succ]
theorem capacity(g l:ℕ):
  20*H*l≤20*aOe (H-g*132167) 132167 l+132167*10*(l*l+2*g*l-l):=by
 have he:l*l+2*g*l-l= ∑a∈range l,((a+g)*2):=by
  rw[←sum_mul,sum_add_distrib,sum_const,card_range,smul_eq_mul,add_mul,
   sum_range_id_mul_two]
  cases l with
  | zero=>simp
  | succ l=>
   rw[show(l+1)*(l+1)+2*g*(l+1)=(l+1)*l+(l+1)*g*2+(l+1) by ring]
   rw[Nat.add_sub_cancel,Nat.add_sub_cancel]
 rw[he,aQb (by decide),mul_sum,mul_sum,←sum_add_distrib]
 have hu:(20*H*l)= ∑_a∈range l,20*H:=by
  rw[sum_const,card_range,smul_eq_mul,mul_comm]
 rw[hu]
 apply sum_le_sum
 intro a _
 omega
theorem fits(hw:4*i+3*d+2*c+b≤368)(hd:i+d≤102)(hp:i+d+c≤175)
  (hr:2*(i+d)+c≤204):
  uKU.Ok i 0 b c d∧uKU.pick i b c d=(175,204):=by
 have hc:uKU.bhC i c d=[(175,204)]:=by
  change [(175,204)].filter
   (fun z:m5r.m2l=>decide (i+c+d≤z.1∧2*i+c+2*d≤z.2))=_
  simp[show i+c+d≤175 by omega,show 2*i+c+2*d≤204 by omega]
 refine⟨?_,?_⟩
 · unfold m5r.Ok
   rw[hc]
   refine⟨?_,?_,?_,?_,?_,?_,?_,by simp⟩<;>simp only[uKU]<;>omega
 · rw[m5r.pick,hc]
   exact if_pos (Or.inl rfl)
theorem count_eq(hw:4*i+3*d+2*c+b≤368):
  uKU.count i b c d=mZK.length i d c b:=by
 simp only[m5r.count,uKU,mZK.length]
 omega
theorem input(hw:4*i+3*d+2*c+b≤368):
  20*H*mZK.length i d c b ≤
   20*uKU.area i b c d+132167*10*idx i d c b:=by
 rw[m5r.area,count_eq hw]
 have hc:uKU.af6 i-(b+c+d)*132167=H-(i+d+c+b)*132167:=by
  change H-i*132167-(b+c+d)*132167=_
  omega
 rw[hc]
 exact capacity _ _
theorem output(pay:gaW)(hw:4*i+3*d+2*c+b≤368)
  (hd:i+d≤102)(hp:i+d+c≤175)(hr:2*(i+d)+c≤204):
  20*uKU.cost i b c d+mZK.minus i d c b≤plus i d c b:=by
 rw[m5r.cost,m5r.m2w,(fits hw hd hp hr).2,count_eq hw]
 have he:uKU.K-2*i-2*(b+c+d)=889-2*(i+d+c+b):=by simp only[uKU];omega
 rw[he]
 exact pay i d c b hd hp hr hw
end dRW
end aaa.adI.nFt
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.nFt
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => ahI k
local notation "T" => Polynomial (ahI k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
open Mix mZK
namespace dRW
variable{b c g l:ℕ}
theorem uLe(i:ℕ):mZP i=min (102-i) ((368-4*i)/3):=rfl
theorem uLd(i d:ℕ):mZO i d=min (175-i-d) (min (204-2*i-2*d) ((368-4*i-3*d)/2)):=rfl
def slice(i d c:ℕ)(F:ℕ→ℕ→ℕ→ℕ):= ∑b∈range (len i d c),F b c d
def column(i:ℕ)(F:ℕ→ℕ→ℕ→ℕ):=
 ∑d∈range (mZP i+1), ∑c∈range (mZO i d+1),slice i d c F
theorem mrX(i:ℕ)(hi:i≤92)(F:ℕ→ℕ→ℕ→ℕ):
  rows (uKU.W-4*i) (uKU.H-i) (uKU.clipped i F)=column i F:=by
 simp only[rows,adI.loop_eq,uKU,column,slice]
 refine(sum_subset (s₁:=range (mZP i+1)) (range_mono (by rw[uLe];omega)) ?_).symm.trans ?_
 · intro d hd hn
   simp only[mem_range,uLe] at hd hn
   rw[if_neg (by omega)]
 apply sum_congr rfl
 intro d hd
 simp only[mem_range,uLe] at hd
 rw[if_pos (by omega)]
 refine(sum_subset (s₁:=range (mZO i d+1)) (range_mono (by rw[uLd];omega)) ?_).symm.trans ?_
 · intro c hc hn
   simp only[mem_range,uLd] at hc hn
   apply sum_eq_zero
   intro b _
   have nh:¬uKU.Ok i 0 b c d:=by
    intro h
    simp only[m5r.Ok,uKU] at h
    omega
   exact if_neg nh
 apply sum_congr rfl
 intro c hc
 simp only[mem_range,uLd] at hc
 apply sum_congr rfl
 intro b hb
 simp only[mem_range] at hb
 exact if_pos (fits (i:=i) (d:=d) (c:=c) (b:=b) (by omega) (by omega)
  (by omega) (by omega)).1
theorem uLb(pay:gaW)(aAS:uK8)
  (hd:i+d≤102)(hp:i+d+c≤175)(hr:2*(i+d)+c≤204)
  (hw:4*i+3*d+2*c≤368):
  20*H*704*len i d c+20*262144*slice i d c (uKU.cost i) ≤
   20*slice i d c (uKU.area i)+mZK.upper i d c:=by
 have hx (b:ℕ) (hb:b∈range (len i d c)):4*i+3*d+2*c+b≤368:=by
  simp only[mem_range,len] at hb
  omega
 have hh:=sum_le_sum (s:=range (len i d c)) fun b hb=>input (hx b hb)
 have hu:=sum_le_sum (s:=range (len i d c)) fun b hb=>output pay (hx b hb) hd hp hr
 simp only[sum_add_distrib,←mul_sum] at hh hu
 rw[aAS i d c hd hp hr hw]
 simp only[mZQ,slice,H] at hh hu ⊢
 omega
theorem uLc(pay:gaW)(aAS:uK8)(i:ℕ)(hi:i≤92):
  20*H*704*(mZK.loop (fun d=>mZK.loop (len i d) (mZO i d+1))
    (mZP i+1))+20*262144*uKU.aav i≤20*uKU.size i+page i:=by
 have step (d:ℕ) (hd:d∈range (mZP i+1)) (c:ℕ) (hc:c∈range (mZO i d+1)):
   20*H*704*len i d c+20*262144*slice i d c (uKU.cost i) ≤
    20*slice i d c (uKU.area i)+mZK.upper i d c:=by
  simp only[mem_range,uLd,uLe] at hd hc
  exact uLb pay aAS (by omega) (by omega) (by omega) (by omega)
 have he:=sum_le_sum (s:=range (mZP i+1)) fun d hd=>
  sum_le_sum (s:=range (mZO i d+1)) (step d hd)
 simp only[sum_add_distrib,←mul_sum] at he
 rw[←m5r.a5q,←m5r.blU,mrX _ hi,mrX _ hi]
 simp only[page,mZK.band,uK9,column]
 exact he
end dRW
end aaa.adI.nFt
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.nFt
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => ahI k
local notation "T" => Polynomial (ahI k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
open Mix mZK
namespace dRW
variable{b c g l:ℕ}
theorem bhu(pay:gaW)(aAS:uK8):
  262144*(∑i∈range (uKU.N+1),uKU.aav i) <
   ∑i∈range (uKU.N+1),uKU.size i:=by
 have hp:=sum_le_sum (s:=range 93) fun i hi=>uLc pay aAS i
  (Nat.le_of_lt_succ (mem_range.mp hi))
 simp only[sum_add_distrib,←mul_sum] at hp
 have hs:=mZK.m0e
 have hq:=mZK.ahA
 rw[uK9] at hs hq
 rw[hs,H] at hp
 change 262144*(∑i∈range 93,uKU.aav i) < ∑i∈range 93,uKU.size i
 omega
end dRW
end aaa.adI.nFt
end
end
section
noncomputable section
namespace aaa.adI.nFt.dRW
open Finset
theorem uKV:
  262144*(∑i∈range (uKU.N+1),uKU.aav i) <
   ∑i∈range (uKU.N+1),uKU.size i:=
 bhu mZK.scalar mZK.mZ0
end aaa.adI.nFt.dRW
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.nFt
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => ahI k
local notation "T" => Polynomial (ahI k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
open Mix ProximityPrize.Benchmark abk.Protocol abk.Geometry abk.agR abk.asb
variable[CharP k 2130706433][Infinite k]
theorem uKS(ρ:K →+* k)(fam:Family)(fit:ajh fam 132167):
  ∃Q,nLi ρ fam 703 368 15 (525*178286-14*46108) Q:=by
 exact uKT ρ fam fit dRW.uKU (525*178286-14*46108) (by decide) (by decide) dRW.uKV
end aaa.adI.nFt
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.nFt
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => ahI k
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
open Mix ProximityPrize.Benchmark abk.Protocol abk.Geometry abk.agR abk.asb
variable[CharP k 2130706433][Infinite k]
theorem nLl(ρ:K →+* k)(fam:Family)(fit:ajh fam 132167):
  ∃Q,nLi ρ fam 184 94 3 (137*178286-2*46108) Q:=
 uKT ρ fam fit m5r.m5H (137*178286-2*46108) (by decide) (by decide) m5r.m55
theorem nLk(ρ:K →+* k)(fam:Family)(fit:ajh fam 132167):
  ∃Q,nLi ρ fam 141 74 2 (105*178286-46108) Q:=
 uKT ρ fam fit m5r.m5G (105*178286-46108) (by decide) (by decide) m5r.m54
theorem nLj(ρ:K →+* k)(fam:Family)(fit:ajh fam 132167):
  ∃Q,nLi ρ fam 97 50 1 (72*178286) Q:=
 uKT ρ fam fit m5r.m5F (72*178286) (by decide) (by decide) m5r.m53
open bn8
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {ρ:K →+* k}{fam:Family}{H:ℕ}{Q:Polynomial (ahI k)}
local notation "toE" => MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E)
theorem nLi.origin{D:Derivation ℤ E E}(h:nLi ρ fam n w r H Q)
  (hd:afS k D):
  Origin D fam.aaR (fun z=>point E ((fam.g z).map ρ)) (Q.map toE) n w r:=
 Origin.lift hd _ h.akE h.fit (fun a ha z hz=>h.akt a ha z hz)
theorem nLi.altitude(h:nLi ρ fam n w r H Q)
  (i:ℕ)(hi:Q.coeff i≠0):
  Raw.altitude 0 (Q.coeff i)≤H:=by
 have he:=h.level i hi
 exact(Raw.aFx (Nat.zero_le 132167) _).trans (by omega)
theorem nLi.boxed(h:nLi ρ fam n w r H Q)(i:ℕ):
  ayJ k H ((Q.map toE).coeff i):=by
 rw[Polynomial.coeff_map]
 by_cases hi:Q.coeff i=0
 · rw[hi,map_zero];exact ayJ.zero
 exact aze (Raw.aFw.mp (h.altitude i hi))
end aaa.adI.nFt
end
end
end

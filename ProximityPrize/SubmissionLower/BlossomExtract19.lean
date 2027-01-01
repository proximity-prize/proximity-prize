import ProximityPrize.SubmissionLower.Multiplicity19
import ProximityPrize.SubmissionLower.BevelPoint
import ProximityPrize.SubmissionLower.Arc014
import Mathlib.FieldTheory.Perfect
set_option autoImplicit false
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
section
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Integral19
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
/- Derivatives over any coefficient ring, in the ordering used by the
interpolation polynomial. The fifth variable is the fourth derivative. -/
namespace Fifth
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
theorem low_coeff(i:J)(P:Polynomial (Poly A))(k:ℕ):
  (low i P).coeff k=pderiv i (P.coeff k):=rfl
theorem base_step(i:J)(P:Polynomial (Poly A)):
  diff i.castSucc P=low i P:=by simp[diff]
theorem last_step(P:Polynomial (Poly A)):
  diff 4 P=Polynomial.derivative P:=by
 rw[diff,dif_neg (by decide)]
 rfl
theorem diff_map(f:A →+* R)(i:Fin 5)(P:Polynomial (Poly A)):
  diff i (P.map (MvPolynomial.map f))=(diff i P).map (MvPolynomial.map f):=by
 unfold diff
 split
 · ext k
   rw[low_coeff,Polynomial.coeff_map,Polynomial.coeff_map,low_coeff,pderiv_map]
 exact Polynomial.derivative_map _ _
theorem part_map(f:A →+* R)(u:List (Fin 5))(P:Polynomial (Poly A)):
  part u (P.map (MvPolynomial.map f))=(part u P).map (MvPolynomial.map f):=by
 induction u generalizing P with
 | nil=>rfl
 | cons i u ih=>
  change part u (diff i (P.map _))=(part u (diff i P)).map _
  rw[diff_map,ih]
theorem part_append(u v:List (Fin 5))(P:Polynomial (Poly A)):
  part (u++v) P=part v (part u P):=by simp[part,List.foldl_append]
theorem fourths(u:List (Fin 5))(P:Polynomial (Poly A))(i:ℕ):
  part (u ++ List.replicate i 4) P=Polynomial.derivative^[i] (part u P):=by
 rw[part_append]
 generalize part u P=Q
 induction i generalizing Q with
 | zero=>rfl
 | succ i ih=>
  rw[List.replicate_succ,Function.iterate_succ_apply]
  change part _ (diff 4 Q)=_
  rw[last_step,ih]
theorem diff_degree(i:Fin 5)(P:Polynomial (Poly A)):
  (diff i P).natDegree≤P.natDegree:=by
 unfold diff
 split
 · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
   intro n hn
   rw[low_coeff,Polynomial.coeff_eq_zero_of_natDegree_lt hn,map_zero]
 exact(Polynomial.natDegree_derivative_le P).trans (Nat.sub_le ..)
theorem part_degree(u:List (Fin 5))(P:Polynomial (Poly A)):
  (part u P).natDegree≤P.natDegree:=by
 induction u generalizing P with
 | nil=>exact le_rfl
 | cons i u ih=>exact(ih (diff i P)).trans (diff_degree i P)
theorem floor_weight{w:J→ℕ}{n:ℕ}{P:Poly E}{i:J}
  (h:WeightCap w n P)(hne:pderiv i P≠0):w i≤n:=by
 obtain⟨a,ha⟩:=support_nonempty.mpr hne
 have hx:a+Finsupp.single i 1∈P.support:=by
  rw[mem_support_iff]
  exact left_ne_zero_of_mul (by rw[←coeff_pderiv];exact mem_support_iff.mp ha)
 have hu:=h _ hx
 rw[map_add,Finsupp.weight_single,one_smul] at hu
 omega
end Fifth
variable{R:Polynomial (Poly E)}{n w:ℕ}
theorem Bidegree.base_partial(h:Bidegree R n w)(i:J):
  Bidegree (Fifth.low i R) (n-1) (w-i.val):=by
 intro k hk
 rw[Fifth.low_coeff] at hk ⊢
 have hc:R.coeff k≠0:=fun he=>hk (by rw[he,map_zero])
 obtain⟨ha,hb,hd,hw⟩:=h k hc
 have h₁:1≤n-k:=Fifth.floor_weight hd hk
 have h₂:i.val≤w-4*k:=Fifth.floor_weight hw hk
 refine⟨by omega,by omega,?_,?_⟩
 · exact(hd.pd i).mono (by show n-k-1≤n-1-k;omega)
 exact(hw.pd i).mono (by omega)
theorem Bidegree.step(h:Bidegree R n w)(i:Fin 5):
  Bidegree (Fifth.diff i R) (n-1) (w-i.val):=by
 by_cases hi:i.val<4
 · rw[Fifth.diff,dif_pos hi]
   exact h.base_partial ⟨i.val,hi⟩
 have hi':i=4:=by apply Fin.ext;change i.val=4;omega
 subst i
 rw[Fifth.last_step]
 exact h.partial_cost 1
theorem Bidegree.mixed(h:Bidegree R n w)(u:List (Fin 5)):
  Bidegree (Fifth.part u R) (n-u.length) (w-Fifth.mass u):=by
 induction u generalizing R n w with
 | nil=>simpa[Fifth.mass,Fifth.part] using h
 | cons i u ih=>
  have hh:=ih (h.step i)
  rw[List.length_cons,Fifth.mass,show n-(u.length+1)=n-1-u.length by omega,
    show w-(i.val+Fifth.mass u)=w-i.val-Fifth.mass u by omega]
  exact hh
end Aster71.Integral19
end
end
section
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Integral19
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{I:Ideal (Poly E)}{ι:Type}{T T₀:Finset ι}{j:ι→J→E}
  {M:Motion E J}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}{u:ℚ}
  {l s v S V n m w r p:ℕ}{R:Polynomial (Poly E)}
/-- Nonzero polynomial of bounded bidegree whose mixed partials below
order r vanish at the designated samples in the coefficient field. -/
structure Origin(d:Derivation ℤ E E) (T:Finset ι) (j:ι→J→E)
  (R:Polynomial (Poly E))(n w r:ℕ):Prop where
 live:R≠0
 degree:Bidegree R n w
 hits:∀a:List (Fin 5),a.length<r→ ∀z∈T,
  (Fifth.part a R).eval₂ (eval (j z)) (d (j z 3))=0
namespace Origin
open Aster71.Contact
section Lift
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
theorem read(hd:NaturalDeriv k d)(P:Polynomial k)(Q:Polynomial (Form k)):
  (Q.map toE).eval₂ (eval (point E P)) (d (point E P 3)) =
   ν (Q.eval₂ (eval (state P)) (Polynomial.derivative (state P 3))):=by
 change (Q.map toE).eval₂ (eval (point E P)) (d (ν (state P 3)))=_
 rw[hd]
 induction Q using Polynomial.induction_on' with
 | add Q R hQ hR=>
  rw[Polynomial.map_add,Polynomial.eval₂_add,hQ,hR,Polynomial.eval₂_add,map_add]
 | monomial i F=>
  rw[Polynomial.map_monomial,Polynomial.eval₂_monomial,Polynomial.eval₂_monomial,
   read_field,map_mul,map_pow]
/-- The support condition is definitionally Spring.Qualified.  The input
evaluation uses the original polynomial coefficients and ordinary derivatives. -/
theorem lift{Q:Polynomial (Form k)}(hd:NaturalDeriv k d)
  (P:ι→ Polynomial k)(hne:Q≠0)
  (hq:∀i,Q.coeff i≠0→i≤n∧4*i≤w ∧
   Q.coeff i∈box k (n-i) (w-4*i) (w-4*i))
  (hit:∀a:List (Fin 5),a.length<r→ ∀z∈T,
   (Fifth.part a Q).eval₂ (eval (state (P z))) (Polynomial.derivative (state (P z) 3))=0):
  Origin d T (fun z=>point E (P z)) (Q.map toE) n w r:=by
 have hinj:Function.Injective toE:=MvPolynomial.map_injective _ (IsFractionRing.injective ..)
 refine⟨?_,?_,?_⟩
 · intro he
   apply hne
   exact Polynomial.map_injective toE hinj (by rw[he,Polynomial.map_zero])
 · intro i hi
   rw[Polynomial.coeff_map] at hi ⊢
   obtain⟨ha,hb,hc⟩:=hq i ((map_ne_zero_iff _ hinj).mp hi)
   obtain⟨hf,hg⟩:=full_box.mp hc
   refine⟨ha,hb,Costs.of_total ?_ ?_⟩
   · rw[Raw.base_degree];exact hf
   rw[←Raw.base_index (E:=E)] at hg
   exact fun a ha=>(Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hg
 intro a ha z hz
 rw[Fifth.part_map,read hd,hit a ha z hz,map_zero]
end Lift
theorem restrict(o:Origin d T₀ j R n w r)(ht:T⊆T₀):
  Origin d T j R n w r:=
 ⟨o.live,o.degree,fun a ha z hz=>o.hits a ha z (ht hz)⟩
theorem transfer(o:Origin d T j R n w r)
  (heavy:Heavy B I T j s v l u m)(hs:Speeds B l s v)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)
  (ha:n+R.natDegree*S≤ m*s)(hb:w+R.natDegree*V≤ m*v)
  (hreg:∀z∈T,M.Regular d (j z))
  (path:Journey φ d δ M)(hy:Coordinates φ δ)(hk:RingHom.ker φ=I)
  (a:List (Fin 5))(hl:a.length<r):
  ((Fifth.part a R).map φ).eval (trajectory φ δ 4)=0:=by
 have hn:=Fifth.part_degree a R
 exact(o.degree.mixed a).fourth heavy hs h₁ h₂
  ((Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_right S hn)).trans ha)
  ((Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_right V hn)).trans hb)
  hreg path hy hk (o.hits a hl)
/-- After an arbitrary word of ordinary partials, all remaining W derivatives
vanish through the indicated order. The statement includes the zero polynomial. -/
theorem roots[CharP E p](o:Origin d T j R n w r)
  (heavy:Heavy B I T j s v l u m)(hs:Speeds B l s v)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)
  (ha:n+R.natDegree*S≤ m*s)(hb:w+R.natDegree*V≤ m*v)
  (hreg:∀z∈T,M.Regular d (j z))
  (path:Journey φ d δ M)(hy:Coordinates φ δ)(hk:RingHom.ker φ=I)
  (hp:p≠0)(hr:r≤p)(a:List (Fin 5)):
  (Polynomial.X-Polynomial.C (trajectory φ δ 4))^(r-a.length) ∣
   (Fifth.part a R).map φ:=by
 letI:CharP F p:=field_char hp φ
 apply root_power (by omega:r-a.length≤p)
 intro i hi
 have hx:=o.transfer heavy hs h₁ h₂ ha hb hreg path hy hk (a++List.replicate i 4)
  (by rw[List.length_append,List.length_replicate];omega)
 rwa[Polynomial.iterate_derivative_map,←Fifth.fourths]
end Origin
end Aster71.Integral19
end
end
section
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Integral19
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable {E F : Type} [Field E] [Field F] {B : Box J} {φ : Poly E →+* F}

variable {R Q : Polynomial (Poly E)} {n w r i k j t q : ℕ} {W : F} {P : Poly E}

def Normal (a : List J) : Prop := ∀ i ∈ a, 2 ≤ i.val

def normalPart (a : List J) (P : Poly E) :=
  a.foldl (fun f i => pderiv i f) P

/-- Normal order at the generic point, using only the last two coordinates. -/
def NormalAt (φ : Poly E →+* F) (P : Poly E) (k : ℕ) : Prop :=
  ∀ a : List J, Normal a → a.length < k → φ (normalPart a P) = 0

theorem NormalAt.mono (h : NormalAt φ P k) (ht : t ≤ k) : NormalAt φ P t :=
  fun a ha hl => h a ha (hl.trans_le ht)

theorem NormalAt.zero (h : NormalAt φ P k) (hk : 0 < k) : φ P = 0 :=
  h [] (by simp [Normal]) hk

theorem Normal.tail {a : List J} {j : J} (h : Normal (j::a)) : Normal a :=
  fun i hi => h i (List.mem_cons_of_mem _ hi)

theorem Normal.mass {a : List J} (h : Normal a) :
    2*a.length ≤ Fifth.mass (a.map Fin.castSucc) := by
  induction a with
  | nil => exact le_rfl
  | cons i a ih =>
    rw [List.length_cons,List.map_cons,Fifth.mass,Fin.val_castSucc]
    have hi := h i (List.mem_cons_self ..)
    have hh := ih h.tail
    omega

theorem normal_coeff (a : List J) (R : Polynomial (Poly E)) (i : ℕ) :
    (Fifth.part (a.map Fin.castSucc) R).coeff i = normalPart a (R.coeff i) := by
  induction a generalizing R with
  | nil => rfl
  | cons j a ih =>
    change (Fifth.part (a.map Fin.castSucc) (Fifth.diff j.castSucc R)).coeff i =
      normalPart a (pderiv j (R.coeff i))
    rw [Fifth.base_step,ih,Fifth.low_coeff]

theorem Bidegree.loosen (h : Bidegree R n w) (hn : n ≤ i) (hw : w ≤ j) : Bidegree R i j := by
  intro k hk
  obtain ⟨ha,hb,hc⟩ := h k hk
  exact ⟨ha.trans hn,hb.trans hw,hc.mono (by omega) (by omega)⟩

/-- All mixed jets vanish. This is obtained directly by Origin.roots. -/
def ExtendedRoots (φ : Poly E →+* F) (W : F) (R : Polynomial (Poly E)) (r : ℕ) : Prop :=
  ∀ a : List (Fin 5), (Polynomial.X-Polynomial.C W)^(r-a.length) ∣ (Fifth.part a R).map φ

/-- A nonvanishing auxiliary equation recovered at normal order t.
Its effective W-degree q may exceed the monitored coefficient index i. -/
structure Slice (φ : Poly E →+* F) (W : F) (Q : Polynomial (Poly E))
    (n w r i t q : ℕ) : Prop where
  degree : Bidegree Q (n-t) (w-2*t)
  live : Q.map φ ≠ 0
  root : (Polynomial.X-Polynomial.C W)^(r-t) ∣ Q.map φ
  actual : (Q.map φ).natDegree = q
  index : i ≤ q
  mult : r-t ≤ q

theorem Slice.cost (h : Slice φ W Q n w r i t q) :
    φ (Q.coeff q) ≠ 0 ∧ q ≤ n-t ∧ 4*q ≤ w-2*t ∧
      Costs (Q.coeff q) (n-t-q) (w-2*t-4*q) := by
  have ha := actual_lead h.live
  rw [h.actual] at ha
  exact ⟨ha,h.degree.at_top ha⟩

theorem ExtendedRoots.choose (h : ExtendedRoots φ W R r) (hd : Bidegree R n w)
    (i k : ℕ) (hk : k ≤ r) :
    NormalAt φ (R.coeff i) k ∨ ∃ t < k, ∃ Q q, q ≤ R.natDegree ∧ Slice φ W Q n w r i t q := by
  by_cases hf : NormalAt φ (R.coeff i) k
  · exact Or.inl hf
  right
  unfold NormalAt at hf
  push Not at hf
  obtain ⟨a,ha,hl,he⟩ := hf
  let Q := Fifth.part (a.map Fin.castSucc) R
  have hq : (Q.map φ).coeff i ≠ 0 := by
    rw [Polynomial.coeff_map,show Q.coeff i = _ from normal_coeff a R i]
    exact he
  have hn : Q.map φ ≠ 0 := fun hz => hq (by rw [hz,Polynomial.coeff_zero])
  have hd' : Bidegree Q (n-a.length) (w-2*a.length) := by
    have hg := hd.mixed (a.map Fin.castSucc)
    rw [List.length_map] at hg
    exact hg.loosen le_rfl (Nat.sub_le_sub_left ha.mass _)
  have hr : (Polynomial.X-Polynomial.C W)^(r-a.length) ∣ Q.map φ := by
    simpa only [List.length_map] using h (a.map Fin.castSucc)
  have hu := Polynomial.natDegree_le_of_dvd hr hn
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] at hu
  exact ⟨a.length,hl,Q,(Q.map φ).natDegree,
    (Polynomial.natDegree_map_le ..).trans (Fifth.part_degree _ R),
    hd',hn,hr,rfl,Polynomial.le_natDegree_of_ne_zero hq,hu⟩

theorem ExtendedRoots.forced (h : ExtendedRoots φ W R r) (hd : Bidegree R n w) (i : ℕ) :
    NormalAt φ (R.coeff i) (r-R.natDegree) := by
  refine (h.choose hd i _ (Nat.sub_le r R.natDegree)).resolve_right ?_
  rintro ⟨t,ht,Q,q,hq,he⟩
  have := he.mult
  omega

theorem ExtendedRoots.leading (h : ExtendedRoots φ W R r) (hd : Bidegree R n w)
    (hlive : R ≠ 0) (hk : k ≤ r) :
    (∃ P : Poly E, P ≠ 0 ∧ Costs P (n-R.natDegree) (w-4*R.natDegree) ∧ NormalAt φ P k) ∨
      (∃ t < k, ∃ Q, Slice φ W Q n w r R.natDegree t R.natDegree) := by
  rcases h.choose hd R.natDegree k hk with htop|⟨t,ht,Q,q,hq,he⟩
  · left
    have hn : R.coeff R.natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree,Polynomial.leadingCoeff_ne_zero];exact hlive
    exact ⟨_,hn,(hd _ hn).2.2,htop⟩
  have := le_antisymm hq he.index
  subst q
  exact Or.inr ⟨t,ht,Q,he⟩

end Aster71.Integral19
end
end
section
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Blossom
open MvPolynomial Finset Koala73.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {H P G Q:Poly E}{q:Base E}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {M:Motion E J}{m n p w:ℕ}
def atBase(φ:Poly E →+* F):=φ.comp (lower E).toRingHom
theorem liftBase(φ:Poly E →+* F)(a:Base E):
  vary φ (lower E a)=Polynomial.C (atBase φ a):=by
 induction a using MvPolynomial.induction_on with
 | C r=>simp[atBase,lower,vary_C]
 | add a b ha hb=>rw[map_add,map_add,ha,hb,map_add,map_add]
 | mul_X a i ha=>
  rw[map_mul,map_mul,ha,map_mul,map_mul]
  congr 1
  fin_cases i<;>simp[atBase,lower,vary_X,line,Fin.castSucc]
theorem plane(φ:Poly E →+* F)(P:Poly E):
  ∃f:Polynomial (Base E),
   f.eval₂ (lower E).toRingHom (MvPolynomial.X 3)=P∧f.map (atBase φ)=vary φ P:=by
 induction P using MvPolynomial.induction_on with
 | C r=>
  refine⟨Polynomial.C (C r),?_,?_⟩
  · simp[lower]
  simp[atBase,lower,vary_C]
 | add a b ha hb=>
  obtain⟨f,hf,hf'⟩:=ha
  obtain⟨g,hg,hg'⟩:=hb
  exact⟨f+g,by rw[Polynomial.eval₂_add,hf,hg],
   by rw[Polynomial.map_add,hf',hg',map_add]⟩
 | mul_X a i ha=>
  obtain⟨f,hf,hf'⟩:=ha
  have ht:∃z:Polynomial (Base E),
    z.eval₂ (lower E).toRingHom (MvPolynomial.X 3)=MvPolynomial.X i ∧
    z.map (atBase φ)=vary φ (MvPolynomial.X i):=by
   fin_cases i
   · exact⟨Polynomial.C (MvPolynomial.X 0),by simp[lower,Fin.castSucc],
      by simp[vary_X,line,atBase,lower,Fin.castSucc]⟩
   · exact⟨Polynomial.C (MvPolynomial.X 1),by simp[lower,Fin.castSucc],
      by simp[vary_X,line,atBase,lower,Fin.castSucc]⟩
   · exact⟨Polynomial.C (MvPolynomial.X 2),by simp[lower,Fin.castSucc],
      by simp[vary_X,line,atBase,lower,Fin.castSucc]⟩
   · exact⟨Polynomial.X,by simp,by simp[vary_X,line]⟩
  obtain⟨g,hg,hg'⟩:=ht
  exact⟨f*g,by rw[Polynomial.eval₂_mul,hf,hg],
   by rw[Polynomial.map_mul,hf',hg',map_mul]⟩
theorem lead(φ:Poly E →+* F)(P:Poly E):
  ∃a,vary φ a=Polynomial.C (vary φ P).leadingCoeff∧φ a=(vary φ P).leadingCoeff:=by
 obtain⟨f,_,h⟩:=plane φ P
 let a:=f.coeff (vary φ P).natDegree
 have he:atBase φ a=(vary φ P).leadingCoeff:=by
  unfold a
  rw[←Polynomial.coeff_map,h,Polynomial.leadingCoeff]
 exact⟨lower E a,by rw[liftBase,he],he⟩
theorem cylinder(hg:base (RingHom.ker φ)=Ideal.span {q})(hp:vary φ P=0):
  lower E q∣P:=by
 obtain⟨f,hf,hm⟩:=plane φ P
 have hc (i:ℕ):f.coeff i∈base (RingHom.ker φ):=by
  change atBase φ (f.coeff i)=0
  rw[←Polynomial.coeff_map,hm,hp,Polynomial.coeff_zero]
 rw[←hf,Polynomial.eval₂_eq_sum_range]
 apply Finset.dvd_sum
 intro i _
 have hi:=hc i
 rw[hg,Ideal.mem_span_singleton] at hi
 exact dvd_mul_of_dvd_left (map_dvd (lower E) hi) _
theorem erase(hp:vary φ P≠0)(hh:vary φ H≠0)
  (hl:(vary φ H).natDegree≤(vary φ P).natDegree):
  ∃a b,φ a≠0∧((vary φ (a*P-b*H))=0 ∨
    (vary φ (a*P-b*H)).natDegree<(vary φ P).natDegree):=by
 obtain⟨a,ha,ha'⟩:=lead φ H
 obtain⟨b,hb,_⟩:=lead φ P
 let t:=(vary φ P).natDegree-(vary φ H).natDegree
 have ha₀:=Polynomial.leadingCoeff_ne_zero.mpr hh
 have hb₀:=Polynomial.leadingCoeff_ne_zero.mpr hp
 refine⟨a,b*MvPolynomial.X 3^t,ha' ▸ ?_,?_⟩
 · exact ha₀
 let u:=Polynomial.C (vary φ H).leadingCoeff*vary φ P
 let v:=Polynomial.C (vary φ P).leadingCoeff*vary φ H*Polynomial.X^t
 have hu:u≠0:=mul_ne_zero (Polynomial.C_ne_zero.mpr ha₀) hp
 have h₀:=mul_ne_zero (Polynomial.C_ne_zero.mpr hb₀) hh
 have hv:v≠0:=mul_ne_zero h₀ (pow_ne_zero _ Polynomial.X_ne_zero)
 have he:vary φ (a*P-b*MvPolynomial.X 3^t*H)=u-v:=by
  rw[map_sub,map_mul,map_mul,map_mul,map_pow,ha,hb,vary_X,line,if_pos rfl]
  unfold u v
  ring
 have hd:u.natDegree=(vary φ P).natDegree:=
  Polynomial.natDegree_C_mul ha₀
 have hd':u.degree=v.degree:=by
  rw[Polynomial.degree_eq_natDegree hu,Polynomial.degree_eq_natDegree hv,hd]
  unfold v
  rw[Polynomial.natDegree_mul_X_pow _ h₀,Polynomial.natDegree_C_mul hb₀,
   Nat.add_sub_of_le hl]
 have hlt:=Polynomial.degree_sub_lt hd' hu (by
  unfold u v
  rw[Polynomial.leadingCoeff_mul_X_pow,Polynomial.leadingCoeff_mul,
   Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C,Polynomial.leadingCoeff_C,mul_comm])
 rw[he]
 by_cases hz:u-v=0
 · exact Or.inl hz
 rw[Polynomial.degree_eq_natDegree hz,Polynomial.degree_eq_natDegree hu,hd] at hlt
 exact Or.inr (by exact_mod_cast hlt)
end Aster71.Blossom
end
end
section
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Blossom
open MvPolynomial Finset Koala73.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {H P G Q:Poly E}{q:Base E}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {M:Motion E J}{m n p w:ℕ}
def Frame(φ:Poly E →+* F)(Q H P:Poly E):Prop:=
 ∃a b:F, ∀i,φ (pderiv i P)=a*φ (pderiv i Q)+b*φ (pderiv i H)
theorem Frame.cancel{a b:Poly E}(ha:φ a≠0)(hp:φ P=0)(hh:φ H=0)
  (hs:Frame φ Q H (a*P-b*H)):Frame φ Q H P:=by
 obtain⟨x,y,h⟩:=hs
 refine⟨x/φ a,(y+φ b)/φ a,fun i=> ?_⟩
 have he:=h i
 rw[map_sub,Derivation.leibniz,Derivation.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,
  smul_eq_mul,map_sub,map_add,map_add,map_mul,map_mul,map_mul,map_mul,hp,hh,zero_mul,
  zero_mul,add_zero,add_zero] at he
 field_simp
 linear_combination he
theorem Frame.simple(hg:base (RingHom.ker φ)=Ideal.span {q})(hp:vary φ P=0):
  Frame φ (lower E q) H P:=by
 have hq:φ (lower E q)=0:=show q∈base (RingHom.ker φ) from
  hg.symm ▸ Ideal.mem_span_singleton_self _
 obtain⟨a,rfl⟩:=cylinder hg hp
 exact⟨φ a,0,fun i=>by
  rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hq,
   zero_mul,zero_add,zero_mul,add_zero]⟩
theorem frames(hg:base (RingHom.ker φ)=Ideal.span {q})
  (hH:φ H=0)(hH':vary φ H≠0)
  (least:∀W,φ W=0→vary φ W≠0 →
   (vary φ H).natDegree≤(vary φ W).natDegree)
  (hp:φ P=0):Frame φ (lower E q) H P:=by
 suffices ∀n, ∀W,(vary φ W).natDegree≤n→φ W=0→Frame φ (lower E q) H W from
  this _ P le_rfl hp
 intro n
 induction n using Nat.strong_induction_on with
 | ind n ih=>
  intro W hw he
  by_cases hz:vary φ W=0
  · exact Frame.simple hg hz
  obtain⟨a,b,ha,h⟩:=erase hz hH' (least W he hz)
  apply Frame.cancel (b:=b) ha he hH
  rcases h with h|h
  · exact Frame.simple hg h
  exact ih _ (lt_of_lt_of_le h hw) _ le_rfl (by rw[map_sub,map_mul,map_mul,he,hH];ring)
theorem lower_quiet(q:Base E):pderiv 3 (lower E q)=0:=
 pderiv_eq_zero_of_notMem_vars (fun h=>
  mem_vars_iff_degreeOf_ne_zero.mp h (lower_degree3 _))
theorem one_rank[Infinite E](hd:dim (RingHom.ker φ)=2)
  (hh:φ H=0)(hn:φ (pderiv 3 H)≠0):
  ∃Q, ∀G,φ G=0→φ (pderiv 3 G)=0 →
   ∃a:F, ∀i,φ (pderiv i G)=a*φ (pderiv i Q):=by
 have hp:(RingHom.ker φ).IsPrime:=RingHom.ker_isPrime _
 have he:=base_dim (H:=H) hp hd hh hn
 have hb:(base (RingHom.ker φ)).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨q,_,hg⟩:=prime_surface hb he
 have hx:∃n, ∃W,φ W=0∧vary φ W≠0∧(vary φ W).natDegree=n:=
  ⟨_,H,hh,proper φ hn,rfl⟩
 obtain⟨W,hw,hz,ht⟩:=Nat.find_spec hx
 have hmin (G) (h:φ G=0) (h':vary φ G≠0):
   (vary φ W).natDegree≤(vary φ G).natDegree:=
  ht.trans_le (Nat.find_min' hx ⟨G,h,h',rfl⟩)
 have tall:φ (pderiv 3 W)≠0:=by
  obtain⟨a,b,h⟩:=frames hg hw hz hmin hh
  intro he
  apply hn
  rw[h,lower_quiet,map_zero,he,mul_zero,mul_zero,add_zero]
 refine⟨lower E q,fun G h h'=> ?_⟩
 obtain⟨a,b,ha⟩:=frames hg hw hz hmin h
 rw[ha,lower_quiet,map_zero,mul_zero,zero_add] at h'
 obtain rfl:=(mul_eq_zero.mp h').resolve_right tall
 exact⟨a,fun i=>by rw[ha,zero_mul,add_zero]⟩
end Aster71.Blossom
end
end
section
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Blossom
open MvPolynomial Finset Koala73.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {H P G Q:Poly E}{q:Base E}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {M:Motion E J}{m n p w:ℕ}
theorem stair(d:Derivation ℤ E E)(G:Poly E)
  (i j:J)(h:i.val+1=j.val):
  pderiv j (dr d 1 (after 3) G)=dr d 1 (after 3) (pderiv j G)+pderiv i G:=by
 induction G using MvPolynomial.induction_on with
 | C r=>simp[dr_C]
 | add a b ha hb=>rw[map_add,map_add,map_add,map_add,map_add,ha,hb];ring
 | mul_X a k ha=>
  have hk:pderiv j (dr d 1 (after 3) (MvPolynomial.X k)) =
    dr d 1 (after 3) (pderiv j (MvPolynomial.X k)) +
     pderiv i (MvPolynomial.X k) (R:=E):=by
   rw[dr_X]
   fin_cases i<;>fin_cases j<;>first | contradiction | (fin_cases k <;>
    simp[after,pderiv_X,Pi.single_apply])
  simp only[Derivation.leibniz,smul_eq_mul,map_add,ha,hk]
  ring
theorem ascend(ho:Orbit φ M d δ)
  (hv:∀i:J,i<3→M.v i=M.D*after 3 i)
  (he:φ G=0)(h₃:pderiv 3 G=0):
  φ (dr d 1 (after 3) G)=0:=by
 have hm:M.differential d G=M.D*dr d 1 (after 3) G:=by
  rw[Motion.differential,dr_apply,dr_apply,one_mul,mul_add,mul_sum]
  congr 1
  refine sum_congr rfl (fun i _=> ?_)
  by_cases h:i<3
  · rw[hv i h,mul_assoc]
  have hi:i=3:=by omega
  rw[hi,h₃,mul_zero,mul_zero,mul_zero]
 have hh:=ho.coeff G
 rw[hm,map_mul,he,map_zero] at hh
 exact mul_left_cancel₀ ho.denom hh
theorem vanish[Infinite E](hd:dim (RingHom.ker φ)=2)
  (hh:φ H=0)(hn:φ (pderiv 3 H)≠0)
  (ho:Orbit φ M d δ)(hv:∀i:J,i<3→M.v i=M.D*after 3 i)
  (G:Poly E)(he:φ G=0)(h₂:pderiv 2 G=0)(h₃:pderiv 3 G=0):
  ∀i:J,i.val<2→φ (pderiv i G)=0:=by
 obtain⟨Q,hQ⟩:=one_rank hd hh hn
 obtain⟨a,ha⟩:=hQ G he (by rw[h₃,map_zero])
 obtain⟨b,hb⟩:=hQ _ (ascend ho hv he h₃)
  (by rw[stair _ _ 2 3 (by decide),h₃,h₂,map_zero,zero_add,map_zero])
 have hcross (i j:J) (hj:φ (pderiv j G)=0) (h:i.val+1=j.val):
   φ (pderiv i G)=0:=by
  have hz:φ (dr d 1 (after 3) (pderiv j G))=0:=
   ascend ho hv hj (by rw[pderiv_comm,h₃,map_zero])
  have hx:=hb j
  rw[stair _ _ i j h,map_add,hz,zero_add] at hx
  rw[ha] at hj
  by_cases e:a=0
  · rw[ha,e,zero_mul]
  rw[hx,(mul_eq_zero.mp hj).resolve_left e,mul_zero]
 have h₁:=hcross 1 2 (by rw[h₂,map_zero]) (by decide)
 intro i hi
 fin_cases i
 · exact hcross 0 1 h₁ (by decide)
 · exact h₁
 · contradiction
 · contradiction
end Aster71.Blossom
end
end
section
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Blossom
open MvPolynomial Finset Koala73.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {H P G Q:Poly E}{q:Base E}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {M:Motion E J}{m n p w:ℕ}
open Integral19
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]{L:ℕ}
local notation "eX" => algebraMap (Polynomial k) E
theorem silent_step(ho:Orbit φ M d δ)(h:φ G=0)
  (hq:∀i,pderiv i G=0):
  φ (shift d G)=0:=by
 have he:=ho.coeff G
 rw[Motion.differential,dr_apply] at he
 simp only[hq,mul_zero,sum_const_zero,add_zero,map_mul,h,map_zero] at he
 exact(mul_eq_zero.mp he).resolve_left ho.denom
theorem silent_next(d:Derivation ℤ E E)(hq:∀i,pderiv i G=0):
  ∀i,pderiv i (shift d G)=0:=by
 intro i
 ext a
 rw[coeff_pderiv,shift_coeff]
 have h:=coeff_pderiv (i:=i) G a
 rw[hq,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at h
 rw[AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
 rcases mul_eq_zero.mp h.symm with h|h
 · rw[h,map_zero,zero_mul]
 rw[h,mul_zero]
theorem reduced(hd:NaturalDeriv k d)(h:PolyBox k L G):
  PolyBox k (L-1) (shift d G):=by
 intro j
 obtain⟨f,hf,he⟩:=h j
 exact⟨Polynomial.derivative f,(Polynomial.natDegree_derivative_le f).trans
  (Nat.sub_le_sub_right hf 1),by rw[shift_coeff,←he,hd]⟩
theorem last(ho:Orbit φ M d δ)(hd:NaturalDeriv k d)(h:PolyBox k L P)
  (hn:P≠0)(hc:Costs P n w)(he:φ P=0)(hq:∀i,pderiv i P=0):
  ∃G,G≠0∧φ G=0∧Costs G n w∧PolyBox k L G ∧
   (∀i,pderiv i G=0)∧shift d G=0:=by
 induction L generalizing P with
 | zero=>
  refine⟨P,hn,he,hc,h,hq,?_⟩
  ext i
  obtain⟨f,hf,ha⟩:=h i
  rw[shift_coeff,←ha,hd,Polynomial.eq_C_of_natDegree_eq_zero
   (Nat.eq_zero_of_le_zero hf),Polynomial.derivative_C,map_zero,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
 | succ L ih=>
  by_cases hz:shift d P=0
  · exact⟨P,hn,he,hc,h,hq,hz⟩
  obtain⟨G,hn,he,hc,hb,hq,hz⟩:=ih (reduced hd h) hz
   ⟨shift_cap d hc.1,shift_cap d hc.2⟩ (silent_step ho he hq) (silent_next d hq)
  refine⟨G,hn,he,hc,?_,hq,hz⟩
  intro i
  obtain⟨f,hf,ha⟩:=hb i
  exact⟨f,Nat.le_succ_of_le hf,ha⟩
end Aster71.Blossom
end
end
section
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Integral19
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable {E F : Type} [Field E] [Field F] {B : Box J} {φ : Poly E →+* F}

variable {P Q : Poly E} {m n r s w a b : ℕ} {i : J}

theorem Normal.cons {l : List J} (h : Normal l) (hi : 2 ≤ i.val) :
    Normal (i::l) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · exact hi
  exact h j hj

theorem normalPart_add (l : List J) (P Q : Poly E) :
    normalPart l (P+Q) = normalPart l P + normalPart l Q := by
  induction l generalizing P Q with
  | nil => rfl
  | cons i l ih =>
    change normalPart l (pderiv i (P+Q)) = normalPart l (pderiv i P) + normalPart l (pderiv i Q)
    rw [map_add,ih]

theorem NormalAt.step (h : NormalAt φ P m) (hi : 2 ≤ i.val) :
    NormalAt φ (pderiv i P) (m-1) := by
  intro a ha hl
  exact h _ (ha.cons hi) (by rw [List.length_cons];omega)

theorem NormalAt.iter (h : NormalAt φ P m) (hi : 2 ≤ i.val) (k : ℕ) :
    NormalAt φ ((pderiv i)^[k] P) (m-k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply',show m-k.succ=m-k-1 by omega]
    exact ih.step hi

theorem NormalAt.mul (h : NormalAt φ P m) (g : NormalAt φ Q n) :
    NormalAt φ (P*Q) (m+n) := by
  intro l hl hn
  induction l generalizing P Q m n with
  | nil =>
    change φ (P*Q)=0
    rw [map_mul]
    simp only [List.length_nil] at hn
    by_cases hm : 0 < m
    · rw [h.zero hm,zero_mul]
    rw [g.zero (by omega),mul_zero]
  | cons i l ih =>
    have hi := hl i (List.mem_cons_self ..)
    rw [List.length_cons] at hn
    change φ (normalPart l (pderiv i (P*Q))) = 0
    rw [pderiv_mul,normalPart_add,map_add,ih (h.step hi) g hl.tail (by omega),
      ih h (g.step hi) hl.tail (by omega),add_zero]

theorem NormalAt.pow (h : NormalAt φ P m) (k : ℕ) : NormalAt φ (P^k) (k*m) := by
  induction k with
  | zero =>
    intro a _ ha
    omega
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul h

theorem NormalAt.combine (h : NormalAt φ P m) (g : NormalAt φ Q n) (a b : ℕ) :
    NormalAt φ (P^a*Q^b) (a*m+b*n) := (h.pow a).mul (g.pow b)

theorem Costs.times (h : Costs P n w) (g : Costs Q r s) :
    Costs (P*Q) (n+r) (w+s) := ⟨h.1.mul g.1,h.2.mul g.2⟩

theorem Costs.power (h : Costs P n w) (a : ℕ) :
    Costs (P^a) (a*n) (a*w) := ⟨h.1.pow a,h.2.pow a⟩

theorem Costs.pd (h : Costs P n w) (i : J) :
    Costs (pderiv i P) (n-1) (w-i.val) := ⟨h.1.pd i,h.2.pd i⟩

theorem Costs.partials (h : Costs P n w) (i : J) (k : ℕ) :
    Costs ((pderiv i)^[k] P) (n-k) (w-k*i.val) := by
  induction k with
  | zero => simpa only [Function.iterate_zero_apply,Nat.zero_mul,Nat.sub_zero] using h
  | succ k ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul,show n-k.succ=n-k-1 by omega,
        show w-(k*i.val+i.val)=w-k*i.val-i.val by omega]
    exact ih.pd i

end Aster71.Integral19
end
end
section
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Integral19
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{P:Poly E}{n w m p:ℕ}
/-- The k-fold ordinary derivative multiplies by a block of k
consecutive integers, even when the ambient degree is much larger than p. -/
theorem coeff_iter_pd(i:J)(a:J →₀ ℕ)(k:ℕ)(P:Poly E):
  ((pderiv i)^[k] P).coeff a =
   P.coeff (a+Finsupp.single i k)*(((a i+1).ascFactorial k:ℕ):E):=by
 induction k generalizing P with
 | zero=>simp
 | succ k ih=>
  rw[Function.iterate_succ_apply,ih,coeff_pderiv,Finsupp.add_apply,
   Finsupp.single_eq_same,Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add,
   Nat.cast_add,Nat.cast_add,Nat.cast_one,Finsupp.single_add,
   ←add_assoc a]
  ring
theorem partial_char[CharP E p](hp:0<p)(i:J)(P:Poly E):
  (pderiv i)^[p] P=0:=by
 ext a
 rw[coeff_iter_pd,MvPolynomial.coeff_zero]
 have hx:p∣(a i+1).ascFactorial p:=
  (Nat.dvd_factorial hp le_rfl).trans (Nat.factorial_dvd_ascFactorial _ _)
 rw[(CharP.cast_eq_zero_iff E p _).mpr hx,mul_zero]
 rfl
theorem keep_partial{i:J}(h:pderiv i P=0)(j:J)(k:ℕ):
  pderiv i ((pderiv j)^[k] P)=0:=by
 induction k with
 | zero=>exact h
 | succ k ih=>rw[Function.iterate_succ_apply',pderiv_comm,ih,map_zero]
/-- Select the last nonzero derivative in one direction. This preserves
any other coordinate partials that already vanished identically. -/
theorem last_partial[CharP E p](hp:0<p)(i:J)(hne:P≠0)(hc:Costs P n w):
  ∃k<p,let G:=(pderiv i)^[k] P
       G≠0∧Costs G n w∧pderiv i G=0∧ ∀j,pderiv j P=0→pderiv j G=0:=by
 let S:=(range p).filter (fun k=>(pderiv i)^[k] P≠0)
 have hS:S.Nonempty:=⟨0,mem_filter.mpr ⟨mem_range.mpr hp,hne⟩⟩
 let k:=S.max' hS
 obtain⟨hk,hlive⟩:=mem_filter.mp (S.max'_mem hS)
 have hk':k<p:=mem_range.mp hk
 refine⟨k,hk',hlive,(hc.partials i k).mono (Nat.sub_le ..) (Nat.sub_le ..),?_,
  fun j hj=>keep_partial hj i k⟩
 change pderiv i ((pderiv i)^[k] P)=0
 rw[←Function.iterate_succ_apply' (pderiv i) k P]
 by_cases he:k+1=p
 · rw[Nat.succ_eq_add_one,he];exact partial_char hp i P
 by_contra hf
 have hh:k+1∈S:=mem_filter.mpr ⟨mem_range.mpr (by omega),hf⟩
 have:k+1≤k:=S.le_max' _ hh
 omega
/-- Isolate nonzero residues in the two normal directions without leaving
the original degree bounds. No separability or tangent hypothesis is used. -/
theorem NormalAt.isolate[CharP E p](hp:0<p)(h:NormalAt φ P m)
  (hm:2*(p-1)< m)(hne:P≠0)(hc:Costs P n w):
  ∃G,G≠0∧Costs G n w∧φ G=0∧pderiv 2 G=0∧pderiv 3 G=0:=by
 obtain⟨k,hk,hk',h₁,h₂,_⟩:=last_partial hp 2 hne hc
 obtain⟨t,ht,ht',h₃,h₄,h₅⟩:=last_partial hp 3 hk' h₁
 have he:=(h.iter (i:=2) (by decide) k).iter (i:=3) (by decide) t
 exact⟨_,ht',h₃,he.zero (by omega),h₅ 2 h₂,h₄⟩
/-- The same isolation procedure preserves any invariant closed under
the two chosen coordinate partials. -/
theorem isolate_pair[CharP E p](hp:0<p)(i j:J)
  (hne:P≠0)(hc:Costs P n w)(I:Poly E→ Prop)(he:I P)
  (step:∀G,I G→ ∀a:J,a=i∨a=j→I (pderiv a G)):
  ∃G,G≠0∧Costs G n w∧I G∧pderiv i G=0∧pderiv j G=0:=by
 have iter (G) (h:I G) (a:J) (hh:a=i∨a=j) (k:ℕ):
   I ((pderiv a)^[k] G):=by
  induction k with
  | zero=>exact h
  | succ k ih=>rw[Function.iterate_succ_apply'];exact step _ ih a hh
 obtain⟨k,_,hk,h₁,h₂,_⟩:=last_partial hp i hne hc
 obtain⟨t,_,ht,h₃,h₄,h₅⟩:=last_partial hp j hk h₁
 exact⟨_,ht,h₃,iter _ (iter _ he i (Or.inl rfl) k) j (Or.inr rfl) t,h₅ i h₂,h₄⟩
end Aster71.Integral19
end
end
section
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Blossom
open MvPolynomial Finset Koala73.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {H P G Q:Poly E}{q:Base E}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {M:Motion E J}{m n p w:ℕ}
open Integral19
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]{L:ℕ}
local notation "eX" => algebraMap (Polynomial k) E
variable[CharP k p][CharP E p][Fact (Nat.Prime p)][PerfectField k]
theorem shorten(hp:0<p)(hd:NaturalDeriv k d)(f:Polynomial k)
  (hf:f.natDegree≤L)(hs:d (eX f)=0):
  ∃g:Polynomial k,g.natDegree≤L/p∧(eX g)^p=eX f:=by
 rw[hd] at hs
 have hh:Polynomial.derivative f=0:=
  (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial k) E)).mp hs
 obtain⟨g,hg⟩:=Polynomial.map_surjective (frobenius k p)
  (surjective_frobenius k p) (Polynomial.contract p f)
 have he:g^p=f:=by
  rw[←Polynomial.map_frobenius_expand,Polynomial.map_expand,hg,Polynomial.expand_contract p hh hp.ne']
 refine⟨g,?_,by rw[←map_pow,he]⟩
 rw[←he,Polynomial.natDegree_pow,mul_comm] at hf
 exact(Nat.le_div_iff_mul_le hp).mpr hf
theorem divisible(p:ℕ)[CharP E p](hq:∀i,pderiv i P=0)
  {a:J →₀ ℕ}(ha:a∈P.support):
  ∃b:J →₀ ℕ,p•b=a:=by
 have h (i:J):p∣a i:=by
  by_cases hz:a i=0
  · rw[hz];exact dvd_zero _
  have hw:Finsupp.single i 1≤a:=Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hz)
  have he:=coeff_pderiv (i:=i) P (a-Finsupp.single i 1)
  rw[hq,AddMonoidAlgebra.coeff_zero,tsub_add_cancel_of_le hw] at he
  have hz':=(mul_eq_zero.mp he.symm).resolve_left (mem_support_iff.mp ha)
  rw[←Nat.cast_add_one,←CharP.cast_eq_zero_iff E p] at *
  simpa[Finsupp.tsub_apply,Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)] using hz'
 choose b hb using h
 refine⟨Finsupp.equivFunOnFinite.symm b,?_⟩
 ext i
 simpa[Finsupp.smul_apply,smul_eq_mul] using (hb i).symm
theorem divided(hp:0<p){b:J →₀ ℕ}{a:E}
  {t:J→ℕ}(hw:Finsupp.weight t (p•b)≤w):
  WeightCap t (w/p) (monomial b a):=by
 intro i hi
 obtain rfl:=mem_singleton.mp (support_monomial_subset hi)
 rw[map_nsmul,smul_eq_mul,mul_comm] at hw
 exact(Nat.le_div_iff_mul_le hp).mpr hw
theorem roots(hp:0<p)(hd:NaturalDeriv k d)
  (hc:Costs P n w)(hb:PolyBox k L P)(hq:∀i,pderiv i P=0)
  (hs:shift d P=0):
  ∃G,G^p=P∧Costs G (n/p) (w/p)∧PolyBox k (L/p) G:=by
 suffices ∀S:Finset (J →₀ ℕ),S⊆P.support →
   ∃G,G^p= ∑i∈S,monomial i (P.coeff i) ∧
    Costs G (n/p) (w/p)∧PolyBox k (L/p) G by
  obtain⟨G,he,hc',hb'⟩:=this _ (Subset.rfl)
  exact⟨G,he.trans (as_sum P).symm,hc',hb'⟩
 intro S
 induction S using Finset.induction_on with
 | empty=>exact fun _=>⟨0,by rw[zero_pow hp.ne',sum_empty],
   ⟨WeightCap.zero,WeightCap.zero⟩,PolyBox.zero⟩
 | @insert a S ha ih=>
  intro hi
  obtain⟨G,hg,hg',hg''⟩:=ih (fun _ he=>hi (mem_insert_of_mem he))
  have h₀:=hi (mem_insert_self a S)
  obtain⟨b,rfl⟩:=divisible p hq h₀
  obtain⟨f,hf,hh⟩:=hb (p•b)
  have hu:d (eX f)=0:=by
   rw[hh,←shift_coeff,hs,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  obtain⟨g,hg₀,he⟩:=shorten hp hd f hf hu
  refine⟨monomial b (eX g)+G,?_,⟨(divided hp (hc.1 _ h₀)).add hg'.1,
   (divided hp (hc.2 _ h₀)).add hg'.2⟩,PolyBox.add ?_ hg''⟩
  · rw[←frobenius_def,map_add,frobenius_def,frobenius_def,monomial_pow,he,hh,
     hg,sum_insert ha]
  · intro i
    rw[coeff_monomial]
    split
    · exact⟨g,hg₀,rfl⟩
    exact⟨0,by simp,map_zero _⟩
end Aster71.Blossom
end
end
section
set_option maxRecDepth 18000
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable {E F : Type} [Field E] [Field F] {B : Box J} {φ : Poly E →+* F}

variable {P Q : Poly E} {n w m p L M : ℕ}
    {k : Type} [Field k] [Algebra (Polynomial k) E]

theorem PolyBox.mul (h : PolyBox k L P) (g : PolyBox k M Q) :
    PolyBox k (L+M) (P*Q) := by
  choose f hf hf' using h
  choose f₁ hg hg' using g
  intro a
  rw [MvPolynomial.coeff_mul]
  refine ⟨∑ x ∈ antidiagonal a, f x.1 * f₁ x.2,?_,?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro x _
    exact (Polynomial.natDegree_mul_le ..).trans (Nat.add_le_add (hf _) (hg _))
  rw [map_sum]
  exact sum_congr rfl fun x _ => by rw [map_mul,hf',hg']

theorem PolyBox.one : PolyBox k L (1 : Poly E) := by
  intro a
  rw [MvPolynomial.coeff_one]
  split
  · exact ⟨1,by simp,by simp⟩
  exact ⟨0,by simp,by simp⟩

theorem PolyBox.pow (h : PolyBox k L P) (a : ℕ) : PolyBox k (a*L) (P^a) := by
  induction a with
  | zero => rw [pow_zero];exact PolyBox.one
  | succ a ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul h

variable [IsFractionRing (Polynomial k) E]

theorem PolyBox.iter_pd (h : PolyBox k L P) (i : J) (a : ℕ) :
    PolyBox k L ((pderiv i)^[a] P) := by
  induction a with
  | zero => exact h
  | succ a ih => rw [Function.iterate_succ_apply'];exact ih.pd i

theorem PolyBox.normal (h : PolyBox k L P) (a : List J) :
    PolyBox k L (Integral19.normalPart a P) := by
  induction a generalizing P with
  | nil => exact h
  | cons i a ih => exact ih (h.pd i)

namespace Integral19

theorem NormalAt.isolate_box [CharP E p] (hp : 0 < p) (h : NormalAt φ P m)
    (hm : 2*(p-1) < m) (hne : P ≠ 0) (hc : Costs P n w) (hb : PolyBox k L P) :
    ∃ G, G ≠ 0 ∧ Costs G n w ∧ PolyBox k L G ∧ φ G = 0 ∧
      pderiv 2 G = 0 ∧ pderiv 3 G = 0 := by
  obtain ⟨a,ha,ha',h₁,h₂,_⟩ := last_partial hp 2 hne hc
  obtain ⟨t,ht,ht',h₃,h₄,h₅⟩ := last_partial hp 3 ha' h₁
  have he := (h.iter (i:=2) (by decide) a).iter (i:=3) (by decide) t
  exact ⟨_,ht',h₃,(hb.iter_pd 2 a).iter_pd 3 t,he.zero (by omega),h₅ 2 h₂,h₄⟩

theorem isolate_base_box [CharP E p] (hp : 0 < p) (hne : P ≠ 0) (hc : Costs P n w)
    (hb : PolyBox k L P) (he : φ P = 0) (h₂ : pderiv 2 P = 0) (h₃ : pderiv 3 P = 0)
    (step : ∀ G, φ G = 0 → pderiv 2 G = 0 → pderiv 3 G = 0 →
      ∀ i : J, i.val < 2 → φ (pderiv i G) = 0) :
    ∃ G, G ≠ 0 ∧ Costs G n w ∧ PolyBox k L G ∧ φ G = 0 ∧ ∀ i, pderiv i G = 0 := by
  let I (G : Poly E) := PolyBox k L G ∧ φ G = 0 ∧ pderiv 2 G = 0 ∧ pderiv 3 G = 0
  have hi : I P := ⟨hb,he,h₂,h₃⟩
  have hs (G) (h : I G) (a : J) (ha : a=0 ∨ a=1) : I (pderiv a G) := by
    have hl : a.val < 2 := by rcases ha with rfl|rfl <;> decide
    obtain ⟨hb',he',h₂',h₃'⟩ := h
    exact ⟨hb'.pd a,step G he' h₂' h₃' a hl,
      by rw [pderiv_comm,h₂',map_zero],by rw [pderiv_comm,h₃',map_zero]⟩
  obtain ⟨G,hG,hc',⟨hb',he',h₂',h₃'⟩,h₀',h₁'⟩ := isolate_pair hp 0 1 hne hc I hi hs
  refine ⟨G,hG,hc',hb',he',?_⟩
  intro i
  fin_cases i
  · exact h₀'
  · exact h₁'
  · exact h₂'
  · exact h₃'

end Integral19
end Aster71
end
end
section
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Blossom
open MvPolynomial Finset Koala73.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable {E F : Type} [Field E] [Field F] {φ : Poly E →+* F}
    {H P G Q : Poly E} {q : Base E} {d : Derivation ℤ E E} {δ : Derivation ℤ F F}
    {M : Motion E J} {m n p w : ℕ}

open Integral19
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E] {L : ℕ}
local notation "eX" => algebraMap (Polynomial k) E

variable [CharP k p] [CharP E p] [Fact (Nat.Prime p)] [PerfectField k] [Infinite E]
    {r s t V : ℕ}

structure Site (φ : Poly E →+* F) (M : Motion E J) (d : Derivation ℤ E E)
    (δ : Derivation ℤ F F) : Prop where
  size : dim (RingHom.ker φ) = 2
  sep : ∃ H, φ H = 0 ∧ φ (pderiv 3 H) ≠ 0
  orbit : Orbit φ M d δ
  velocity : ∀ i : J, i < 3 → M.v i = M.D * after 3 i

def LawAt (k : Type) [Field k] [Algebra (Polynomial k) E]
    (φ : Poly E →+* F) (n w L : ℕ) : Prop :=
  ∃ P, P ≠ 0 ∧ φ P = 0 ∧ Costs P n w ∧ PolyBox k L P

def Ticket (k : Type) [Field k] [Algebra (Polynomial k) E]
    (φ : Poly E →+* F) (n w L m : ℕ) : Prop :=
  ∃ P, P ≠ 0 ∧ NormalAt φ P m ∧ Costs P n w ∧ PolyBox k L P

theorem LawAt.looser (h : LawAt k φ n w L) (hn : n ≤ r) (hw : w ≤ s) (hl : L ≤ V) :
    LawAt k φ r s V := by
  obtain ⟨P,hp,he,hc,hb⟩ := h
  refine ⟨P,hp,he,⟨hc.1.mono hn,hc.2.mono hw⟩,fun i => ?_⟩
  obtain ⟨f,hf,he⟩ := hb i
  exact ⟨f,hf.trans hl,he⟩

theorem Ticket.power (h : Ticket k φ n w L m) (a : ℕ) :
    Ticket k φ (a*n) (a*w) (a*L) (a*m) := by
  obtain ⟨P,hp,he,hc,hb⟩ := h
  exact ⟨P^a,pow_ne_zero _ hp,he.pow a,hc.power a,hb.pow a⟩

theorem Ticket.product (h : Ticket k φ n w L m) (g : Ticket k φ r s V t) :
    Ticket k φ (n+r) (w+s) (L+V) (m+t) := by
  obtain ⟨P,hp,he,hc,hb⟩ := h
  obtain ⟨Q,hq,hf,hc',hb'⟩ := g
  exact ⟨P*Q,mul_ne_zero hp hq,he.mul hf,hc.times hc',hb.mul hb'⟩

theorem Site.extract (hp : 0 < p) (h : Site φ M d δ) (hd : NaturalDeriv k d)
    (u : Ticket k φ n w L m) (hm : 2*(p-1) < m) : LawAt k φ (n/p) (w/p) (L/p) := by
  obtain ⟨P,hp',ha,hb,hc⟩ := u
  obtain ⟨H,hh,hn⟩ := h.sep
  obtain ⟨G,hg,hc,hb,he,h₂,h₃⟩ := ha.isolate_box hp hm hp' hb hc
  obtain ⟨U,hu,hc,hb,he,hq⟩ := isolate_base_box hp hg hc hb he h₂ h₃
    (vanish h.size hh hn h.orbit h.velocity)
  obtain ⟨Q,hq',he,hc,hb,hq,hs⟩ := last h.orbit hd hb hu hc he hq
  obtain ⟨U₀,hz,hc,hb⟩ := roots hp hd hc hb hq hs
  refine ⟨U₀,fun e => hq' (hz.symm.trans (by rw [e,zero_pow hp.ne'])),?_,hc,hb⟩
  by_contra hne
  exact pow_ne_zero p hne (by rw [←map_pow,hz,he])


end Aster71.Blossom
end
end

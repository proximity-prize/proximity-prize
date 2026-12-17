import ProximityPrize.SubmissionLower.Port79_01
import ProximityPrize.SubmissionLower.Port79_19
import ProximityPrize.SubmissionLower.Port79_20
import ProximityPrize.SubmissionLower.Port79_21
import ProximityPrize.SubmissionLower.Port79_23
import ProximityPrize.SubmissionLower.Port79_24
import ProximityPrize.SubmissionLower.Port79_25
import ProximityPrize.SubmissionLower.Port79_26
import ProximityPrize.SubmissionLower.Port79_27
import ProximityPrize.SubmissionLower.Port79_28
import ProximityPrize.SubmissionLower.Port79_41
import ProximityPrize.SubmissionLower.Port79_42
import ProximityPrize.SubmissionLower.Jet4_Subcase2bRoute

/-!
Low window for allocation 01. Keep the word, message map and native prime
ideals fixed from the contact filtration through the final accounting.
-/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace Koala6979.Join03
noncomputable section

open Finset
open P1 (I K node)
open K1_13 (Geom Row PoleData embed extend OrderAt InBox Shape)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Row4Bank24000
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Subcase2b (genToGeo orderAtPrimeGen0 orderAtPrimeGen0_of_isPrime
  orderAtPrimeGen_zero_of_not_mem orderAtPrimeGen_ge_of_mem_symPow
  orderAtPrimeGen_pos_of_mem orderAtPrimeGen_mul height_comap_genToGeo_eq)
open Koala6978.Jet4.Subcase2bRoute (mem_symPow_comap_of_vanishesTo
  exists_sep_pair_of_height_two formallySmooth_residueField_of_height_two
  mem_maxPow_span_irred_iff)
open Koala6977.HigherDetect (Sym sym_iff PrimeCases)
open scoped BigOperators Classical

abbrev Jets:=MvPolynomial (Fin 4) GenericField
abbrev Surface:=Ideal Jets
abbrev Word:=I → K
abbrev Messages:=K → Polynomial K

local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
local instance:Infinite GenericField:=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

variable {w:Word} {Γ:Finset K} {s:Messages}

/-- One residue and quotient per label, with perturbations allowed on the
same support as the original hits. No choice of distinct pole roots. -/
def Restored (w:Word) {Γ:Finset K} {s:Messages} (P:PoleData Γ s):Prop:=
  ∀ γ ∈ Γ,∃ T R:Polynomial Geom,T.natDegree ≤ 131071 ∧
    R.natDegree < P.H.natDegree ∧ extend (s γ) = P.H * T + R ∧
    P.H ∣ Part20.multiplier P γ * R + Polynomial.C (P.z γ) * P.q ∧
    ∃ B:Finset I,179497 ≤ B.card ∧ ∀ i ∈ B,∀ U:Polynomial Geom,
      U.eval (embed (node i)) = 0 →
      (P.H * (T + U) + R).eval (embed (node i)) = embed (w i)

theorem restored (h:Part20.Messages w Γ s) (P:PoleData Γ s):Restored w P:=by
  intro γ hγ
  obtain ⟨T,R,ht,hr,he,hd⟩:=Part20.quotient_of_pole P hγ
  exact ⟨T,R,ht,hr,he,hd,h.restored_hits hγ he⟩

/-- The demand estimate is available on each piece after any removals. -/
def Occupancy (w:Word) (Γ:Finset K) (s:Messages):Prop:=
  ∀ Δ ⊆ Γ,∀ u:ℕ,0 < u →
    (∀ i,(∃ b ∈ Δ,(s b).eval (node i) ≠ w i) →
      (Δ.filter fun a => (s a).eval (node i) = w i).card ≤ u) → Δ.card ≤ 2*u

theorem occupancy (h:Part19.Messages6979 w Γ s):Occupancy w Γ s:=by
  intro Δ hΔ u hu ht
  have m:=h.mono hΔ
  exact Part42.message_capacity Δ s w hu m.degree m.distinct m.hits ht

theorem columns_down:Part41.Down jetColumns24000:=by
  intro x hx y hy
  apply jetExponents24000_finite.mem_toFinset.mpr
  apply Part21.taper_downward (n:=x - y)
  rw [add_tsub_cancel_of_le hy]
  exact jetExponents24000_finite.mem_toFinset.mp hx

theorem columns_box:Part41.BankColumns jetColumns24000:=by
  intro m hm
  have h:=jetExponents24000_finite.mem_toFinset.mp hm
  have hb:m.weight gradeWeight ≤ 32160:=h.1
  have hj:m.weight oldWeight ≤ 13920:=h.2.1
  rw [P0_9_2.weight_eq_sum m gradeWeight] at hb
  rw [P0_9_2.weight_eq_sum m oldWeight] at hj
  refine ⟨?_,hj,h.2.2.1⟩
  simpa only [gradeWeight,one_mul] using hb

theorem columns_fits {f:Jets} (hs:f.support ⊆ jetColumns24000) :
    Part27.Fits 32160 13920 4320 f:=by
  intro m hm
  have h:=jetExponents24000_finite.mem_toFinset.mp (hs hm)
  have hb:m.weight gradeWeight ≤ 32160:=h.1
  have hj:m.weight oldWeight ≤ 13920:=h.2.1
  refine ⟨?_,?_,h.2.2.1⟩
  · simpa [Finsupp.weight_eq_sum,Fin.sum_univ_four,gradeWeight,smul_eq_mul] using hb
  · simpa [Finsupp.weight_eq_sum,Fin.sum_univ_four,oldWeight,smul_eq_mul,
      Nat.mul_comm] using hj

theorem columns_card:jetColumns24000.card = Part41.supportSize:=
  jetColumns24000_card

def dim (w:Word) (i:ℕ):=Module.finrank GenericField (Part21.U w i)

theorem source_mass108 (w:Word) :
    515300000000000000 ≤ Part41.prefixMass (dim w) Part21.layers:=by
  have h:Part41.prefixMass (dim w) Part21.layers =
      ∑ i ∈ Icc 1 Part21.layers,dim w i:=by
    unfold Part41.prefixMass
    refine Finset.sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
    · intro i hi
      have:=mem_range.mp hi
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro i _ j _ hij
      omega
    · intro j hj
      obtain ⟨hl,hu⟩:=mem_Icc.mp hj
      exact ⟨j-1,mem_range.mpr (by omega),by omega⟩
    · intro i _
      rfl
  rw [h]
  exact Part21.layer_mass108 w

theorem source_mass (w:Word) :
    Part41.sourceMass ≤ Part41.prefixMass (dim w) Part21.layers:=by
  have h:Part41.prefixMass (dim w) Part21.layers =
      ∑ i ∈ Icc 1 Part21.layers,dim w i:=by
    unfold Part41.prefixMass
    refine Finset.sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
    · intro i hi
      have:=mem_range.mp hi
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro i _ j _ hij
      omega
    · intro j hj
      obtain ⟨hl,hu⟩:=mem_Icc.mp hj
      exact ⟨j-1,mem_range.mpr (by omega),by omega⟩
    · intro i _
      rfl
  rw [h]
  exact Part21.layer_mass w

theorem shifted_mass_fixed (w:Word) :
    Part27.mass ≤ 14*Part27.sourceSize + ∑ i ∈ range 93578,dim w (14+i+1):=by
  have h:=source_mass w
  unfold Part41.prefixMass at h
  rw [show Part21.layers = 14+93578 by rfl,sum_range_add] at h
  refine h.trans (Nat.add_le_add_right ?_ _)
  calc
    _ ≤ ∑ _i ∈ range 14,Part27.sourceSize:=
      sum_le_sum fun i _ => Part21.dim_le w (i+1)
    _ = 14*Part27.sourceSize:=by rw [sum_const,card_range,smul_eq_mul]

/-- A retention test on bounded generators suffices. This extends it to
the full rational span and does not attach physical weights to that span. -/
def Retains (w:Word) (P:Surface):Prop:=
  ∀ r:ℕ,∀ W ∈ Part21.bank w (Part21.limit r),
    Part27.LocalOrder P (Part21.generic W) (r-3)


/-- Supply the actual geometric branch and its order tests. The small
length is the closed fibre length, with the native ideal extended back. -/
def Branch (w:Word) (P:Surface):Prop:=
  ∃ («Z» :Ideal K1_13_6.GeoJets) (hz: «Z».IsPrime),
    «Z».comap genToGeo = P ∧ «Z».height = 2 ∧
    K1_13_6.cycleLength ((«Z».comap genToGeo).map genToGeo) «Z» hz < (K1.p:ℕ∞) ∧
    ∀ r:ℕ,∀ W ∈ Part21.bank w (Part21.limit r),
      Koala6978.Jet4.AlgGeo.VanishesTo «Z» (K1_13_6.toGeneric W) (r-3)

open MvPolynomial (pderiv)

def SmoothPair (P:Surface) [P.IsPrime]:Prop:=
  P.height = 2 ∧
  Algebra.FormallySmooth GenericField (IsLocalRing.ResidueField (Localization.AtPrime P)) ∧
  ∃ f g:Jets,f ∈ P ∧ g ∈ P ∧ ∃ j l:Fin 4,
    pderiv j f * pderiv l g - pderiv l f * pderiv j g ∉ P

theorem Branch.prime {P:Surface} (h:Branch w P):P.IsPrime:=by
  obtain ⟨«Z»,hz,rfl,_⟩:=h
  letI: «Z».IsPrime:=hz
  exact Ideal.comap_isPrime genToGeo «Z»

theorem Branch.smooth {P:Surface} (h:Branch w P) [P.IsPrime]:SmoothPair P:=by
  obtain ⟨«Z»,hz,rfl,hht,hlen,_⟩:=h
  letI: «Z».IsPrime:=hz
  obtain ⟨i,f,j,g,hf,hdf,hg,hdg,_⟩:=
    exists_sep_pair_of_height_two (q:=K1.p) hz hht hlen
  exact ⟨(height_comap_genToGeo_eq hz).trans hht,
    formallySmooth_residueField_of_height_two (q:=K1.p) hz hht hlen,
    Koala6977.Shadow.minor_of_sep_pair _ i f j g hf hdf hg hdg⟩

theorem Branch.height {P:Surface} (h:Branch w P):P.height = 2:=by
  obtain ⟨«Z»,hz,rfl,hht,_⟩:=h
  exact (height_comap_genToGeo_eq hz).trans hht

theorem Branch.retains {P:Surface} (h:Branch w P):Retains w P:=by
  obtain ⟨«Z»,hz,rfl,hht,hlen,hvan⟩:=h
  letI: «Z».IsPrime:=hz
  letI: («Z».comap genToGeo).IsPrime:=Ideal.comap_isPrime genToGeo «Z»
  intro r W hW
  have hv:Koala6978.Jet4.AlgGeo.VanishesTo «Z» (genToGeo (Part21.generic W)) (r-3):=by
    rw [show genToGeo (Part21.generic W) = K1_13_6.toGeneric W from Part25.base_row W]
    exact hvan r W hW
  exact (sym_iff (P:= «Z».comap genToGeo) (r:=r-3) (f:=Part21.generic W)).mp
    (mem_symPow_comap_of_vanishesTo hz hht hlen hv)

theorem Retains.span {P:Surface} (hr:Retains w P) (hp:P.IsPrime)
    (r:ℕ) {Q:Jets} (hq:Q ∈ Part21.U w r):Part27.LocalOrder P Q (r-3):=by
  letI:P.IsPrime:=hp
  let V:Ideal Jets:= (IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ (r-3)).comap
    (algebraMap Jets (Localization.AtPrime P))
  have hle:Part21.U w r ≤ V.restrictScalars GenericField:=by
    unfold Part21.U Part21.spanAt
    apply Submodule.span_le.mpr
    rintro _ ⟨W,rfl⟩
    exact (sym_iff (P:=P) (f:=Part21.generic W.val) (r:=r-3)).mpr
      (hr r W.val W.property)
  exact (sym_iff (P:=P) (f:=Q) (r:=r-3)).mp (hle hq)

/-- The product of the early factors is required only on physical generators. -/
def Early (w:Word) (E:Jets):Prop:=
  ∀ r:ℕ,∀ W ∈ Part21.bank w (Part21.limit r),E^(r-14) ∣ Part21.generic W

theorem Early.span {E:Jets} (h:Early w E) (r:ℕ) {Q:Jets}
    (hq:Q ∈ Part21.U w r):E^(r-14) ∣ Q:=by
  let V:Ideal Jets:=Ideal.span {E^(r-14)}
  have hle:Part21.U w r ≤ V.restrictScalars GenericField:=by
    unfold Part21.U Part21.spanAt
    apply Submodule.span_le.mpr
    rintro _ ⟨W,rfl⟩
    exact Ideal.mem_span_singleton.mpr (h r W.val W.property)
  exact Ideal.mem_span_singleton.mp (hle hq)

variable {T:Finset Surface} {E:Jets}

def prefixLayers (hE:Early w E) (hn:E ≠ 0) (ht:1 ≤ Part27.wd Part27.topExp E)
    (hb: ∀ P ∈ T,Branch w P) (ha: ∀ P ∈ T,E ∉ P) :
    Part27.Layers E (Part27.wd Part27.grade E) (Part27.wd Part27.idx E) T where
  row k:=Part21.U w (14+k+1)
  nested:=by
    intro i j hij
    exact Part21.nested w (show 14+i+1 ≤ 14+j+1 by omega)
  size k:=Part21.dim_le w _
  supply:= ⟨93578,shifted_mass_fixed w⟩
  divisible:=by
    intro k W hW
    simpa only [show 14+k+1-14 = k+1 by omega] using hE.span (14+k+1) hW
  debit:=by
    intro k Q hQ hne
    exact Part27.debit_of_product hn hne ht (i:=k+1)
      (columns_fits (Part21.support_spanAt (w:=w) (t:=Part21.limit (14+k+1)) hQ))
  prime P hP:= (hb P hP).prime
  avoids:=ha
  orders:=by
    intro P hP k W hW
    have h:= (hb P hP).retains.span (hb P hP).prime (14+k+1) hW
    obtain ⟨s,hs,hm⟩:=h
    exact ⟨s,hs,Ideal.pow_le_pow_right (by omega:k+1+7 ≤ 14+k+1-3) hm⟩

/-- Native orders count repeated factors. The index is the ideal itself,
even if several geometric branches or chart witnesses occurred earlier. -/
def native (T:Finset Surface) (wt:Surface → ℕ) (hp: ∀ P ∈ T,P.IsPrime) :
    Part41.Surfaces GenericField Surface where
  T:=T
  P:=id
  prime:=hp
  w:=wt
  v:=orderAtPrimeGen0
  outside:=by
    intro P hP f h
    letI:P.IsPrime:=hp P hP
    rw [orderAtPrimeGen0_of_isPrime]
    exact orderAtPrimeGen_zero_of_not_mem P h
  order:=by
    intro P hP r f hf hm
    letI:P.IsPrime:=hp P hP
    rw [orderAtPrimeGen0_of_isPrime]
    exact orderAtPrimeGen_ge_of_mem_symPow P r f hf hm

variable {wt:Surface → ℕ}

def data (wt:Surface → ℕ) (hb: ∀ P ∈ T,Branch w P):=
  native T wt (fun P hP => (hb P hP).prime)

theorem additive (wt:Surface → ℕ) (hb: ∀ P ∈ T,Branch w P) :
    Part41.AdditiveOrders (data wt hb):=by
  intro P hP f g hf hg
  letI:P.IsPrime:= (hb P hP).prime
  change orderAtPrimeGen0 P (f*g) = orderAtPrimeGen0 P f + orderAtPrimeGen0 P g
  rw [orderAtPrimeGen0_of_isPrime,orderAtPrimeGen0_of_isPrime,orderAtPrimeGen0_of_isPrime]
  exact orderAtPrimeGen_mul P (hb P hP).height hf hg

theorem retained_supply (wt:Surface → ℕ) (hb: ∀ P ∈ T,Branch w P) :
    ∃ t,Part41.sourceMass - 3*Part41.supportSize ≤
      Part41.prefixMass (Part41.ranks (data wt hb) jetColumns24000) t:=by
  refine Part41.supply_from_rows (data wt hb) columns_card (Part21.U w) 3 ?_
    ⟨Part21.layers,source_mass w⟩
  intro i W hW
  refine ⟨Part21.support_spanAt (t:=Part21.limit i) hW,?_⟩
  intro P hP
  letI:P.IsPrime:= (hb P hP).prime
  exact (sym_iff (P:=P) (f:=W) (r:=i-3)).mpr
    ((hb P hP).retains.span (hb P hP).prime i hW)

theorem cases_on (hb: ∀ P ∈ T,Branch w P) (P:Surface) (hP:P ∈ T) :
    @PrimeCases GenericField _ P (hb P hP).prime:=by
  letI:P.IsPrime:= (hb P hP).prime
  exact Or.inl (hb P hP).smooth.2

theorem full_blocks (wt:Surface → ℕ) (hb: ∀ P ∈ T,Branch w P) :
    ∃ W G:Jets,W ≠ 0 ∧ InBox (shape4 W) Part41.bank ∧
      Part41.OnAll (data wt hb) 399 W ∧ G ≠ 0 ∧ InBox (shape4 G) ⟨161,69,21⟩ ∧
      ∀ P ∈ T,G ∈ P:=
  Part41.full_equation_and_block (data wt hb) columns_down columns_box columns_card
    (fun P hP => (hb P hP).height) (cases_on hb) (retained_supply wt hb)


section MixedOrders

open Koala6977.Shadow (evalAtPrime evalAtPrime_zero exists_directions det_eq_sum
  derivative_of_square mem_square_of_directions)
open Koala6977.HigherDetect (DetectFirst dir detect_smooth detect_singular curved_of_detect)

/-- Allow both regular surfaces and prime divisors in the same filtration.
In the second case g is an auxiliary coordinate, with no ideal membership
required. -/
def TestPair (P:Surface) [P.IsPrime] (f g:Jets):Prop:=
  f ∈ P ∧
  ((P.height = 2 ∧ g ∈ P ∧ Algebra.FormallySmooth GenericField
    (IsLocalRing.ResidueField (Localization.AtPrime P))) ∨
    ∀ y:Jets,y ∈ P → f ∣ y)

def Testable (P:Surface) [P.IsPrime]:Prop:=
  ∃ f g:Jets,TestPair P f g ∧ ∃ j l:Fin 4,
    pderiv j f * pderiv l g - pderiv l f * pderiv j g ∉ P

theorem SmoothPair.testable {P:Surface} [P.IsPrime] (h:SmoothPair P):Testable P:=by
  obtain ⟨ht,hs,f,g,hf,hg,hm⟩:=h
  exact ⟨f,g,⟨hf,Or.inl ⟨ht,hg,hs⟩⟩,hm⟩

abbrev principal (f:Jets):Surface:=Ideal.span {f}

theorem principal_prime {f:Jets} (hf:Irreducible f): (principal f).IsPrime:=
  (Ideal.span_singleton_prime hf.ne_zero).mpr
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hf)

theorem principal_test {f:Jets} (hf:Irreducible f)
    (ht:0 < (shape4 f).t) (hp: (shape4 f).t < K1.p) [(principal f).IsPrime] :
    Testable (principal f):=by
  refine ⟨f,MvPolynomial.X 0,⟨Ideal.mem_span_singleton_self f,
    Or.inr (fun _ hy => Ideal.mem_span_singleton.mp hy)⟩,3,0,?_⟩
  rw [MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide: (0:Fin 4) ≠ 3),
      mul_one,mul_zero,sub_zero]
  exact fun h => Part41.proper_partial hf.ne_zero 3 ht hp (Ideal.mem_span_singleton.mp h)

/-- The two directions must work at once at all primes, including the
principal ones. Encode each two by two minor by a different exponent. -/
theorem joint_test {α:Type} [Fintype α] (P:α → Surface) [∀ i,(P i).IsPrime]
    (h: ∀ i,Testable (P i)) :
    ∃ a b:Fin 4 → GenericField,∀ i,∃ f g:Jets,TestPair (P i) f g ∧
      dir a f * dir b g - dir a g * dir b f ∉ P i:=by
  unfold Testable at h
  choose f g hfg using h
  let L (i:α):=IsLocalRing.ResidueField (Localization.AtPrime (P i))
  let ev (i:α):Jets →+* L i:=evalAtPrime (P i)
  let alg (i:α):Algebra GenericField (L i):=
    ((ev i).comp (algebraMap GenericField Jets)).toAlgebra
  let u (i:α) (j:Fin 4):=ev i (pderiv j (f i))
  let v (i:α) (j:Fin 4):=ev i (pderiv j (g i))
  have minors (i:α) (_:i ∈ univ): ∃ j l,u i j * v i l - u i l * v i j ≠ 0:=by
    obtain ⟨j,l,hm⟩:= (hfg i).2
    refine ⟨j,l,?_⟩
    unfold u v
    rw [← map_mul,← map_mul,← map_sub]
    exact fun hz => hm ((evalAtPrime_zero (P i) _).mp hz)
  obtain ⟨x,hx⟩:=exists_directions GenericField L univ u v minors
  have hev (i:α) (c:GenericField) (y:Jets) :
      ev i (c • y) = algebraMap GenericField (L i) c * ev i y:=by
    rw [Algebra.smul_def,map_mul]
    rfl
  refine ⟨fun j => x ^ j.val,fun j => x ^ (4 * j.val),?_⟩
  intro i
  refine ⟨f i,g i,(hfg i).1,fun hm => hx i (mem_univ i) ?_⟩
  rw [← det_eq_sum]
  have he:= (evalAtPrime_zero (P i) _).mpr hm
  change ev i _ = 0 at he
  simp only [dir,map_sub,map_mul,map_sum,hev,map_pow] at he
  exact he

theorem test_step {P:Surface} [P.IsPrime] {f g x:Jets} {a b:Fin 4 → GenericField}
    (hfg:TestPair P f g) (hn:dir a f * dir b g - dir a g * dir b f ∉ P)
    {j:ℕ} (hj:j < 766) (hx:Sym P (j+1) x)
    (ha:Sym P (j+1) (dir a x)) (hb:Sym P (j+1) (dir b x)) :
    Sym P (j+2) x:=by
  have hp:j+1 < K1.p:=by
    have:766 < K1.p:=by decide
    omega
  rcases hfg with ⟨hf,⟨ht,hg,hs⟩ | hd⟩
  · have det:DetectFirst P a b:=by
      intro y hy hya hyb l
      exact derivative_of_square P (pderiv l) hy
        (mem_square_of_directions P ht a b hf hg hn y hy hya hyb)
    exact detect_smooth hs det hp hx ha hb
  · have hall: ∀ y:Jets,y ∈ P → y.totalDegree ≤ x.totalDegree → f ∣ y:=
      fun y hy _ => hd y hy
    by_cases hfa:dir a f ∈ P
    · have hfb:dir b f ∉ P:=fun h =>
        hn (P.sub_mem (P.mul_mem_right _ hfa) (P.mul_mem_left _ h))
      exact detect_singular hf hfb hall hp le_rfl hx hb
    · exact detect_singular hf hfa hall hp le_rfl hx ha

theorem mixed_losses (S:Finset Surface) (hp: ∀ P ∈ S,P.IsPrime)
    (test: ∀ P (hP:P ∈ S),@Testable P (hp P hP)) :
    Part41.Losses (Part41.ranks (native S wt hp) jetColumns24000) 382:=by
  let D:=native S wt hp
  let V:=Part41.layer D jetColumns24000
  letI: ∀ r,Module.Finite GenericField (V r):=Part41.layer_finite D jetColumns24000
  let q:S → Surface:=fun i => i.val
  letI: ∀ i,(q i).IsPrime:=fun i => hp i i.property
  obtain ⟨a,b,hab⟩:=joint_test q (fun i => test i i.property)
  have hV (f:Jets) (r:ℕ) :
      f ∈ V r ↔ f.support ⊆ jetColumns24000 ∧ ∀ i ∈ univ,Sym (q i) r f:=by
    rw [show V r = Part41.layer D jetColumns24000 r from rfl,Part41.mem_layer]
    exact and_congr_right fun _ =>
      ⟨fun h i _ => h i i.property,fun h P hP => h ⟨P,hP⟩ (mem_univ _)⟩
  have hc:=curved_of_detect (a:=a) (b:=b) univ q jetColumns24000 columns_down V hV
    (by
      intro i _ j hj x _ hx ha hb
      obtain ⟨f,g,hfg,hn⟩:=hab i
      exact test_step hfg hn hj hx ha hb)
  intro i hi
  have h:=hc (i+1) (by omega) (by omega)
  let n:=Part41.ranks D jetColumns24000
  change ((i+1:ℕ):ℤ) * ((n (i+1):ℤ) - (n (i+2):ℤ)) ≤
    (((i+1:ℕ):ℤ)+1) * ((n i:ℤ) - (n (i+1):ℤ)) at h
  have anti:Antitone n:=Part41.ranks_anti D jetColumns24000
  change (i+1) * (n (i+1) - n (i+2)) ≤ (i+2) * (n i - n (i+1))
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul,Int.natCast_mul,Int.natCast_sub (anti (Nat.le_succ (i+1))),
    Int.natCast_sub (anti (Nat.le_succ i)),show ((i+2:ℕ):ℤ) = ((i+1:ℕ):ℤ)+1 by omega]
  exact h


/-- At the two last heavy rows reserve the late boundary layer for a
    direct four-dimensional intersection, instead of an early contact. -/
def gate91 (x:Shape) : ℕ :=
  if x.b=32 ∧ x.j=9 then 8 else
  if x.b=33 ∧ x.j=9 then 12 else
  if x.b=28 ∧ x.j=10 then 6 else
  if x.b=29 ∧ x.j=10 then 10 else
  if x.b=30 ∧ x.j=10 then 14 else
  if x.b=22 ∧ x.j=11 then 4 else
  if x.b=23 ∧ x.j=11 then 6 else
  if x.b=24 ∧ x.j=11 then 9 else
  if x.b=25 ∧ x.j=11 then 12 else
  if x.b=17 ∧ x.j=12 then 6 else
  if x.b=18 ∧ x.j=12 then 9 else
  if x.b=19 ∧ x.j=12 then 12 else
  if x.b=20 ∧ x.j=12 then 14 else
  if x.b=11 ∧ x.j=13 then 10 else
  if x.b=12 ∧ x.j=13 then 12 else
  if x.b=13 ∧ x.j=13 then 14 else
  if 9 ≤ x.j ∧ x.j≠11 then 14 else 13

theorem gate91_le (x:Shape) : gate91 x ≤ if 9 ≤ x.j ∧ x.j≠11 then 14 else 13:=by
  unfold gate91
  by_cases h : x.b=32 ∧ x.j=9
  · rw [ite_eq_left h]; rw [h.2]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=33 ∧ x.j=9
  · rw [ite_eq_left h]; rw [h.2]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=28 ∧ x.j=10
  · rw [ite_eq_left h]; rw [h.2]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=29 ∧ x.j=10
  · rw [ite_eq_left h]; rw [h.2]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=30 ∧ x.j=10
  · rw [ite_eq_left h]; rw [h.2]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=22 ∧ x.j=11
  · rw [ite_eq_left h]; rw [h.2]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=23 ∧ x.j=11
  · rw [ite_eq_left h]; rw [h.2]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=24 ∧ x.j=11
  · rw [ite_eq_left h]; rw [h.2]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=25 ∧ x.j=11
  · rw [ite_eq_left h]; rw [h.2]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=17 ∧ x.j=12
  · rw [ite_eq_left h]; rw [h.2]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=18 ∧ x.j=12
  · rw [ite_eq_left h]; rw [h.2]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=19 ∧ x.j=12
  · rw [ite_eq_left h]; rw [h.2]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=20 ∧ x.j=12
  · rw [ite_eq_left h]; rw [h.2]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=11 ∧ x.j=13
  · rw [ite_eq_left h]; rw [h.2]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=12 ∧ x.j=13
  · rw [ite_eq_left h]; rw [h.2]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=13 ∧ x.j=13
  · rw [ite_eq_left h]; rw [h.2]; decide
  rw [ite_eq_right h]

theorem gate91_min (x:Shape) : 4 ≤ gate91 x:=by
  unfold gate91
  by_cases h : x.b=32 ∧ x.j=9
  · rw [ite_eq_left h]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=33 ∧ x.j=9
  · rw [ite_eq_left h]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=28 ∧ x.j=10
  · rw [ite_eq_left h]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=29 ∧ x.j=10
  · rw [ite_eq_left h]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=30 ∧ x.j=10
  · rw [ite_eq_left h]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=22 ∧ x.j=11
  · rw [ite_eq_left h] <;> decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=23 ∧ x.j=11
  · rw [ite_eq_left h]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=24 ∧ x.j=11
  · rw [ite_eq_left h]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=25 ∧ x.j=11
  · rw [ite_eq_left h]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=17 ∧ x.j=12
  · rw [ite_eq_left h]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=18 ∧ x.j=12
  · rw [ite_eq_left h]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=19 ∧ x.j=12
  · rw [ite_eq_left h]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=20 ∧ x.j=12
  · rw [ite_eq_left h]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=11 ∧ x.j=13
  · rw [ite_eq_left h]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=12 ∧ x.j=13
  · rw [ite_eq_left h]; decide
  rw [ite_eq_right h]
  clear h
  by_cases h : x.b=13 ∧ x.j=13
  · rw [ite_eq_left h]; decide
  rw [ite_eq_right h]
  clear h
  split <;> decide

/-- Distinct early factors. Positive last degree supplies a transverse
direction for each principal prime. -/
structure Head (w:Word) where
  factors:Finset Jets
  irr: ∀ f ∈ factors,Irreducible f
  top: ∀ f ∈ factors,0 < (shape4 f).t ∧ (shape4 f).t < K1.p
  rel: ∀ f ∈ factors,∀ g ∈ factors,f ≠ g → IsRelPrime f g
  early:Early w (∏ f ∈ factors,f)
  selected: ∀ f ∈ factors,∀ r:ℕ,∀ W ∈ Part21.bank w (Part21.limit r),
    f ^ (r - gate91 (shape4 f)) ∣ Part21.generic W

def Head.product (H:Head w):Jets:= ∏ f ∈ H.factors,f

theorem Head.ne (H:Head w):H.product ≠ 0:=
  prod_ne_zero_iff.mpr (fun f hf => (H.irr f hf).ne_zero)

theorem prod_power_dvd (S:Finset Jets)
    (hcop: ∀ f ∈ S,∀ g ∈ S,f ≠ g → IsRelPrime f g)
    {r:ℕ} {W:Jets} (hd: ∀ f ∈ S,f ^ r ∣ W): (∏ f ∈ S,f)^r ∣ W:=by
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_of_isRelPrime
  · intro f hf g hg hne
    exact (hcop f hf g hg hne).pow
  · exact hd

private theorem principal_extract (f:Jets) (hf:Irreducible f)
    [(principal f).IsPrime] (r:ℕ) (W:Jets)
    (mem:MemSymbolicPower (principal f) r W):f ^ r ∣ W:=
  (mem_maxPow_span_irred_iff hf r W).mp mem

/-- Augment by the principal primes, use shift ten on the original
contact bank, and then remove the entire early power. -/
theorem divided_blocks (wt:Surface → ℕ) (hb: ∀ P ∈ T,Branch w P)
    (H:Head w) (hshape:InBox ⟨1,3,1⟩ (shape4 H.product))
    (ha: ∀ P ∈ T,H.product ∉ P) :
    ∃ R G:Jets,R ≠ 0 ∧ InBox (shape4 R) (Part41.residual (shape4 H.product) 382) ∧
      Part41.OnAll (data wt hb) 382 R ∧ G ≠ 0 ∧ InBox (shape4 G) ⟨166,66,20⟩ ∧
      ∀ P ∈ T,G ∈ P:=by
  let S:=T ∪ H.factors.image principal
  have hp (P:Surface) (hP:P ∈ S):P.IsPrime:=by
    rcases mem_union.mp hP with ht | hi
    · exact (hb P ht).prime
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hi
    exact principal_prime (H.irr f hf)
  have test (P:Surface) (hP:P ∈ S): @Testable P (hp P hP):=by
    letI:P.IsPrime:=hp P hP
    rcases mem_union.mp hP with ht | hi
    · exact (hb P ht).smooth.testable
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hi
    exact principal_test (H.irr f hf) (H.top f hf).1 (H.top f hf).2
  let D:=native S wt hp
  have input (i:ℕ) (W:Jets) (hW:W ∈ Part21.U w i) :
      W.support ⊆ jetColumns24000 ∧ Part41.OnAll D (i-14) W:=by
    refine ⟨Part21.support_spanAt (t:=Part21.limit i) hW,?_⟩
    intro P hP
    letI:P.IsPrime:=hp P hP
    rcases mem_union.mp hP with ht | hi
    · have hm:= (sym_iff (P:=P) (f:=W) (r:=i-3)).mpr
        ((hb P ht).retains.span (hb P ht).prime i hW)
      exact Ideal.pow_le_pow_right (by omega:i-14 ≤ i-3) hm
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hi
    have hdiv:f ∣ H.product:=dvd_prod_of_mem (fun x:Jets => x) hf
    exact (mem_maxPow_span_irred_iff (H.irr f hf) (i-14) W).mpr
      ((pow_dvd_pow_of_dvd hdiv _).trans (H.early.span i hW))
  have hs:=Part41.supply_from_rows D columns_card (Part21.U w) 14 input
    ⟨Part21.layers,source_mass w⟩
  obtain ⟨W,hn,hbox,hw⟩:=Part41.simultaneous_equation D columns_box columns_card
    (Or.inr ⟨rfl,rfl⟩) (mixed_losses (wt:=wt) S hp test) hs
  have hd:H.product ^ 382 ∣ W:=by
    refine prod_power_dvd H.factors H.rel ?_
    intro f hf
    have hP:principal f ∈ S:=mem_union_right _ (mem_image.mpr ⟨f,hf,rfl⟩)
    letI: (principal f).IsPrime:=hp _ hP
    exact principal_extract f (H.irr f hf) 382 W (hw (principal f) hP)
  have hkeep:Part41.OnAll (data wt hb) 382 W:=
    fun P hP => hw P (mem_union_left _ hP)
  obtain ⟨R,G,_,hr,hrb,hro,hg,hgb,hgi⟩:=
    Part41.divided_equation_and_block (data wt hb) (fun P hP => (hb P hP).height)
      hn hbox hkeep hshape hd ha
  exact ⟨R,G,hr,hrb,hro,hg,hgb,hgi⟩

end MixedOrders

end
end Koala6979.Join03

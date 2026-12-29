import ArkLib.Data.Polynomial.ClassicalWronskian
import ProximityPrize.SubmissionLower.SummitBanks7101
import ProximityPrize.SubmissionLower.SummitRect7101
import ProximityPrize.SubmissionLower.SummitFactor7101
set_option Elab.async false
set_option linter.all false

/- Use a regular label and the complement of its marks. For the simple
differential equation one clean evaluation together with the constant
coordinate determines the whole kernel, so two samples suffice. -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Koala7113.Pivot
open Module Polynomial Finset
open scoped Classical

variable {K V E : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E]
  {d : ℕ} {op : K → V →ₗ[K] E}

def Degree (d : ℕ) (op : K → V →ₗ[K] E) : Prop :=
  ∀ (v : V) (l : E →ₗ[K] K), ∃ p : K[X], p.natDegree ≤ d ∧ ∀ z, p.eval z = l (op z v)

theorem minor [FiniteDimensional K V] (hd : Degree d op) (U : Submodule K V) (y : K)
    (hy : Disjoint U (op y).ker) :
    ∃ P : K[X], P ≠ 0 ∧ P.natDegree ≤ finrank K V*d ∧
      ∀ z, P.eval z ≠ 0 → Disjoint U (op z).ker := by
  have hi : ((op y).comp U.subtype).ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    exact Subtype.ext (Submodule.disjoint_def.mp hy _ v.property hv)
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _ hi
  let f (z : K) := g.comp ((op z).comp U.subtype)
  let b := Module.finBasis K U
  let l (i : Fin (finrank K U)) :=
    (Finsupp.lapply i).comp (b.repr.toLinearMap.comp g)
  choose p hp he using fun i j => hd (U.subtype (b j)) (l i)
  let M := Matrix.of p
  have val (z : K) : M.det.eval z = LinearMap.det (f z) := by
    change evalRingHom z M.det = _
    rw [RingHom.map_det, ← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply]
    exact he i j z
  refine ⟨M.det,?_,?_,?_⟩
  · intro h
    have hz := val y
    rw [h,eval_zero,show f y = LinearMap.id from hg,LinearMap.det_id] at hz
    exact zero_ne_one hz
  · rw [Matrix.det_apply]
    apply natDegree_sum_le_of_forall_le
    intro σ _
    refine (natDegree_smul_le ..).trans ((natDegree_prod_le ..).trans ?_)
    refine (Finset.sum_le_sum (s:=univ) (fun i _ => hp (σ i) i)).trans ?_
    simpa using Nat.mul_le_mul_right d (Submodule.finrank_le U)
  · intro z h
    rw [val] at h
    have hk := (LinearMap.isUnit_iff_ker_eq_bot _).mp
      ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
    apply Submodule.disjoint_def.mpr
    intro v hv heq
    have vv : (⟨v,hv⟩ : U) ∈ (f z).ker := by
      change g (op z v) = 0
      rw [LinearMap.mem_ker.mp heq, map_zero]
    rw [hk,Submodule.mem_bot] at vv
    exact congrArg Subtype.val vv

theorem regular [FiniteDimensional K V] (hd : Degree d op) (W : Submodule K V)
    (y : K) {s : Finset K} (hs : finrank K V*d < s.card) :
    ∃ z ∈ s, finrank K ↥(W ⊓ (op z).ker) ≤ finrank K ↥(W ⊓ (op y).ker) := by
  let H := W ⊓ (op y).ker
  obtain ⟨D,hD⟩ := H.exists_isCompl
  let U := D ⊓ W
  have hsup : H ⊔ U = W := by
    rw [show U = D ⊓ W from rfl,← sup_inf_assoc_of_le D (show H ≤ W from inf_le_left),
      hD.sup_eq_top,top_inf_eq]
  have hdis : Disjoint U (op y).ker := by
    apply Submodule.disjoint_def.mpr
    exact fun v hv ho => Submodule.disjoint_def.mp hD.disjoint v ⟨hv.2,ho⟩ hv.1
  obtain ⟨P,hn,hp,h⟩ := minor hd U y hdis
  obtain ⟨z,hz,hnz⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (((Multiset.toFinset_card_le _).trans (card_roots' P)).trans_lt (hp.trans_lt hs))
  rw [Multiset.mem_toFinset,mem_roots hn] at hnz
  have h0 : Disjoint (W ⊓ (op z).ker) U := (h z hnz).symm.mono_left inf_le_right
  have h1 : Disjoint H U := hD.disjoint.mono_right inf_le_left
  have eq := H.finrank_sup_add_finrank_inf_eq U
  have eq' := (W ⊓ (op z).ker).finrank_sup_add_finrank_inf_eq U
  rw [hsup,h1.eq_bot,finrank_bot] at eq
  rw [h0.eq_bot,finrank_bot] at eq'
  have hm := Submodule.finrank_mono
    (show (W ⊓ (op z).ker) ⊔ U ≤ W from sup_le inf_le_left inf_le_right)
  exact ⟨z,hz,show finrank K ↥(W ⊓ (op z).ker) ≤ finrank K H by omega⟩

def limit (a b D : ℕ) : ℕ → ℕ
  | 0 => D
  | n+1 => max D (1 + (b * limit a b D n)/a)

theorem sample [FiniteDimensional K V] {I : Type} (hd : Degree d op)
    {Γ : Finset K} {a b D : ℕ} (ha : 0 < a) (hD : finrank K V*d ≤ D)
    (v : K → V) (miss : K → Finset I) (H : I → Submodule K V)
    (nonzero : ∀ z ∈ Γ, v z ≠ 0)
    (solve : ∀ z ∈ Γ, op z (v z) = 0)
    (small : ∀ z ∈ Γ, (miss z).card ≤ b)
    (avoid : ∀ z ∈ Γ, ∀ i ∈ miss z, v z ∉ H i)
    (overlap : ∀ z ∈ Γ, ∀ x ∈ Γ, x ≠ z → a ≤ ((miss z).filter fun i => v x ∈ H i).card)
    (n : ℕ) (W : Submodule K V) (y : K)
    (hy : finrank K ↥(W ⊓ (op y).ker) ≤ n) (s : Finset K) (hs : s ⊆ Γ)
    (ok : ∀ z ∈ s, v z ∈ W) :
    s.card ≤ limit a b D n := by
  induction n generalizing W s y with
  | zero =>
    by_contra! ht
    obtain ⟨z,hz,he⟩ := regular hd W y (s:=s) (hD.trans_lt ht)
    have eq := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (he.trans hy))
    have hm : v z ∈ W ⊓ (op z).ker := ⟨ok z hz, solve z (hs hz)⟩
    rw [eq,Submodule.mem_bot] at hm
    exact nonzero z (hs hz) hm
  | succ n ih =>
    rw [limit]
    by_cases ht : s.card ≤ D
    · exact ht.trans (le_max_left ..)
    obtain ⟨z,hz,he⟩ := regular hd W y (s:=s) (hD.trans_lt (not_le.mp ht))
    have count (i : I) (hi : i ∈ miss z) :
        ((s.erase z).filter fun x => v x ∈ H i).card ≤ limit a b D n := by
      have hl : (W ⊓ H i) ⊓ (op z).ker < W ⊓ (op z).ker := by
        refine lt_of_le_not_ge (inf_le_inf_right _ inf_le_left) ?_
        intro sub
        exact avoid z (hs hz) i hi
          (sub (show v z ∈ W ⊓ (op z).ker from ⟨ok z hz,solve z (hs hz)⟩)).1.2
      have hu := Submodule.finrank_lt_finrank_of_lt hl
      apply ih (W ⊓ H i) z (by omega)
      · exact (filter_subset _ _).trans ((erase_subset ..).trans hs)
      intro x hx
      have m := mem_filter.mp hx
      exact ⟨ok x (mem_of_mem_erase m.1),m.2⟩
    have total : (s.erase z).card*a ≤ b*limit a b D n := by
      calc
        _ = ∑ _x ∈ s.erase z, a := by simp
        _ ≤ ∑ x ∈ s.erase z, ∑ i ∈ miss z, if v x ∈ H i then 1 else 0 := by
          apply Finset.sum_le_sum
          intro x hx
          rw [Finset.sum_boole,Nat.cast_id]
          exact overlap z (hs hz) x (hs (mem_of_mem_erase hx)) (mem_erase.mp hx).1
        _ = ∑ i ∈ miss z, ((s.erase z).filter fun x => v x ∈ H i).card := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_boole,Nat.cast_id]
        _ ≤ ∑ _i ∈ miss z, limit a b D n := sum_le_sum count
        _ ≤ _ := by simpa using Nat.mul_le_mul_right (limit a b D n) (small z (hs hz))
    have bound := (Nat.le_div_iff_mul_le ha).mpr total
    rw [card_erase_of_mem hz] at bound
    exact le_max_of_le_right (by omega)

end Koala7113.Pivot
end

noncomputable section
namespace Lower6960.ShortOde
open Module Polynomial Finset Koala7113.Pivot
open scoped Classical
variable {F E I Γ : Type} [Field F] [Field E] [Algebra F E]
  (j : F[X] →ₐ[F] E) (A B C₀ : E[X]) (z₀ : F)
  (node word : I → F) (d : ℕ)

def pivotCap (n a d D : ℕ) := limit (a-d) (n-a) ((d+2)*D) 2

theorem pivot_count [Fintype I] (hj : Function.Injective j) (nodes : Function.Injective node)
    {p : ℕ} [CharP F p] (small : d < p) (slope : A.eval (algebraMap F E z₀) ≠ 0)
    {a D : ℕ} (da : d < a) (an : a ≤ Fintype.card I)
    (hA : A.natDegree ≤ D) (hB : B.natDegree ≤ D) (hC : C₀.natDegree ≤ D)
    (T : Finset Γ) (label : Γ → F) (linj : Function.Injective label)
    (P : Γ → F[X]) (pinj : Set.InjOn P T) (s : Γ → Finset I)
    (size : ∀ γ ∈ T, a ≤ (s γ).card) (val : ∀ γ ∈ T, ∀ k ∈ s γ, (P γ).eval (node k) = word k)
    (deg : ∀ γ ∈ T, (P γ).natDegree ≤ d)
    (ode : ∀ γ ∈ T, equation j A B C₀ (label γ) (P γ) 1 = 0) :
    T.card ≤ pivotCap (Fintype.card I) a d D := by
  classical
  rcases T.eq_empty_or_nonempty with rfl|hT
  · simp
  letI : Nonempty Γ := ⟨hT.choose⟩
  let V := ↥(degreeLT F (d+1)) × F
  let op (z : F) : V →ₗ[F] E :=
    (LinearMap.fst F E (F × F)).comp (system j A B C₀ d 0 0 0 0 z)
  have hd : Degree D op := by
    intro v l
    let g : F[X] := v.1
    let Q := C (j g.derivative) * A + C (j g) * B + C (algebraMap F E v.2) * C₀
    have bound : Q.natDegree ≤ D := natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans hA)
        ((natDegree_C_mul_le _ _).trans hB)) ((natDegree_C_mul_le _ _).trans hC)
    obtain ⟨R,hR,he⟩ := polynomial_entry l Q D bound
    refine ⟨R,hR,fun z => ?_⟩
    rw [he]
    congr 1
    change Q.eval _ = equation j A B C₀ z g v.2
    simp only [Q,equation,eval_add,eval_mul,eval_C]
    ring
  have hr : finrank F V = d+2 := by
    unfold V
    rw [finrank_prod, (degreeLTEquiv F (d+1)).finrank_eq, finrank_self, finrank_pi, Fintype.card_fin]
  have hexc : ∃ i, clean j A B C₀ z₀ node d i := by
    by_contra! hn
    have h := bad_count j A B C₀ z₀ node d hj nodes small slope univ (fun i _ => hn i)
    rw [card_univ] at h
    omega
  obtain ⟨i,hi⟩ := hexc
  let test (i : I) : V →ₗ[F] F :=
    (LinearMap.fst F F F).comp ((LinearMap.snd F E (F × F)).comp
      (system j A B C₀ d (node i) (word i) 0 0 z₀))
  have hk : finrank F ↥(op z₀).ker ≤ 2 := by
    let tag : V →ₗ[F] F := LinearMap.snd _ _ _
    let c : ↥(op z₀).ker →ₗ[F] F × F := ((test i).prod tag).comp (op z₀).ker.subtype
    have h : c.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      rintro ⟨⟨g,x⟩,ho⟩ hh
      change ((g : F[X]).eval (node i) - x*word i, x) = (0,0) at hh
      obtain ⟨hv,rfl⟩ := Prod.mk.inj hh
      rw [zero_mul, sub_zero] at hv
      have hg : (g : F[X]).natDegree ≤ d := by
        by_cases h : (g : F[X]) = 0
        · simp [h]
        exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp g.property))
      exact Subtype.ext (Prod.ext (Subtype.ext (hi g hg ho hv)) rfl)
    have eq := LinearMap.finrank_range_add_finrank_ker (K := F) (V := ↥(op z₀).ker) (V₂ := F × F) c
    rw [h, finrank_bot, add_zero] at eq
    have le := c.range.finrank_le
    rw [eq] at le
    simpa only [finrank_prod, finrank_self] using le
  let S := T.image label
  let f := Function.invFun label
  have hf (z : F) (hz : z ∈ S) : f z ∈ T ∧ label (f z) = z := by
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hz
    rw [show f (label γ) = γ from Function.leftInverse_invFun linj γ]
    exact ⟨hγ,rfl⟩
  let g (z : F) (hz : z ∈ S) : ↥(degreeLT F (d+1)) :=
    ⟨P (f z), mem_degreeLT.mpr (degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (deg _ (hf z hz).1))))⟩
  let v (z : F) : V := if hz : z ∈ S then (g z hz,1) else 0
  have vv (z : F) (hz : z ∈ S) : v z = (g z hz,1) := dif_pos hz
  let hit (z : F) := univ.filter fun i => (P (f z)).eval (node i) = word i
  have mass (z : F) (hz : z ∈ S) : a ≤ (hit z).card :=
    (size _ (hf z hz).1).trans (card_le_card (fun i hi =>
      mem_filter.mpr ⟨mem_univ _, val _ (hf z hz).1 i hi⟩))
  have good (z : F) (hz : z ∈ S) (i : I) : v z ∈ (test i).ker ↔ i ∈ hit z := by
    rw [vv z hz]
    change (P (f z)).eval (node i) - 1*word i = 0 ↔ _
    simp [hit,sub_eq_zero]
  rw [← card_image_of_injective T linj]
  refine sample (Γ := S) hd (Nat.sub_pos_of_lt da) (by rw [hr]) v
    (fun z => (hit z)ᶜ) (fun i => (test i).ker) ?_ ?_ ?_ ?_ ?_ 2 ⊤ z₀
    (by rw [top_inf_eq]; exact hk) S (Subset.refl _) (fun z _ => Submodule.mem_top)
  · intro z hz h
    rw [vv z hz] at h
    exact one_ne_zero (congrArg Prod.snd h)
  · intro z hz
    rw [vv z hz]
    have h := ode _ (hf z hz).1
    rw [(hf z hz).2] at h
    exact h
  · intro z hz
    rw [card_compl]
    exact Nat.sub_le_sub_left (mass z hz) _
  · exact fun z hz i hi h => mem_compl.mp hi ((good z hz i).mp h)
  · intro z hz x hx hne
    have ne : P (f x) ≠ P (f z) := by
      intro e
      apply hne
      rw [← (hf x hx).2, ← (hf z hz).2, pinj (hf x hx).1 (hf z hz).1 e]
    have hi : (hit x ∩ hit z).card ≤ d := by
      refine (root_count _ nodes.injOn (sub_ne_zero.mpr ne) ?_).trans
        ((natDegree_sub_le ..).trans (max_le (deg _ (hf x hx).1) (deg _ (hf z hz).1)))
      intro i h
      obtain ⟨ha,hb⟩ := mem_inter.mp h
      rw [eval_sub, (mem_filter.mp ha).2, (mem_filter.mp hb).2, sub_self]
    have eq : ((hit z)ᶜ.filter fun i => v x ∈ (test i).ker) = hit x \ hit z := by
      ext i
      simp only [mem_filter, mem_compl, good x hx, mem_sdiff, and_comm]
    rw [eq]
    have hmass := mass x hx
    have hc := card_sdiff_add_card_inter (hit x) (hit z)
    omega
end Lower6960.ShortOde
end

noncomputable section
namespace Lower6960.ShortOde
open Polynomial Finset K1 K1_14 K1_14_2_2_2_1
private theorem pivot_slope_form {G : Jet} (jg : jetDegree G ≤ 1) :
    G.coeff 1 = C ((G.coeff 1).coeff 0) := by
  apply eq_C_of_natDegree_eq_zero
  apply Nat.eq_zero_of_le_zero
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro r hr
  by_contra nz
  have h := (jetDegree_le _ _).mp jg 1 r nz
  omega
def pivotJetCap (a d u : ℕ) := max (u+p*u) (pivotCap 262144 a d (u+p*u))
theorem pivot_jet_count {a d u : ℕ} (da : d < a) (an : a ≤ 262144) (up : u < p)
    {w : I → K} {s : K → K[X]} {T : Finset K}
    (fam : RetainedShortening.Word a d w s T) (label : K → K) (inj : Function.Injective label)
    {G : Jet} (jg : jetDegree G ≤ 1) (ng : G.natDegree = 1) (sg : seedDegree G ≤ u)
    (zero : ∀ γ ∈ T, jetAt G (label γ) (s γ) = 0) :
    T.card ≤ pivotJetCap a d u := by
  classical
  let view (r i : ℕ) := frobeniusGraph p ((G.coeff r).coeff i)
  have width (r i : ℕ) : (view r i).natDegree ≤ u+p*u :=
    frobeniusGraph_degree p u u _ ((MvPolynomial.degreeOf_le_totalDegree _ 0).trans
      ((seedDegree_le _ _).mp sg r i)) ((MvPolynomial.degreeOf_le_totalDegree _ 1).trans
        ((seedDegree_le _ _).mp sg r i))
  have size : Fintype.card I = 262144 := Fintype.card_fin _
  by_cases exists_ref : ∃ z : K, (view 1 0).eval (algebraMap K FX z) ≠ 0
  · obtain ⟨z,hz⟩ := exists_ref
    choose! S sz hit using fam.hits
    have small : d < p := da.trans_le an |>.trans (by decide)
    have main := pivot_count embed (view 1 0) (view 0 1) (view 0 0) z node w d
      embed_injective ProximityPrize.Benchmark.IRSProfile.domain.injective small hz da
      (by rw [size];exact an) (width 1 0) (width 0 1) (width 0 0)
      T label inj s fam.distinct S sz hit fam.degree
      (fun γ h=>jet_equation jg ng (zero γ h))
    rw [size] at main
    exact main.trans (le_max_right _ _)
  · push Not at exists_ref
    have nz : (G.coeff 1).coeff 0 ≠ 0 := by
      intro h
      have eq : G.coeff 1 = 0 := (pivot_slope_form jg).trans (by rw [h,map_zero])
      have lead : G.leadingCoeff = 0 := by rw [leadingCoeff,ng,eq]
      simp [leadingCoeff_eq_zero.mp lead] at ng
    have good : view 1 0 ≠ 0 := frobeniusGraph_ne_zero p (by decide) _ nz
      ((MvPolynomial.degreeOf_le_totalDegree _ 0).trans_lt (((seedDegree_le _ _).mp sg 1 0).trans_lt up))
    have distinct : Function.Injective (fun γ => algebraMap K FX (label γ)) :=
      (algebraMap K FX).injective.comp inj
    exact (root_count T distinct.injOn good (fun _ _=>exists_ref _)).trans
      ((width 1 0).trans (le_max_left _ _))

theorem pivot_price : pivotJetCap 178324 142374 19 ≤ 41000000000000000 := by decide +kernel
end Lower6960.ShortOde
end
end
/- Adapted from eylonyogev’s 71.00 proof for the 178324 agreement threshold. -/
set_option linter.unusedSectionVars false
/- RangeRescue71 -/
section
/- Adapted from the earlier KoalaBear short-range proof. Use all of E for both pole blocks. -/
section Z6969Source2533
set_option autoImplicit true
namespace Research7000.FarSummitRetained
open Polynomial Finset
open K1 (I K p)
open K1_14 (Equation FX Seeds L atMark atX graphEval liftPoly seedEmbedding)
open KoalaRect (axisDegree axisDegree_le_iff)
open Lower6960
open FarSummitTerminal (witness)
open RetainedCompression (MarkedFiber integral_project specialize incl)
open CurvatureSquares (zView Ordinate)
open RetainedShortening (Word)
open Research6969.FarSummitFactorPrice (agreement wordDegree rate)
open scoped Polynomial Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000
abbrev cap : ℕ := 154000000000000000
def axisCap (e : ℕ) : ℕ := (witness e).order 1-1
private theorem budget (i : Fin 74) :
    (rate (max 3 i.val)+(2*i.val-1))*(p+1)*axisCap i.val+(max 3 i.val-1)*i.val≤cap ∧
      (2*i.val-1)*axisCap i.val<p := by
  fin_cases i <;> decide +kernel
private def determinant (f : Equation) : Seeds := f.resultant f.derivative f.natDegree (f.natDegree-1)
private theorem det_axis (f : Equation) (i : Fin 2) :
    (determinant f).degreeOf i≤(2*f.natDegree-1)*axisDegree f i := by
  have coeffs := (axisDegree_le_iff f i _).mp le_rfl
  have der (j : ℕ) : (f.derivative.coeff j).degreeOf i≤axisDegree f i := by
    rw [coeff_derivative]
    have eq : ((j:Seeds)+1)=MvPolynomial.C ((j:FX)+1) := by simp
    rw [eq]
    apply (MvPolynomial.degreeOf_mul_le ..).trans
    rw [MvPolynomial.degreeOf_C,Nat.add_zero]
    exact coeffs (j+1)
  exact (ThirdPole.resultant_axis f f.derivative _ _ _ _ i coeffs der).trans
    (by rw [←Nat.add_mul]; apply Nat.mul_le_mul_right; omega)
private theorem singular (f : Equation) (sep : (f.map (algebraMap Seeds K1_14_2.SeedField)).Separable)
    (T : Finset K) (label : K→K) (inj : Function.Injective label)
    (small : (2*f.natDegree-1)*axisDegree f 0<p) :
    (T.filter (fun γ=>graphEval (label γ) (determinant f)=0)).card≤
      (2*f.natDegree-1)*(axisDegree f 0+p*axisDegree f 1) := by
  classical
  let B:=T.filter (fun γ=>graphEval (label γ) (determinant f)=0)
  let coord (γ : K) := seedEmbedding (label γ)
  have eq : (B.image coord).card=B.card := card_image_of_injective _ (seedEmbedding.injective.comp inj)
  have nz : determinant f≠0 := resultant_derivative_ne_zero_of_separable_map_fractionField f sep
  have bound := K1_10.frobenius_coefficient_exception_count p _ _ (by decide) _ nz
    (det_axis f 0) small (det_axis f 1) (B.image coord) (by
      intro z hz
      obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hγ).2)
  rw [eq] at bound
  exact bound.trans_eq (by ring)
theorem count {w : I→K} {s : K→K[X]} {T : Finset K}
    (words : Word agreement wordDegree w s T) (label : K→K) (inj : Function.Injective label)
    (f : Equation) (pos : 0<f.natDegree) (small : f.natDegree<74)
    (sep : (f.map (algebraMap Seeds K1_14_2.SeedField)).Separable)
    (axis : ∀ j : Fin 2, axisDegree f j<(witness f.natDegree).order 1)
    (roots : ∀ γ∈T, atMark f (label γ) (s γ)=0) :
    T.card≤cap := by
  classical
  let e := f.natDegree
  let n := max 3 e
  let v := axisDegree f 0+p*axisDegree f 1
  have axis' (j : Fin 2) : axisDegree f j≤axisCap e := by
    have bound := axis j
    change axisDegree f j < (witness e).order 1 at bound
    change axisDegree f j≤(witness e).order 1-1
    omega
  obtain ⟨price, tame⟩ := budget ⟨e,small⟩
  change (rate n+(2*e-1))*(p+1)*axisCap e+(n-1)*e≤cap at price
  change (2*e-1)*axisCap e<p at tame
  have smallAxis := (Nat.mul_le_mul_left (2*e-1) (axis' 0)).trans_lt tame
  have fn : f≠0 := fun z=>by rw [z,natDegree_zero] at pos; omega
  have ep : 1≤2*e-1 := by dsimp only [e];omega
  have fp : axisDegree f 0<p := by
    have z := Nat.mul_le_mul_right (axisDegree f 0) ep
    rw [Nat.one_mul] at z
    exact z.trans_lt smallAxis
  obtain ⟨D,P,dn,pn,degree,seed,calls⟩ :=
    integral_project f fn fp ((axisDegree_le_iff f 0 _).mp le_rfl)
      ((axisDegree_le_iff f 1 _).mp le_rfl)
  let B := T.filter (fun γ=>graphEval (label γ) (determinant f)=0)
  let S := T\B
  have bad : B.card≤(2*e-1)*v := singular f sep T label inj smallAxis
  let z (γ : K) := algebraMap K L (label γ)
  have lift_inj : Function.Injective z := (algebraMap K L).injective.comp inj
  have dnon : incl D≠0 := (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) FX)).mpr dn
  have marks (γ : K) (mem : γ∈S) : MarkedFiber P (z γ) (liftPoly (s γ)) := by
    obtain ⟨tg,good⟩:=mem_sdiff.mp mem
    have safe : graphEval (label γ) (determinant f)≠0 :=
      fun eq=>good (mem_filter.mpr ⟨tg,eq⟩)
    have full := natDegree_map_eq_of_resultant_derivative_padded_ne_zero (graphEval (label γ)) f le_rfl safe
    have separable := separable_map_of_resultant_derivative_padded_ne_zero (graphEval (label γ)) f le_rfl pos safe
    have root : (f.map (graphEval (label γ))).eval (atX (s γ))=0 := by rw [eval_map]; exact roots γ tg
    have eq := calls (label γ)
    have smap : ((specialize P (z γ)).map incl).natDegree=(specialize P (z γ)).natDegree :=
      natDegree_map_eq_of_injective (IsFractionRing.injective (Polynomial L) FX) _
    refine ⟨?_,?_,?_⟩
    · rw [← smap,eq,natDegree_C_mul dnon,full,degree]
    · rw [eq]; exact separable.unit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr dnon))
    · apply (IsFractionRing.injective (Polynomial L) FX)
      rw [← Polynomial.eval_map_apply,eq,map_zero,eval_mul,eval_C]
      exact mul_eq_zero.mpr (Or.inr root)
  have sub : S⊆T := sdiff_subset
  have wordS : Word agreement wordDegree w s S :=
    ⟨words.distinct.mono sub,fun γ hγ=>words.degree γ (sub hγ),fun γ hγ=>words.hits γ (sub hγ)⟩
  have ord : P.natDegree≤n := degree.trans_le (le_max_right _ _)
  have nsmall : n<74 := max_lt (by decide) small
  have counted := Research6969.FarSummitFactorPrice.price wordS z lift_inj P pn n v (le_max_left _ _) nsmall ord seed marks
  have eq : S.card+B.card=T.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have axisSum : v≤(p+1)*axisCap e := by
    unfold v
    exact (Nat.add_le_add (axis' 0) (Nat.mul_le_mul_left p (axis' 1))).trans_eq (by ring)
  rw [←eq]
  calc
    _ ≤ rate n*v+(n-1)*e+(2*e-1)*v := Nat.add_le_add (by simpa only [degree] using counted) bad
    _ = (rate n+(2*e-1))*v+(n-1)*e := by rw [Nat.add_mul]; ring
    _ ≤ _ := (Nat.add_le_add_right (Nat.mul_le_mul_left _ axisSum) _).trans
      (by simpa only [Nat.mul_assoc] using price)
end
end Research7000.FarSummitRetained
end Z6969Source2533
section Z6969Source2534
set_option autoImplicit true
section Merged_R6960RescueGeometryTariffs
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Lower6960.FarSummitRescueGeometry
open Finset Polynomial ProximityPrize.Benchmark
open P1 (K I node p)
open K1_14 (Shape FX Seeds)
open K1_14_2 (ODE fixedAt RootSeedSection SeedField)
open K1_14_2_2 (ODECaps)
open K1_14_2_4 (taylorPower ordinateBound)
open P1_7_3 (persistentNodes hits_persistent section_bounds regular_chart persistent_taylor)
open P1_7_4 (ODEGuard)
open P1_7_4_3 (mix mix_eq cast_mixed short_cut)
open K1_13 (Geom Row extend embed)
open K1_13_5 (RegularAt)
open K1_13_5_3
open K1_14_2_5 (clear_equation factor_cover)
open K1_14_3_6 (power totalCap topCap)
open scoped Classical BigOperators
private abbrev agreement : ℕ := 178324
private abbrev blockLength : ℕ := 262144
abbrev endpointDegree : ℕ := 142374
structure FixedWord (w : I → K) (U : Finset K) (s : K → (Polynomial K)) (d : ℕ) : Prop where
  distinct : Set.InjOn s (U : Set K)
  degree : ∀ γ ∈ U, (s γ).natDegree ≤ d
  hits : ∀ γ ∈ U, ∃ B : Finset I, agreement ≤ B.card ∧ ∀ i ∈ B, (s γ).eval (node i) = w i
theorem persistent_card_le {w U s d} (hw : FixedWord w U s d) (hU : 1 < U.card) :
    (persistentNodes w U s).card ≤ d := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hU
  let P := s a - s b
  have hp : P ≠ 0 := sub_ne_zero.mpr fun eq => hab (hw.distinct ha hb eq)
  refine (FrobeniusLocator.Strata.root_nodes_card_le node IRSProfile.domain.injective P hp _ ?_).trans
    ((natDegree_sub_le _ _).trans (max_le (hw.degree a ha) (hw.degree b hb)))
  intro i hi
  change ((s a) - (s b)).eval (node i) = 0
  rw [Polynomial.eval_sub, hits_persistent ha hi, hits_persistent hb hi, sub_self]
theorem section_incidence {w U s d} (hw : FixedWord w U s d) (D : ℕ)
    (hsection : ∀ i : I, (∃ γ ∈ U, (s γ).eval (node i) ≠ w i) →
      (U.filter fun γ => (s γ).eval (node i) = w i).card ≤ D) :
    (agreement - (persistentNodes w U s).card) * U.card ≤
      (blockLength - (persistentNodes w U s).card) * D := by
  classical
  let sites := persistentNodes w U s
  let nodes : Finset I := univ \ sites
  let hits (γ : K) := nodes.filter fun i => (s γ).eval (node i) = w i
  let occ (i : I) := U.filter fun γ => (s γ).eval (node i) = w i
  have hhit (γ : K) (hγ : γ ∈ U) : agreement - sites.card ≤ (hits γ).card := by
    obtain ⟨B, hB, hvals⟩ := hw.hits γ hγ
    let good : Finset I := univ.filter fun i => (s γ).eval (node i) = w i
    have hgood : agreement ≤ good.card :=
      hB.trans (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, hvals i hi⟩)
    have hZG : sites ⊆ good := fun i hi => mem_filter.mpr ⟨mem_univ _, hits_persistent hγ hi⟩
    have heq : hits γ = good \ sites := by
      ext i
      simp only [hits, nodes, good, mem_filter, mem_sdiff, mem_univ, true_and]
      exact and_comm
    rw [heq, card_sdiff_of_subset hZG]
    exact Nat.sub_le_sub_right hgood _
  have hnodes : nodes.card = blockLength - sites.card := by
    rw [card_sdiff_of_subset (subset_univ sites), card_univ, IRSProfile.card_index]
  calc
    _ = ∑ γ ∈ U, (agreement - sites.card) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ γ ∈ U, (hits γ).card := sum_le_sum hhit
    _ = ∑ i ∈ nodes, (occ i).card := by simp only [hits, occ, card_filter]; rw [sum_comm]
    _ ≤ ∑ _i ∈ nodes, D := by
      apply sum_le_sum
      intro i hi
      apply hsection i
      by_contra! h
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    _ = _ := by rw [sum_const, smul_eq_mul, hnodes]
private def rho (s : ℕ) : ℚ :=
  ((blockLength - s : ℕ) : ℚ) / ((agreement - s : ℕ) : ℚ)
abbrev density : ℚ := (blockLength : ℚ) / agreement
private theorem weights {s d : ℕ} (hs : s ≤ d) (hd : d < agreement)
    (haux : rho d ≤ density * d) :
    rho s ≤ rho d ∧ rho s * (max 1 (d-s) : ℕ) ≤ density * d := by
  have hAN : agreement ≤ blockLength := by decide
  have hsA := hs.trans_lt hd
  have hdN := hd.le.trans hAN
  have hsN := hs.trans hdN
  have hAs : (0 : ℚ) < (agreement : ℚ) - s := sub_pos.mpr (by exact_mod_cast hsA)
  have hAd : (0 : ℚ) < (agreement : ℚ) - d := sub_pos.mpr (by exact_mod_cast hd)
  have hmain : rho s ≤ rho d := by
    unfold rho
    rw [Nat.cast_sub hsN, Nat.cast_sub hsA.le, Nat.cast_sub hdN, Nat.cast_sub hd.le]
    apply (div_le_div_iff₀ hAs hAd).mpr
    have h := mul_nonneg (sub_nonneg.mpr (show (s : ℚ) ≤ d by exact_mod_cast hs))
      (sub_nonneg.mpr (show (agreement : ℚ) ≤ blockLength by exact_mod_cast hAN))
    nlinarith only [h]
  refine ⟨hmain, ?_⟩
  by_cases heq : s = d
  · subst s
    simpa using haux
  have hpos : 1 ≤ d - s := by omega
  rw [max_eq_right hpos]
  have hden : (0 : ℚ) < (agreement : ℚ) := by exact_mod_cast (by decide : 0 < agreement)
  have hfrac : ((d-s : ℕ) : ℚ) / ((agreement-s : ℕ) : ℚ) ≤ (d : ℚ) / agreement := by
    rw [Nat.cast_sub hs, Nat.cast_sub hsA.le]
    apply (div_le_div_iff₀ hAs hden).mpr
    have h := mul_nonneg (Nat.cast_nonneg s : (0 : ℚ) ≤ s) hAd.le
    nlinarith only [h]
  calc
    _ = ((blockLength-s : ℕ) : ℚ) * (((d-s : ℕ) : ℚ) / ((agreement-s : ℕ) : ℚ)) := by
      unfold rho
      ring
    _ ≤ (blockLength : ℚ) * ((d : ℚ) / agreement) :=
      mul_le_mul (by exact_mod_cast Nat.sub_le blockLength s) hfrac (by positivity) (by positivity)
    _ = density * d := by ring
private theorem rho_at_endpoint {d : ℕ} (hl : 131071 ≤ d) (hh : d ≤ 142374) :
    rho d ≤ density * d := by
  have hdA : d < agreement := hh.trans_lt (by decide)
  have hdN : d ≤ blockLength := hh.trans (by decide)
  have hrho : rho d ≤ 17 := by
    unfold rho
    have hp : (0 : ℚ) < ((agreement - d : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hdA
    apply (div_le_iff₀ hp).mpr
    rw [Nat.cast_sub hdN, Nat.cast_sub hdA.le]
    change (262144 : ℚ) - d ≤ 17 * ((178324 : ℚ) - d)
    have hQ : (d : ℚ) ≤ 142374 := by exact_mod_cast hh
    linarith only [hQ]
  have hDensity : 1 ≤ density := by
    apply (le_div_iff₀ (show (0 : ℚ) < (agreement : ℚ) by positivity)).mpr
    rw [one_mul]
    exact_mod_cast (by decide : agreement ≤ blockLength)
  exact hrho.trans (calc
    (17 : ℚ) ≤ (d : ℚ) := by exact_mod_cast (show 17 ≤ d by omega)
    _ = 1 * (d : ℚ) := (one_mul _).symm
    _ ≤ density * d := mul_le_mul_of_nonneg_right hDensity (Nat.cast_nonneg _))
private theorem taylorPower_cast {g : ℕ} (hg : 0 < g) :
    (taylorPower g : ℚ) = 2 * (g : ℚ) - 1 := by
  unfold taylorPower
  rw [Nat.cast_sub (by omega)]
  push_cast
  rfl
private theorem regular_count {n g H d : ℕ} {U : Finset K} {s : K → Polynomial K} {w}
    (A : K1_14_2_4.RegularChart U s g H n) (hw : FixedWord w U s d)
    (hg : 0 < g) (hl : 131071 ≤ d) (hh : d ≤ 142374) :
    (U.card : ℚ) ≤ (2 * density * d * (taylorPower g : ℚ) + rho d) * H + 1 := by
  have hbound : 0 ≤ (2 * density * d * (taylorPower g : ℚ) + rho d) * (H : ℚ) := by
    unfold rho
    positivity
  by_cases hc : U.card ≤ 1
  · have h : (U.card : ℚ) ≤ 1 := by exact_mod_cast hc
    linarith only [h, hbound]
  let sites := persistentNodes w U s
  let t := max 1 (d-sites.card)
  have hd : d < agreement := hh.trans_lt (by decide)
  have hs : sites.card ≤ d := persistent_card_le hw (by omega)
  have ht : 0 < t := (by decide : 0 < 1).trans_le (le_max_left _ _)
  have htp : t < p := (max_le (by omega : 1 ≤ d) (Nat.sub_le _ _)).trans_lt
    (hh.trans_lt (by decide))
  have hdt : d ≤ sites.card + t := by
    have h := le_max_right 1 (d-sites.card)
    omega
  obtain ⟨C, hreconstruct⟩ := persistent_taylor sites w hdt htp hg A.equation A.equation_degree
  let D := taylorPower t * (g * H) + ordinateBound t g * H
  have hsection := section_bounds (w := w) A ht hw.distinct C fun γ hγ =>
    hreconstruct _ _ (hw.degree γ hγ) (fun _ hi => hits_persistent hγ hi) (A.root γ hγ) (A.simple γ hγ)
  have hinc : ((agreement - sites.card : ℕ) : ℚ) * U.card ≤ ((blockLength - sites.card : ℕ) : ℚ) * D := by
    exact_mod_cast section_incidence hw D hsection
  have hden : (0 : ℚ) < ((agreement - sites.card : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt (hs.trans_lt hd)
  have hcard : (U.card : ℚ) ≤ rho sites.card * (D : ℚ) := by
    rw [rho, div_mul_eq_mul_div]
    apply (le_div_iff₀ hden).mpr
    calc
      _ = ((agreement - sites.card : ℕ) : ℚ) * U.card := mul_comm _ _
      _ ≤ _ := hinc
  obtain ⟨hρ, hρt⟩ := weights hs hd (rho_at_endpoint hl hh)
  have hρb : rho sites.card * (taylorPower t : ℚ) ≤ 2 * density * d := by
    have hb : (taylorPower t : ℚ) ≤ 2 * (t : ℚ) := by
      exact_mod_cast (Nat.sub_le (2*t) 1 : taylorPower t ≤ 2*t)
    have hρ0 : 0 ≤ rho sites.card := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h := mul_le_mul_of_nonneg_left hb hρ0
    nlinarith only [h, hρt]
  have hsum : g + (g - 1) = taylorPower g := by unfold taylorPower; omega
  have hD : D = (taylorPower t * taylorPower g + 1) * H := by
    rw [← hsum]
    dsimp [D, ordinateBound]
    ring
  refine hcard.trans (le_add_of_le_of_nonneg ?_ zero_le_one)
  calc
    _ = (rho sites.card * (taylorPower t : ℚ) * (taylorPower g : ℚ) + rho sites.card) * H := by
      rw [hD]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right hρb (Nat.cast_nonneg _)) hρ) (Nat.cast_nonneg _)
theorem fixed_word {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (hi : M.E.natDegree≤11303) {T : Finset K} (hT : T⊆Γ) :
    FixedWord M.word T F.scalar endpointDegree where
  distinct := F.distinct.mono hT
  degree := by
    intro γ hγ
    rcases (F.mark γ (hT hγ)).scalar_degree with zero | bound
    · simp [zero]
    · change ((F.scalar γ).natDegree : ℤ)≤131071+M.overhead at bound
      unfold P1.ModelAt.overhead at bound
      change (F.scalar γ).natDegree≤142374
      omega
  hits := by
    intro γ hγ
    let A := F.mark γ (hT hγ)
    exact ⟨A.bad.support,A.bad.agreement,A.scalar_hits⟩
def curveUnit (g : ℕ) : ℚ :=
  (2*(g : ℚ)-1)*(1+2*density*endpointDegree)+rho endpointDegree
def CurveTariff {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ) : Prop :=
  ∀ T⊆Γ,∀ J g H,0<g → g≤80 →
    K1_14_2.SmallRootCurve J g H →
    Module.finrank SeedField (RootSeedSection J)<p →
    (∀ γ∈T,K1_14_2.OnRoot J (M.label γ) (F.scalar γ)) →
    (T.card : ℚ)≤curveUnit g*H+g
theorem curve_tariff {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (hi : M.E.natDegree≤11303) : CurveTariff F := by
  intro T hT J g H hg hgLimit hcurve _ hmarks
  obtain ⟨U,hU,hexc,n,⟨A⟩⟩ := regular_chart T M.label F.scalar J g H hg
    (hgLimit.trans_lt (by decide)) hcurve (label_injective M).injOn hmarks
  have hregular := regular_count A (fixed_word F hi (hU.trans hT)) hg (by decide) (by decide)
  have hgQ : (1 : ℚ)≤g := by exact_mod_cast hg
  have hexcQ : ((T \ U).card : ℚ)≤(taylorPower g : ℚ)*H := by exact_mod_cast hexc
  calc
    (T.card : ℚ) = ((T \ U).card : ℚ)+(U.card : ℚ) := by
      exact_mod_cast (card_sdiff_add_card_eq_card hU).symm
    _ ≤ (taylorPower g : ℚ)*H + ((2*density*endpointDegree*(taylorPower g : ℚ)+rho endpointDegree)*H+1) :=
      add_le_add hexcQ hregular
    _ ≤ (taylorPower g : ℚ)*H + ((2*density*endpointDegree*(taylorPower g : ℚ)+rho endpointDegree)*H+g) :=
      add_le_add le_rfl (add_le_add le_rfl hgQ)
    _ = curveUnit g*H+g := by rw [taylorPower_cast hg]; unfold curveUnit; ring
theorem section_bound {w : I → K} {T : Finset K} {s : K → (Polynomial K)} {d a v : ℕ}
    (hw : FixedWord w T s d) (f : Row 2) (hf : Irreducible f) (hfpos : 0 < f.degreeOf 1)
    (hreg : ∀ γ ∈ T, RegularAt 1 f (extend (s γ))) (ha : 0 < a) (hv : 0 < v)
    (i : I) (hmiss : ∃ γ ∈ T, (s γ).eval (node i) ≠ w i)
    (cut : MvPolynomial (Fin 2) CenterField)
    (hcut : cut ∈ MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1 a v)
    (heval : ∀ γ ∈ T, MvPolynomial.aeval (marked (extend (s γ))) cut = 0 ↔
      (s γ).eval (node i) = w i) :
    (T.filter fun γ => (s γ).eval (node i) = w i).card ≤
      MvPolynomial.cappedDegreeMixedVolume f.totalDegree (f.degreeOf 1) a v := by
  classical
  let x (γ : K) := marked (extend (s γ))
  have hx : Set.InjOn x (T : Set K) := fun _ ha _ hb heq =>
    hw.distinct ha hb (Polynomial.map_injective _ embed.injective (marked_injective heq))
  have hroot (γ : K) (hγ : γ ∈ T) : MvPolynomial.aeval (x γ) (plane f) = 0 := by
    dsimp only [x]
    rw [aeval_plane, (hreg γ hγ).1, map_zero]
  have hproper : cut ∉ Ideal.span {plane f} := by
    obtain ⟨η, hη, hbad⟩ := hmiss
    intro hmem
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    exact hbad ((heval η hη).mp (by rw [hq, map_mul, hroot η hη, zero_mul]))
  let hits := T.filter fun γ => (s γ).eval (node i) = w i
  have hplane : plane f ∈ MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1
      f.totalDegree (f.degreeOf 1) := by
    intro m hm
    have hm' := MvPolynomial.support_map_subset toCenter f hm
    exact ⟨MvPolynomial.le_totalDegree hm', MvPolynomial.monomial_le_degreeOf 1 hm'⟩
  have hc := capped_cut_card ha hv (plane_ne_zero hf.ne_zero) (plane_prime hf hfpos)
    hplane hcut hproper (hits.image x) (by
      intro z hz
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hγT, hγi⟩ := Finset.mem_filter.mp hγ
      exact ⟨hroot γ hγT, (heval γ hγT).mpr hγi⟩)
  rwa [Finset.card_image_of_injOn (hx.mono (Finset.filter_subset _ _))] at hc
theorem fixed_bound {w T s d B J} (hw : FixedWord w T s d) (guard : ODEGuard B J)
    (G : ODE) (hG : ODECaps G B J) (hroot : ∀ γ ∈ T, fixedAt G (s γ) = 0)
    (a v : ℚ) (hv : 0 ≤ v) (hva : v ≤ a)
    (count : ∀ U ⊆ T, ∀ f : Row 2, Irreducible f → 0 < f.degreeOf 1 →
      f.totalDegree ≤ B → f.degreeOf 1 ≤ J →
      (∀ γ ∈ U, RegularAt 1 f (extend (s γ))) →
      (U.card : ℚ) ≤ mix f.totalDegree (f.degreeOf 1) a v + 1) :
    (T.card : ℚ) ≤ mix B J a v + (B^2 : ℕ) := by
  classical
  obtain ⟨q, hq, hb, hj, hsolve⟩ := clear_equation G hG.1 hG.2.1 hG.2.2
  obtain ⟨A, R, hA, hAb, hAj, hR, hRd, hcover⟩ :=
    factor_cover q hq guard.bmin guard.small hb hj
  let ordinary := T.filter fun γ => R.eval (extend (s γ)) = 0
  let reg (g : Row 2) := T.filter fun γ => RegularAt 1 g (extend (s γ))
  have hord : ordinary.card ≤ B * (B - 1) := by
    let v (γ : K) := extend (s γ)
    have hinj : Set.InjOn v (ordinary : Set K) := fun _ ha _ hb he =>
      hw.distinct (Finset.filter_subset _ _ ha) (Finset.filter_subset _ _ hb)
        (Polynomial.map_injective embed embed.injective he)
    have hcard : (ordinary.image v).card ≤ R.natDegree := by
      apply Polynomial.card_le_degree_of_subset_roots
      intro z hz
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
      exact (Polynomial.mem_roots hR).mpr (Finset.mem_filter.mp hγ).2
    rw [Finset.card_image_of_injOn hinj] at hcard
    exact hcard.trans hRd
  have htotal : T.card ≤ ordinary.card + ∑ g ∈ A, (reg g).card := by
    have hsub : T ⊆ ordinary ∪ A.biUnion reg := by
      intro γ hγ
      rcases hcover _ (hsolve _ (hroot γ hγ)) with hr | ⟨g, ha, hr⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hr⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨g, ha, Finset.mem_filter.mpr ⟨hγ, hr⟩⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hnum : A.card ≤ B := by
    calc
      A.card = ∑ _ ∈ A, 1 := by simp
      _ ≤ ∑ g ∈ A, g.totalDegree := Finset.sum_le_sum fun g hg =>
        (hA g hg).2.trans_le (g.degreeOf_le_totalDegree 1)
      _ ≤ B := hAb
  have hlocal (f : Row 2) (hf : f ∈ A) :
      ((reg f).card : ℚ) ≤ mix f.totalDegree (f.degreeOf 1) a v + 1 :=
    count (reg f) (Finset.filter_subset _ _) f (hA f hf).1 (hA f hf).2
      ((Finset.single_le_sum (fun g _ => Nat.zero_le g.totalDegree) hf).trans hAb)
      ((Finset.single_le_sum (fun g _ => Nat.zero_le (g.degreeOf 1)) hf).trans hAj)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have hreg : (∑ g ∈ A, ((reg g).card : ℚ)) ≤ mix B J a v + B := by
    refine (Finset.sum_le_sum hlocal).trans ?_
    simp only [mix_eq (MvPolynomial.degreeOf_le_totalDegree _ _), mix_eq guard.jb,
      Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hbt : (∑ g ∈ A, (g.totalDegree : ℚ)) ≤ B := by exact_mod_cast hAb
    have hjt : (∑ g ∈ A, (g.degreeOf 1 : ℚ)) ≤ J := by exact_mod_cast hAj
    have hnr : (A.card : ℚ) ≤ B := by exact_mod_cast hnum
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hbt hv)
      (mul_le_mul_of_nonneg_right hjt (sub_nonneg.mpr hva))) hnr
  have hbox : B * (B-1) + B = B^2 := by
    calc
      _ = B * ((B-1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = _ := by rw [Nat.sub_add_cancel ((by decide : 1 ≤ 2).trans guard.bmin), pow_two]
  have hs : (T.card : ℚ) ≤ ordinary.card + ∑ g ∈ A, ((reg g).card : ℚ) := by exact_mod_cast htotal
  have ho : (ordinary.card : ℚ) ≤ (B * (B-1) : ℕ) := by exact_mod_cast hord
  have hboxQ : (↑(B * (B-1) : ℕ) : ℚ) + B = (B^2 : ℕ) := by exact_mod_cast hbox
  linarith only [hs,ho,hreg,hboxQ]
private theorem word_subset {w T s d} (hw : FixedWord w T s d) {U : Finset K}
    (hU : U ⊆ T) : FixedWord w U s d :=
  ⟨hw.distinct.mono hU, fun γ hγ => hw.degree γ (hU hγ), fun γ hγ => hw.hits γ (hU hγ)⟩
def siteRatio (m : ℕ) : ℚ :=
  ((blockLength - m : ℕ) : ℚ) / ((agreement - m : ℕ) : ℚ)
def persistentTotal (d B : ℕ) : ℚ := siteRatio d + 2 * density * d * (B-1 : ℕ)
def persistentTop (d B J : ℕ) : ℚ :=
  min (persistentTotal d B) (density * d * (2*J-1 : ℕ))
private theorem persistentTotal_nonneg (d B : ℕ) : 0 ≤ persistentTotal d B := by
  unfold persistentTotal siteRatio
  positivity
private theorem caps_weighted {d m B J : ℕ} (hl : 131071 ≤ d) (hh : d ≤ 142374)
    (hm : m ≤ d) (hJ : 0 < J) :
    let t := max 1 (d-m)
    siteRatio m * totalCap t B ≤ persistentTotal d B ∧
      siteRatio m * topCap t B J ≤ persistentTop d B J := by
  let t := max 1 (d-m)
  have hd : d < agreement := hh.trans_lt (by decide)
  obtain ⟨hMu, hLambda⟩ := weights hm hd (rho_at_endpoint hl hh)
  change siteRatio m ≤ siteRatio d at hMu
  change siteRatio m * t ≤ density * d at hLambda
  have hRatio : 0 ≤ siteRatio m := by unfold siteRatio; positivity
  have hp : (power t : ℚ) ≤ 2 * (t : ℚ) := by
    exact_mod_cast (Nat.sub_le (2 * t) 3)
  have hpow : siteRatio m * power t ≤ 2 * (density * d) := by
    have h := mul_le_mul_of_nonneg_left hp hRatio
    linarith only [h,hLambda]
  have htot : siteRatio m * totalCap t B ≤ persistentTotal d B := by
    unfold totalCap persistentTotal
    push_cast
    rw [mul_add, mul_one, ← mul_assoc, show 2 * density * (d : ℚ) = 2 * (density * d) from
      mul_assoc _ _ _]
    exact add_le_add hMu (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _))
  refine ⟨htot, ?_⟩
  unfold persistentTop
  apply le_min
  · exact (mul_le_mul_of_nonneg_left (by exact_mod_cast
      (show topCap t B J ≤ totalCap t B from min_le_left _ _)) hRatio).trans htot
  · have hcap : topCap t B J ≤ t * (2*J-1) := by
      apply (min_le_right _ _).trans
      rw [show 2*J-1 = 2*(J-1)+1 by omega, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_right ((Nat.mul_le_mul_right _ (Nat.sub_le (2*t) 3)).trans_eq (by ring)) _
    calc
      _ ≤ siteRatio m * ((t * (2*J-1) : ℕ) : ℚ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcap) hRatio
      _ = (siteRatio m * t) * (2*J-1 : ℕ) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hLambda (Nat.cast_nonneg _)
private theorem persistent_regular {w T s d B J} (hw : FixedWord w T s d)
    (hl : 131071 ≤ d) (hh : d ≤ 142374) (hJ : 0 < J)
    (f : Row 2) (hf : Irreducible f) (hfpos : 0 < f.degreeOf 1)
    (hb : f.totalDegree ≤ B) (hj : f.degreeOf 1 ≤ J)
    (hreg : ∀ γ ∈ T, RegularAt 1 f (extend (s γ))) :
    (T.card : ℚ) ≤
      mix f.totalDegree (f.degreeOf 1) (persistentTotal d B) (persistentTop d B J) + 1 := by
  have hpos : 0 ≤ mix f.totalDegree (f.degreeOf 1) (persistentTotal d B) (persistentTop d B J) := by
    have ha : 0 ≤ persistentTotal d B := persistentTotal_nonneg d B
    have hv : 0 ≤ persistentTop d B J := le_min ha (by positivity)
    unfold mix
    positivity
  by_cases hsmall : T.card ≤ 1
  · exact (show (T.card : ℚ) ≤ 1 from by exact_mod_cast hsmall).trans (by linarith only [hpos])
  let sites := persistentNodes w T s
  let t := max 1 (d-sites.card)
  have hs : sites.card ≤ d := persistent_card_le hw (by omega)
  have ht : t ≤ d := max_le (by omega) (Nat.sub_le _ _)
  have htpos : 0 < t := (Nat.le_max_left _ _)
  have hsum : d ≤ sites.card + t := by
    have h := Nat.le_max_right 1 (d-sites.card)
    omega
  have hd : d < agreement := hh.trans_lt (by decide)
  have hdp := hd.trans (by decide : agreement < p)
  have ha : 0 < totalCap t B := by simp [totalCap]
  have hv : 0 < topCap t B J := lt_min ha ((Nat.le_add_left _ _).trans' htpos)
  let D := MvPolynomial.cappedDegreeMixedVolume f.totalDegree (f.degreeOf 1) (totalCap t B) (topCap t B J)
  have hcount := section_incidence hw D (fun i hi => by
    obtain ⟨cut, hc, he⟩ := short_cut f hdp ht hJ hb hj sites hsum w i
    exact section_bound hw f hf hfpos hreg ha hv i hi cut hc
      (fun γ hγ => he _ (hw.degree γ hγ) (hreg γ hγ) (fun _ hj => hits_persistent hγ hj)))
  have hgap : (0 : ℚ) < ((agreement-sites.card : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt (hs.trans_lt hd)
  have hratio : (T.card : ℚ) ≤ siteRatio sites.card * D := by
    unfold siteRatio
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hgap).mpr
    rw [mul_comm (T.card : ℚ)]
    exact_mod_cast hcount
  have hvle : topCap t B J ≤ totalCap t B := min_le_left _ _
  dsimp only [D] at hratio
  rw [cast_mixed (f.degreeOf_le_totalDegree 1) hvle] at hratio
  obtain ⟨hcapA, hcapV⟩ := caps_weighted (B := B) hl hh hs hJ
  refine hratio.trans ?_
  unfold mix
  calc
    _ = (↑(f.totalDegree - f.degreeOf 1 : ℕ) : ℚ) * (siteRatio sites.card * topCap t B J) +
        f.degreeOf 1 * (siteRatio sites.card * totalCap t B) := by ring
    _ ≤ (↑(f.totalDegree - f.degreeOf 1 : ℕ) : ℚ) * persistentTop d B J +
        f.degreeOf 1 * persistentTotal d B :=
      add_le_add (mul_le_mul_of_nonneg_left hcapV (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left hcapA (Nat.cast_nonneg _))
    _ ≤ _ := le_add_of_nonneg_right (by decide)
def fixedFee (B J : ℕ) : ℕ :=
  (mix B J (persistentTotal endpointDegree B) (persistentTop endpointDegree B J)).ceil.toNat+B^2
theorem fixed_count {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (hi : M.E.natDegree≤11303) {B J : ℕ} (guard : ODEGuard B J)
    (G : ODE) (caps : ODECaps G B J) {T : Finset K} (hT : T⊆Γ)
    (roots : ∀ γ∈T,fixedAt G (F.scalar γ)=0) :
    T.card≤fixedFee B J := by
  have hw := fixed_word F hi hT
  let a := persistentTotal endpointDegree B
  let v := persistentTop endpointDegree B J
  have ha : 0≤a := persistentTotal_nonneg _ _
  have hv : 0≤v := le_min ha (by positivity)
  have h := fixed_bound hw guard G caps roots a v hv (min_le_left _ _)
    (fun U hU=>persistent_regular (word_subset hw hU) (by decide) (by decide) guard.jpos)
  let r := mix B J a v
  have hceil : r≤(r.ceil.toNat : ℕ) := by
    have hs : (r.ceil : ℚ)≤(r.ceil.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat r.ceil
    exact Rat.le_ceil.trans hs
  change T.card≤r.ceil.toNat+B^2
  have bound : (T.card : ℚ)≤(r.ceil.toNat : ℚ)+(B^2 : ℕ) :=
    h.trans (add_le_add hceil le_rfl)
  exact_mod_cast bound
end Lower6960.FarSummitRescueGeometry
end
end Merged_R6960RescueGeometryTariffs
section Merged_R6960RescueGeometryRates
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Lower6960.FarSummitRescueGeometry
open Finset Polynomial
open K1 (K p)
open K1_14 (Seeds graphEval)
open K1_14_2 (Ambient OnJet SeedField RootSeedSection)
open K1_14_2_2 (CutCover CurveGeometry)
open K1_14_2_3 (SeedSlice seedImage rootImage constantCoefficients DefinedOverConstants seedLength yLength)
open K1_14_2_3 (on_root on_seed moving_graph_count seed_graph_count equal_image_degree union_card_le)
open scoped Classical BigOperators
structure RateOK (a h : ℚ) : Prop where
  degree : ((p+1 : ℕ) : ℚ)/81≤a
  height : 0≤h
  interpolation : ∀ g : ℕ,0<g → g≤80 →
    max 0 (1-a*g/((p+1 : ℕ) : ℚ))*curveUnit g≤h
def curveMarks {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ) (C : CutCover) : Finset K :=
  C.curves.biUnion (fun J=>Γ.filter (OnMark F J))
theorem mem_curveMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {C : CutCover} {J : Ideal Ambient} {γ : K} (mark : γ∈Γ)
    (curve : J∈C.curves) (on : OnMark F J γ) : γ∈curveMarks F C :=
  mem_biUnion.mpr ⟨J,curve,mem_filter.mpr ⟨mark,on⟩⟩
private theorem projected_curve : K1_14_2_3.c2 :=
  K1_14_2_3_2.of_children K1_14_2_3_2_1.proof K1_14_2_3_2_2.proof
private theorem seed_slice {I : Ideal Ambient} (h : CurveGeometry I) : SeedSlice I :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
private theorem mark_graph {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {I : Ideal Ambient} {C : Seeds} (hC : seedImage I = Ideal.span {C}) :
    ∀ z ∈ (Γ.filter (OnMark F I)).image M.label, graphEval z C = 0 := by
  intro z hz
  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
  apply on_seed (Finset.mem_filter.mp hγ).2
  rw [hC]
  exact Ideal.mem_span_singleton_self C
private theorem translated_card {u del} (M : Model u del) (T : Finset K) :
    (T.image M.label).card = T.card :=
  Finset.card_image_of_injective _ (fun _ _ hab => sub_left_inj.mp hab)
private theorem direct_count {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {I : Ideal Ambient} {C : Seeds} (hC : C ≠ 0) (hI : seedImage I = Ideal.span {C})
    (hp : C.totalDegree < p) :
    (Γ.filter (OnMark F I)).card ≤ (p+1)*C.totalDegree := by
  have h := seed_graph_count C hC hp ((Γ.filter (OnMark F I)).image M.label) (mark_graph F hI)
  rwa [translated_card] at h
private theorem interpolate (g : ℕ) (a h d H T : ℚ) (hg : 0 < g)
    (hH : 0 ≤ H) (hd : 0 ≤ d) (hu : RateOK a h)
    (direct : T ≤ ((p+1 : ℕ) : ℚ)*d)
    (tariff : g ≤ 80 → T ≤ curveUnit g * H + g) :
    T ≤ a*(d*g) + h*H + g := by
  let q : ℚ := (p+1 : ℕ)
  have hq : 0 < q := Nat.cast_pos.mpr (Nat.succ_pos p)
  have ha : 0 ≤ a := (show 0 ≤ q/81 by positivity).trans hu.degree
  by_cases large : q ≤ a*g
  · calc
      T ≤ q*d := direct
      _ ≤ (a*g)*d := mul_le_mul_of_nonneg_right large hd
      _ = a*(d*g) := by ring
      _ ≤ _ := by
        have hn := mul_nonneg hu.height hH
        have hgq : (0 : ℚ) ≤ g := Nat.cast_nonneg _
        linarith
  · have hgsmall : g ≤ 80 := by
      by_contra! h
      have hgQ : (81 : ℚ) ≤ g := by exact_mod_cast Nat.succ_le_of_lt h
      have he : q/81*81 = q := by ring
      apply large
      rw [← he]
      exact mul_le_mul hu.degree hgQ (by norm_num) ha
    let θ := a*g/q
    have hθ : 0 ≤ θ := div_nonneg (mul_nonneg ha (Nat.cast_nonneg _)) hq.le
    have hc : 0 ≤ 1-θ := sub_nonneg.mpr ((div_le_iff₀ hq).mpr (by simpa using (le_of_lt (lt_of_not_ge large))))
    have hh : (1-θ)*curveUnit g ≤ h := by
      have hf := hu.interpolation g hg hgsmall
      rw [max_eq_right hc] at hf
      exact hf
    calc
      T = θ*T+(1-θ)*T := by ring
      _ ≤ θ*(q*d)+(1-θ)*(curveUnit g*H+g) :=
        add_le_add (mul_le_mul_of_nonneg_left direct hθ)
          (mul_le_mul_of_nonneg_left (tariff hgsmall) hc)
      _ = a*(d*g)+((1-θ)*curveUnit g)*H+(1-θ)*g := by
        dsimp only [θ]
        field_simp [hq.ne']; ring
      _ ≤ _ := by
        have hlast : (1-θ)*(g : ℚ) ≤ g := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (sub_le_self 1 hθ) (Nat.cast_nonneg (α := ℚ) g)
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh hH)) hlast
private theorem rated_component {u del} {M : Model u del} {Γ} (F : Family M Γ)
    (tariff : CurveTariff F) {a h globalCap localCap : ℚ} (hu : RateOK a h)
    (hmin : min globalCap localCap ≤ a) {I : Ideal Ambient} (geom : CurveGeometry I)
    (hglobal : (seedLength I : ℚ) ≤ globalCap) (hlocal : (seedLength I : ℚ) ≤ localCap)
    (hp : seedLength I < p) :
    ((Γ.filter (OnMark F I)).card : ℚ) ≤
      a*(seedLength I : ℚ)+h*(yLength I : ℚ)+seedLength I := by
  let T := Γ.filter (OnMark F I)
  let D := seedLength I
  let H := yLength I
  have hD : (0 : ℚ) ≤ D := Nat.cast_nonneg _
  have hH : (0 : ℚ) ≤ H := Nat.cast_nonneg _
  have ha : 0 ≤ a := (show (0 : ℚ) ≤ ((p+1 : ℕ) : ℚ)/81 by positivity).trans hu.degree
  obtain ⟨f, hf, he, hpos, hd⟩ := K1_14_2_3_1.proof I (seed_slice geom)
  have hdq : (f.totalDegree : ℚ) ≤ D := by exact_mod_cast hd
  by_cases hconst : DefinedOverConstants (seedImage I)
  · obtain ⟨Q, hQ, heQ⟩ := hconst
    have hdeg : f.totalDegree = Q.totalDegree := equal_image_degree f hf.ne_zero Q (he.symm.trans heQ)
    obtain ⟨g, hg, hroot, hgD⟩ := projected_curve I Q (seed_slice geom) geom.2.2.2.2 hQ heQ
    have hgcap : g ≤ D := (Nat.le_mul_of_pos_left g (hdeg ▸ hpos)).trans hgD
    have hp' : Module.finrank SeedField (RootSeedSection (rootImage I)) < p := by
      obtain ⟨_, Q', hQ', hQ'proj, _, hlen, _, _⟩ := hroot
      have heQ' : seedImage I = Ideal.span {MvPolynomial.map constantCoefficients Q'} := hQ'proj
      have hdeg' := equal_image_degree f hf.ne_zero Q' (he.symm.trans heQ')
      rw [hlen, ← hdeg', hdeg]
      exact hgD.trans_lt hp
    have hdir : (T.card : ℚ) ≤ ((p+1 : ℕ) : ℚ)*(Q.totalDegree : ℚ) := by
      have hcount := direct_count F hf.ne_zero he (hd.trans_lt hp)
      rw [hdeg] at hcount
      exact_mod_cast hcount
    have htar (hgi : g ≤ 80) : (T.card : ℚ) ≤ curveUnit g * H + g :=
      tariff T (Finset.filter_subset _ _) (rootImage I) g H hg hgi hroot hp'
        (fun _ hz => on_root (Finset.mem_filter.mp hz).2)
    have hfirst := interpolate g a h Q.totalDegree H T.card hg hH
      (Nat.cast_nonneg _) hu hdir htar
    have hgDq : (Q.totalDegree : ℚ)*g ≤ D := by exact_mod_cast hgD
    have hgcapq : (g : ℚ) ≤ D := by exact_mod_cast hgcap
    exact hfirst.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hgDq ha) le_rfl)
      hgcapq)
  · have hmov := moving_graph_count p f hf (he ▸ hconst)
      (T.image M.label) (mark_graph F he)
    rw [translated_card] at hmov
    have hcard : (T.card : ℚ) ≤ (f.totalDegree : ℚ)^2 := by exact_mod_cast hmov
    have hd0 : (0 : ℚ) ≤ f.totalDegree := Nat.cast_nonneg _
    have har : (f.totalDegree : ℚ) ≤ a :=
      (le_min (hdq.trans hglobal) (hdq.trans hlocal)).trans hmin
    calc
      _ ≤ (f.totalDegree : ℚ)^2 := hcard
      _ ≤ a*D := by rw [pow_two]; exact mul_le_mul har hdq hd0 ha
      _ ≤ _ := by
        have hn := mul_nonneg hu.height hH
        linarith
theorem rated_curve_count {u del} {M : Model u del} {Γ}
    (F : Family M Γ) (tariff : CurveTariff F)
    {a h globalCap : ℚ} (hu : RateOK a h) (C : CutCover)
    (hglobal : (C.cost 0 : ℚ) ≤ globalCap)
    (hdegree : min globalCap (C.cost 0 : ℚ) ≤ a) (hp : C.cost 0 < p) :
    ((curveMarks F C).card : ℚ) ≤ a*(C.cost 0 : ℚ)+h*(C.cost 1 : ℚ)+C.cost 0 := by
  have hsum : ∑ I ∈ C.curves, seedLength I = C.cost 0 := rfl
  have hsumH : ∑ I ∈ C.curves, yLength I = C.cost 1 := rfl
  have hcount (I : Ideal Ambient) (hI : I ∈ C.curves) :
      ((Γ.filter (OnMark F I)).card : ℚ) ≤
        a*(seedLength I : ℚ)+h*(yLength I : ℚ)+seedLength I := by
    have hn : seedLength I ≤ C.cost 0 := hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hI
    have hq : (seedLength I : ℚ) ≤ (C.cost 0 : ℚ) := by exact_mod_cast hn
    exact rated_component F tariff hu hdegree (C.geometric I hI) (hq.trans hglobal) hq (hn.trans_lt hp)
  calc
    _ ≤ ∑ I ∈ C.curves, ((Γ.filter (OnMark F I)).card : ℚ) := union_card_le _ _
    _ ≤ ∑ I ∈ C.curves, (a*(seedLength I : ℚ)+h*(yLength I : ℚ)+seedLength I) :=
      Finset.sum_le_sum hcount
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, hsum, hsumH]
end Lower6960.FarSummitRescueGeometry
end
end Merged_R6960RescueGeometryRates
end Z6969Source2534
section Z7000FarGeo0
set_option autoImplicit true
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
namespace Lower6960.FarSummitRescueGeometry
open Finset
open K1 (p)
open P1_7_4 (Mass dotQ weightedBill)
open scoped Classical BigOperators
def degreeRates : List (List ℕ) :=
  [[86967573, 85874933, 75835430, 86604738, 93487988, 99823668, 40261069, 39958295, 56030396, 55337786, 105041654, 170456376, 99016697, 115173257, 128387595, 115173257, 152037587], [94698021, 96459448, 82762883, 94698021, 93857839, 103936848, 41953415, 37166232, 50904493, 51504245, 93926109, 154330624, 115173257, 135587029, 150708626, 118956263, 170456376], [69138485, 68052075, 63949645, 61759589, 58375502, 58375502, 52610022, 42473728, 65656972, 80403986, 89721957, 76246004, 133679236, 116327109, 103537126, 128423899, 162169553], [60028961, 59864688, 61254222, 61345900, 58375502, 62805786, 58375502, 58350051, 57508443, 69859204, 70072466, 76812623, 202924226, 170456376, 202924226, 146945168, 192954028]]
def heightRates : List (List ℕ) :=
  [[4912067, 4981831, 5670409, 4935234, 4558516, 4260294, 10866819, 10951938, 7749613, 7845349, 4032392, 2394358, 4296916, 3654210, 3257014, 3654210, 2723643], [4492905, 4412968, 5180531, 4492905, 4538461, 4073631, 10419279, 11790293, 8551833, 8450385, 4534760, 2682649, 3654210, 3082451, 2747402, 3540501, 2394358], [6239336, 6345199, 6765517, 7006889, 7425732, 7425732, 8263343, 10289322, 6578584, 5331144, 4762718, 5639919, 3127427, 3619528, 4091771, 3255922, 2542507], [7221086, 7241418, 7069438, 7058091, 7425732, 6891585, 7425732, 7429247, 7545481, 6169107, 6150882, 5597842, 1973373, 2394358, 1973373, 2814684, 2102649]]
def degreeRate (rect : Fin 4) (i : ℕ) : ℕ := (degreeRates.getD rect.val []).getD i 0
def heightRate (rect : Fin 4) (i : ℕ) : ℕ := (heightRates.getD rect.val []).getD i 0
private theorem curveUnit_le_nat (g : ℕ) (hg : 0 < g) :
    curveUnit g ≤ (((2 * g - 1) * 418593 + 8 : ℕ) : ℚ) := by
  have h1 : (1 : ℚ) + 2 * density * endpointDegree ≤ (418593 : ℚ) := by
    norm_num [density, endpointDegree]
  have h2 : rho endpointDegree ≤ (8 : ℚ) := by
    norm_num [rho, endpointDegree]
  have hpos : (0 : ℚ) ≤ (2 * (g : ℚ) - 1) := by
    have : (1 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg
    linarith
  have hm : (2 * (g : ℚ) - 1) * (1 + 2 * density * endpointDegree) ≤ (2 * (g : ℚ) - 1) * 418593 :=
    mul_le_mul_of_nonneg_left h1 hpos
  have hcast : (((2 * g - 1) * 418593 + 8 : ℕ) : ℚ) = (2 * (g : ℚ) - 1) * 418593 + 8 := by
    have hge : 1 ≤ 2 * g := by omega
    push_cast [Nat.cast_sub hge]
    ring
  rw [hcast]
  unfold curveUnit
  linarith
def heightCheckNat (a r : ℕ) : Bool :=
  (List.range 80).all fun i =>
    let g := i + 1
    decide ((p + 1 - a * g) * ((2 * g - 1) * 418593 + 8) ≤ r * (p + 1))
theorem height_of_checkNat (a r : ℕ) (hc : heightCheckNat a r = true) (g : ℕ) (pos : 0 < g) (small : g ≤ 80) :
    max 0 (1 - (a : ℚ) * g / ((p + 1 : ℕ) : ℚ)) * curveUnit g ≤ (r : ℚ) := by
  have hp_pos : (0 : ℚ) < ((p + 1 : ℕ) : ℚ) := by positivity
  by_cases hle : p + 1 ≤ a * g
  · have hsub : 1 - (a : ℚ) * g / ((p + 1 : ℕ) : ℚ) ≤ 0 := by
      rw [sub_nonpos, one_le_div hp_pos]
      exact_mod_cast hle
    rw [max_eq_left hsub, zero_mul]
    exact Nat.cast_nonneg r
  · have hlt : a * g < p + 1 := by omega
    have hmem : g - 1 ∈ List.range 80 := List.mem_range.mpr (by omega)
    have hnat := of_decide_eq_true (List.all_eq_true.mp hc (g - 1) hmem)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ g)] at hnat
    have h1 : 1 - (a : ℚ) * g / ((p + 1 : ℕ) : ℚ) = ((p + 1 - a * g : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub hlt.le, sub_div, div_self hp_pos.ne']
      push_cast
      rfl
    have hnonneg : (0 : ℚ) ≤ ((p + 1 - a * g : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ) := by positivity
    rw [h1, max_eq_right hnonneg]
    calc
      ((p + 1 - a * g : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ) * curveUnit g
        ≤ ((p + 1 - a * g : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ) * (((2 * g - 1) * 418593 + 8 : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left (curveUnit_le_nat g pos) hnonneg
      _ = (((p + 1 - a * g) * ((2 * g - 1) * 418593 + 8) : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ) := by
          push_cast; ring
      _ ≤ ((r * (p + 1) : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hnat) hp_pos.le
      _ = (r : ℚ) := by rw [Nat.cast_mul, mul_div_cancel_right₀ _ hp_pos.ne']
private theorem running_eq_table (v : ℕ → Mass) (T : List Mass)
    (h0 : ∀ k, T.getD 0 (fun _ => 0) k = 0)
    (hstep : ∀ i : ℕ, i + 1 < T.length → ∀ k,
      max (T.getD i (fun _ => 0) k) (v i k) = T.getD (i + 1) (fun _ => 0) k) :
    ∀ i < T.length, ∀ k, P1_7_4.running v i k = T.getD i (fun _ => 0) k := by
  intro i
  induction i with
  | zero => intro _ k; exact (h0 k).symm
  | succ i ih =>
    intro hi k
    change max (P1_7_4.running v i k) (v i k) = T.getD (i + 1) (fun _ => 0) k
    rw [ih (by omega) k]
    exact hstep i hi k
private theorem weightedBill_eq_of_tables (n : ℕ) (v hist : ℕ → Mass) (R H : List Mass)
    (hR : ∀ i ≤ n, ∀ k, P1_7_4.running v i k = R.getD i (fun _ => 0) k)
    (hH : ∀ i < n, ∀ k, hist i k = H.getD i (fun _ => 0) k) :
    weightedBill n v hist =
      ∑ i ∈ range n, dotQ (fun k => R.getD (i + 1) (fun _ => 0) k - R.getD i (fun _ => 0) k)
        (H.getD i (fun _ => 0)) := by
  unfold weightedBill
  refine sum_congr rfl fun i hi => ?_
  have hlt : i < n := mem_range.mp hi
  unfold dotQ
  refine sum_congr rfl fun k _ => ?_
  dsimp only
  rw [hR (i + 1) (by omega) k, hR i (by omega) k, hH i hlt k]
private def rescueHistTables : List (List Mass) := [
[![762, 20450, 42364, 79688],
![(865 : ℚ) / 2, (24895 : ℚ) / 2, 25725, 48590],
![(865 : ℚ) / 2, (24895 : ℚ) / 2, 25725, 48590],
![388, (24895 : ℚ) / 2, 25725, 48590],
![(905 : ℚ) / 3, (30494 : ℚ) / 3, 20904, 39816],
![(997 : ℚ) / 5, (45753 : ℚ) / 5, (93394 : ℚ) / 5, (180212 : ℚ) / 5],
![183, (53779 : ℚ) / 7, (109994 : ℚ) / 7, (211532 : ℚ) / 7],
![(1378 : ℚ) / 11, (53779 : ℚ) / 7, (109994 : ℚ) / 7, (211532 : ℚ) / 7],
![(1219 : ℚ) / 10, (53779 : ℚ) / 7, (109994 : ℚ) / 7, (211532 : ℚ) / 7],
![(1434 : ℚ) / 13, (53779 : ℚ) / 7, (109994 : ℚ) / 7, (211532 : ℚ) / 7],
![(439 : ℚ) / 4, (53779 : ℚ) / 7, (109994 : ℚ) / 7, (211532 : ℚ) / 7],
![(595 : ℚ) / 6, (53779 : ℚ) / 7, (109994 : ℚ) / 7, (211532 : ℚ) / 7],
![(2635 : ℚ) / 28, (53779 : ℚ) / 7, (109994 : ℚ) / 7, (211532 : ℚ) / 7],
![(2635 : ℚ) / 28, (15755 : ℚ) / 3, (292214 : ℚ) / 27, (554620 : ℚ) / 27],
![(2635 : ℚ) / 28, (180466 : ℚ) / 35, (371296 : ℚ) / 35, (100968 : ℚ) / 5],
![(2635 : ℚ) / 28, (208993 : ℚ) / 41, (429654 : ℚ) / 41, (819044 : ℚ) / 41],
![(2635 : ℚ) / 28, (208993 : ℚ) / 41, (429654 : ℚ) / 41, (819044 : ℚ) / 41]],
[![762, 26698, 81944, 1279356],
![(865 : ℚ) / 2, (31693 : ℚ) / 2, 47878, 779727],
![(865 : ℚ) / 2, (31693 : ℚ) / 2, 47878, 779727],
![388, (30857 : ℚ) / 2, 45326, 779727],
![(905 : ℚ) / 3, (36809 : ℚ) / 3, (107236 : ℚ) / 3, 636610],
![(997 : ℚ) / 5, (50473 : ℚ) / 5, (137762 : ℚ) / 5, (2872194 : ℚ) / 5],
![183, 8686, 24158, 482820],
![(1378 : ℚ) / 11, 8686, 24158, 482820],
![(1219 : ℚ) / 10, 8686, 24158, 482820],
![(1434 : ℚ) / 13, 8686, 24158, 482820],
![(439 : ℚ) / 4, 8686, 24158, 482820],
![(595 : ℚ) / 6, 8686, 24158, 482820],
![(2635 : ℚ) / 28, 8686, 24158, 482820],
![(2635 : ℚ) / 28, (175286 : ℚ) / 27, (518740 : ℚ) / 27, (2965456 : ℚ) / 9],
![(2635 : ℚ) / 28, (218906 : ℚ) / 35, (127982 : ℚ) / 7, (11337456 : ℚ) / 35],
![(2635 : ℚ) / 28, (251099 : ℚ) / 41, (729724 : ℚ) / 41, (13148850 : ℚ) / 41],
![(2635 : ℚ) / 28, (251099 : ℚ) / 41, (729724 : ℚ) / 41, (13148850 : ℚ) / 41]],
[![1062, 30022, 101677, 969595],
![(1217 : ℚ) / 2, 17549, 58604, (1169855 : ℚ) / 2],
![(1217 : ℚ) / 2, 17549, 58604, (1169855 : ℚ) / 2],
![(1217 : ℚ) / 2, 17549, 58604, (1169855 : ℚ) / 2],
![(1414 : ℚ) / 3, (41059 : ℚ) / 3, (136429 : ℚ) / 3, 460105],
![(1728 : ℚ) / 5, (51573 : ℚ) / 5, (168108 : ℚ) / 5, 360876],
![(2057 : ℚ) / 7, 8915, (201125 : ℚ) / 7, (2233800 : ℚ) / 7],
![(2718 : ℚ) / 11, (84500 : ℚ) / 11, (267760 : ℚ) / 11, (3122050 : ℚ) / 11],
![(383 : ℚ) / 2, (84500 : ℚ) / 11, (212273 : ℚ) / 10, (3122050 : ℚ) / 11],
![(2195 : ℚ) / 13, (84500 : ℚ) / 11, (275023 : ℚ) / 13, (3122050 : ℚ) / 11],
![(2195 : ℚ) / 13, (109899 : ℚ) / 16, (320869 : ℚ) / 16, (3122050 : ℚ) / 11],
![(2195 : ℚ) / 13, (53243 : ℚ) / 8, (320869 : ℚ) / 16, (6005165 : ℚ) / 24],
![(2143 : ℚ) / 14, (53243 : ℚ) / 8, (512971 : ℚ) / 28, (6005165 : ℚ) / 24],
![(2143 : ℚ) / 14, (19955 : ℚ) / 3, (512971 : ℚ) / 28, (2198525 : ℚ) / 9],
![(2143 : ℚ) / 14, (219764 : ℚ) / 35, (512971 : ℚ) / 28, (2198525 : ℚ) / 9],
![(5751 : ℚ) / 41, (219764 : ℚ) / 35, (512971 : ℚ) / 28, (2198525 : ℚ) / 9],
![(5751 : ℚ) / 41, (219764 : ℚ) / 35, (512971 : ℚ) / 28, (2198525 : ℚ) / 9]],
[![1422, 20541, 120855, 799110],
![(1615 : ℚ) / 2, 11872, 70039, 469716],
![(1615 : ℚ) / 2, 11872, 70039, 469716],
![(1451 : ℚ) / 2, 10973, 64955, 445224],
![565, (25777 : ℚ) / 3, (152437 : ℚ) / 3, 349778],
![(1872 : ℚ) / 5, (30347 : ℚ) / 5, 36199, (1302366 : ℚ) / 5],
![343, (38364 : ℚ) / 7, 32670, (1629576 : ℚ) / 7],
![(2583 : ℚ) / 11, (46930 : ℚ) / 11, (285610 : ℚ) / 11, (2194296 : ℚ) / 11],
![(2269 : ℚ) / 10, 4265, (285610 : ℚ) / 11, (2194296 : ℚ) / 11],
![(2689 : ℚ) / 13, (52421 : ℚ) / 13, (322175 : ℚ) / 13, 197058],
![(3291 : ℚ) / 16, (62351 : ℚ) / 16, (381857 : ℚ) / 16, (1497795 : ℚ) / 8],
![(1485 : ℚ) / 8, (87893 : ℚ) / 24, (541931 : ℚ) / 24, (721799 : ℚ) / 4],
![(4915 : ℚ) / 28, (49641 : ℚ) / 14, (153990 : ℚ) / 7, 177489],
![(4915 : ℚ) / 28, (49641 : ℚ) / 14, (153990 : ℚ) / 7, 177489],
![(4915 : ℚ) / 28, (49641 : ℚ) / 14, (153990 : ℚ) / 7, 177489],
![(4915 : ℚ) / 28, (49641 : ℚ) / 14, (153990 : ℚ) / 7, (7207512 : ℚ) / 41],
![(4915 : ℚ) / 28, (49641 : ℚ) / 14, (153990 : ℚ) / 7, (7207512 : ℚ) / 41]]]
private def rescueHistTable (rect : Fin 4) : List Mass := rescueHistTables.getD rect.val []
private theorem rescueHist_zero (rect : Fin 4) (k : Fin 4) :
    history rect 0 k = (rescueHistTable rect).getD 0 (fun _ => 0) k := by
  fin_cases rect <;> fin_cases k <;> decide +kernel
private theorem rescueHist_step (rect : Fin 4) (i : Fin 16) (k : Fin 4) :
    let j : Fin 17 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min ((rescueHistTable rect).getD i.val (fun _ => 0) k)
        ((K1_14_2_2_4.pairCap (primeShape rect) (FarSummitRescueSource.bank rect j).shape k : ℚ) /
          (FarSummitRescueSource.reserve j + 1)) =
      (rescueHistTable rect).getD (i.val + 1) (fun _ => 0) k := by
  fin_cases rect <;> fin_cases i <;> fin_cases k <;> decide +kernel
private theorem history_eq_table (rect : Fin 4) {i : ℕ} (hi : i < 17) (k : Fin 4) :
    history rect i k = (rescueHistTable rect).getD i (fun _ => 0) k := by
  induction i with
  | zero => exact rescueHist_zero rect k
  | succ i ih =>
    simp only [history, dite_eq_left hi]
    rw [ih (by omega)]
    exact rescueHist_step rect ⟨i, by omega⟩ k
private def seedRunTables : List (List Mass) := [
[![0, 0, 0, 0],
![24295, 565, 150, 0],
![24453, 578, 154, 0],
![24752, 578, 154, 0],
![29862, 589, 158, 0],
![45053, 647, 175, 0],
![52883, 833, 224, 0],
![116724, 896, 241, 0],
![116724, 896, 241, 0],
![225266, 932, 251, 0],
![225266, 1142, 307, 0],
![392886, 1550, 415, 0],
![490551, 1723, 456, 0],
![490551, 2941, 785, 0],
![490551, 3534, 943, 0],
![490551, 3975, 1058, 0],
![490551, 3975, 1058, 0],
![550000, 3975, 1058, 0]],
[![0, 0, 0, 0],
![19993, 565, 150, 0],
![20102, 578, 154, 0],
![20327, 578, 154, 0],
![24485, 589, 158, 0],
![36823, 647, 175, 0],
![43330, 833, 224, 0],
![95557, 896, 241, 0],
![95557, 896, 241, 0],
![184277, 932, 251, 0],
![184277, 1142, 307, 0],
![322172, 1550, 415, 0],
![403820, 1723, 456, 0],
![403820, 2941, 785, 0],
![403820, 3534, 943, 0],
![403820, 3975, 1058, 0],
![403820, 3975, 1058, 0],
![550000, 3975, 1058, 0]],
[![0, 0, 0, 0],
![13763, 966, 251, 0],
![13963, 1019, 265, 0],
![14255, 1083, 282, 0],
![16239, 1122, 292, 0],
![21228, 1371, 357, 0],
![26280, 1632, 425, 0],
![36730, 2156, 562, 0],
![49498, 2156, 562, 0],
![88448, 2156, 562, 0],
![88448, 2482, 645, 0],
![88448, 4020, 1048, 0],
![148661, 4020, 1048, 0],
![148661, 4596, 1200, 0],
![148661, 5284, 1379, 0],
![347195, 5284, 1379, 0],
![347195, 5819, 1533, 0],
![550000, 5819, 1533, 0]],
[![0, 0, 0, 0],
![12044, 565, 150, 0],
![12189, 578, 154, 0],
![12189, 578, 154, 0],
![13453, 589, 158, 0],
![16697, 647, 175, 0],
![20892, 833, 224, 0],
![28132, 896, 241, 0],
![28132, 896, 241, 0],
![32843, 932, 251, 0],
![38405, 1142, 307, 0],
![55523, 1550, 415, 0],
![63714, 1723, 456, 0],
![65472, 2941, 785, 0],
![80870, 3534, 943, 0],
![92404, 3975, 1058, 0],
![92404, 3975, 1058, 0],
![550000, 3975, 1058, 0]]]
private def seedRunTable (rect : Fin 4) : List Mass := seedRunTables.getD rect.val []
private theorem seedRun_zero (rect : Fin 4) (k : Fin 4) :
    (seedRunTable rect).getD 0 (fun _ => 0) k = 0 := by
  fin_cases rect <;> fin_cases k <;> decide +kernel
private theorem seedRun_step (rect : Fin 4) (i : Fin 17) (k : Fin 4) :
    max ((seedRunTable rect).getD i.val (fun _ => 0) k) (cutWeight rect 0 i.val k) =
      (seedRunTable rect).getD (i.val + 1) (fun _ => 0) k := by
  fin_cases rect <;> fin_cases i <;> fin_cases k <;> decide +kernel
private theorem seedRun_len (rect : Fin 4) : (seedRunTable rect).length = 18 := by
  fin_cases rect <;> decide
private def seedLimitVals : List ℚ := [(75994875443 : ℚ) / 540, (196121624131 : ℚ) / 1260, (2226870653205959 : ℚ) / 9849840, (10930090329343 : ℚ) / 60060]
private def seedLimitVal (rect : Fin 4) : ℚ := seedLimitVals.getD rect.val 0
private theorem seedLimit_eq_val (rect : Fin 4) : seedLimit rect = seedLimitVal rect := by
  have hR : ∀ i ≤ 17, ∀ k, P1_7_4.running (cutWeight rect 0) i k = (seedRunTable rect).getD i (fun _ => 0) k := by
    intro i hi k
    have hlen := seedRun_len rect
    exact running_eq_table (cutWeight rect 0) (seedRunTable rect) (seedRun_zero rect)
      (fun j hj => seedRun_step rect ⟨j, by omega⟩) i (by omega) k
  have hbill := weightedBill_eq_of_tables 17 (cutWeight rect 0) (history rect)
    (seedRunTable rect) (rescueHistTable rect) hR (fun i hi k => history_eq_table rect hi k)
  change weightedBill 17 (cutWeight rect 0) (history rect) = seedLimitVal rect
  rw [hbill]
  fin_cases rect <;> decide +kernel
private theorem checked_rates (rect : Fin 4) (i : Fin 17) :
    p + 1 ≤ 81 * degreeRate rect i.val ∧
    min (seedLimit rect) (dotQ (cutWeight rect 0 i.val) (history rect i.val)) ≤ (degreeRate rect i.val : ℚ) ∧
    heightCheckNat (degreeRate rect i.val) (heightRate rect i.val) = true := by
  have hhist : dotQ (cutWeight rect 0 i.val) (history rect i.val) =
      dotQ (cutWeight rect 0 i.val) ((rescueHistTable rect).getD i.val (fun _ => 0)) := by
    unfold dotQ
    refine sum_congr rfl fun k _ => ?_
    rw [history_eq_table rect i.isLt k]
  rw [seedLimit_eq_val rect, hhist]
  fin_cases rect <;> fin_cases i <;> decide +kernel
theorem rate_spec (rect : Fin 4) {i : ℕ} (hi : i < 17) :
    RateOK (degreeRate rect i) (heightRate rect i) ∧
      min (seedLimit rect) (dotQ (cutWeight rect 0 i) (history rect i)) ≤ degreeRate rect i := by
  obtain ⟨base, degree, height⟩ := checked_rates rect ⟨i, hi⟩
  have hbase : ((p + 1 : ℕ) : ℚ) / 81 ≤ (degreeRate rect i : ℚ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 81)]
    have hq : ((p + 1 : ℕ) : ℚ) ≤ ((81 * degreeRate rect i : ℕ) : ℚ) := by exact_mod_cast base
    push_cast at hq ⊢; linarith
  exact ⟨⟨hbase, Nat.cast_nonneg _, fun g hp hg => height_of_checkNat _ _ height g hp hg⟩, degree⟩
def lambda : ℚ := ((262144 : ℚ)/178324)*endpointDegree
def mu : ℚ := ((262144-endpointDegree : ℕ) : ℚ)/(178324-endpointDegree : ℕ)
def rankB (rect : Fin 4) : ℕ := initialCap rect 2+2
def rankJ (rect : Fin 4) : ℕ := initialCap rect 1+1
def tau : ℚ := 49/100
def pivot (rect : Fin 4) : ℚ := min (47843/5) (tau*rankB rect)
def rankWeight (rect : Fin 4) : Mass :=
  ![0,4*lambda*rankB rect*tau+mu-4*lambda*pivot rect,
    4*lambda*rankJ rect*(1-tau)+rankB rect,0]
def rankRound (rect : Fin 4) : ℚ :=
  rankWeight rect 1+2*rankWeight rect 2+2*lambda*pivot rect^2+1
def lossWeight (rect : Fin 4) (i : ℕ) : Mass :=
  fun k=>(degreeRate rect i : ℚ)*cutWeight rect 0 i k+(heightRate rect i : ℚ)*cutWeight rect 1 i k
def lossLimit (rect : Fin 4) : ℚ :=
  weightedBill 18 (beforeCuts (rankWeight rect) (lossWeight rect))
    (beforeCuts (initialMass rect) (history rect))+seedLimit rect+rankRound rect
def rescueFee (rect : Fin 4) : ℕ :=
  (lossLimit rect).ceil.toNat+(pointLimit rect).ceil.toNat+initialSeedLimit rect+initialCap rect 0
private def lossRunTables : List (List Mass) := [
[![0, 0, 0, 0],
![0, (rankWeight 0 1), (rankWeight 0 2), 0],
![2112877186035, 168475346510, 13045135950, 736810050],
![2112877186035, 171456424717, 13224739682, 767201974],
![2112877186035, 178726691148, 13224739682, 767201974],
![2586190686156, 198386148390, 13683548604, 779766972],
![4211914323364, 265861549584, 16360397900, 797740300],
![5278975034844, 308450243046, 22360501632, 954305856],
![5278975034844, 1304492498780, 22360501632, 2618903379],
![5278975034844, 1304492498780, 22360501632, 2618903379],
![12621743185336, 1797944651130, 22360501632, 2618903379],
![12621743185336, 1797944651130, 22360501632, 2618903379],
![41269395273444, 1797944651130, 43592286410, 2618903379],
![83617545703176, 1797944651130, 77728107456, 2618903379],
![83617545703176, 1797944651130, 77728107456, 3373079060],
![83617545703176, 1797944651130, 108608381351, 3445920030],
![83617545703176, 1797944651130, 135834075510, 3445920812],
![83617545703176, 1797944651130, 135834075510, 3445920812],
![83620672850000, 1914130525619, 135834075510, 3445920812]],
[![0, 0, 0, 0],
![0, (rankWeight 1 1), (rankWeight 1 2), 0],
![1893297533853, 143331031530, 14204703150, 673935750],
![1939027823696, 144463043680, 14854754992, 679597072],
![1939027823696, 147182672435, 14854754992, 699371685],
![2318681044185, 165785913294, 14962287318, 709878990],
![3456127205497, 227845771236, 16425121825, 794230675],
![4503583623840, 263089825614, 23281853952, 912493344],
![4503583623840, 1033225303243, 23281853952, 2511046239],
![4503583623840, 1125697876062, 23281853952, 2511046239],
![9380527256561, 1623349117217, 23281853952, 2511046239],
![9380527256561, 1623349117217, 23281853952, 2594268195],
![30260362388748, 1623349117217, 38979335235, 2594268195],
![62321792583680, 1623349117217, 70374764544, 2594268195],
![62321792583680, 1623349117217, 90411006745, 2868554850],
![62321792583680, 1623349117217, 127858568347, 2906751293],
![62321792583680, 1623349117217, 159449726308, 2906751316],
![62321792583680, 1623349117217, 159449726308, 2906751321],
![93751006800000, 1783436001112, 159449726308, 2906751321]],
[![0, 0, 0, 0],
![0, (rankWeight 2 1), (rankWeight 2 2), 0],
![951552969055, 152659757878, 17353759735, 1566073336],
![951552969055, 157943078062, 18033799875, 1681477735],
![951552969055, 165699910370, 18033799890, 1907875794],
![1002913965771, 183079129329, 18033799988, 2046011588],
![1239195156456, 237666252138, 20840054214, 2650986324],
![1534108192560, 290417056224, 24809588350, 3155936100],
![1932366108060, 416939795822, 29566832364, 4643998766],
![2102364588544, 573860926916, 29566832364, 4643998766],
![5807227859456, 696237042856, 29742608316, 4643998766],
![5807227859456, 696237042856, 51860570970, 4643998766],
![6338766540093, 697163531122, 94028610936, 4991328464],
![11334807200644, 1097748658063, 94028610936, 4991328464],
![11334807200644, 1097748658063, 160415083200, 4991328464],
![11929228700841, 1097748658063, 160415083311, 4991329112],
![35947572461570, 1893289412535, 160415083311, 4991329112],
![35947572461570, 1893289412535, 196873837167, 4991329112],
![89193254150000, 1893289412535, 196873837167, 4991329112]],
[![0, 0, 0, 0],
![0, (rankWeight 3 1), (rankWeight 3 2), 0],
![722988806284, 120887122749, 9004344150, 1083162900],
![729690682032, 122867433666, 9219161952, 1115178372],
![729690682032, 122867433666, 9219161952, 1115178372],
![825286392700, 131085233323, 9692652200, 1115178378],
![974695756894, 161756396998, 10215712850, 1299503100],
![1312138481112, 196296213558, 14068496064, 1543715040],
![1642219622264, 261205142416, 14068496064, 1789601412],
![1642219622264, 261205142416, 14068496064, 1789601412],
![1888749793449, 301414101359, 14434619193, 1893915731],
![2682942729620, 316703765303, 21446775628, 1893915849],
![3890633529718, 450127743586, 29080073390, 2552616030],
![4894039461822, 489009054617, 35026556088, 2552616030],
![13285854924672, 726000825722, 159295517410, 2552616030],
![13784807127120, 796024564244, 160740362568, 2552616030],
![18751010179304, 988971357042, 214693831108, 2552616030],
![18751010179304, 988971357042, 214693831108, 2552616030],
![106124715400000, 1684572124636, 214693831108, 2552616030]]]
private def lossRunTable (rect : Fin 4) : List Mass := lossRunTables.getD rect.val []
private def pointRunTables : List (List Mass) := [
[![0, 0, 0, 0],
![0, 0, 24295, 715],
![0, 0, 24453, 732],
![0, 0, 24752, 732],
![0, 0, 29862, 747],
![0, 0, 45053, 822],
![0, 0, 52883, 1057],
![0, 0, 116724, 1137],
![0, 0, 116724, 1137],
![0, 0, 225266, 1183],
![0, 0, 225266, 1449],
![0, 0, 392886, 1965],
![0, 0, 490551, 2179],
![0, 0, 490551, 3726],
![0, 0, 490551, 4477],
![0, 0, 490551, 5033],
![0, 0, 490551, 5033],
![0, 0, 550000, 5033]],
[![0, 0, 0, 0],
![0, 0, 19993, 715],
![0, 0, 20102, 732],
![0, 0, 20327, 732],
![0, 0, 24485, 747],
![0, 0, 36823, 822],
![0, 0, 43330, 1057],
![0, 0, 95557, 1137],
![0, 0, 95557, 1137],
![0, 0, 184277, 1183],
![0, 0, 184277, 1449],
![0, 0, 322172, 1965],
![0, 0, 403820, 2179],
![0, 0, 403820, 3726],
![0, 0, 403820, 4477],
![0, 0, 403820, 5033],
![0, 0, 403820, 5033],
![0, 0, 550000, 5033]],
[![0, 0, 0, 0],
![0, 0, 13763, 1217],
![0, 0, 13963, 1284],
![0, 0, 14255, 1365],
![0, 0, 16239, 1414],
![0, 0, 21228, 1728],
![0, 0, 26280, 2057],
![0, 0, 36730, 2718],
![0, 0, 49498, 2718],
![0, 0, 88448, 2718],
![0, 0, 88448, 3127],
![0, 0, 88448, 5068],
![0, 0, 148661, 5068],
![0, 0, 148661, 5796],
![0, 0, 148661, 6663],
![0, 0, 347195, 6663],
![0, 0, 347195, 7352],
![0, 0, 550000, 7352]],
[![0, 0, 0, 0],
![0, 0, 12044, 715],
![0, 0, 12189, 732],
![0, 0, 12189, 732],
![0, 0, 13453, 747],
![0, 0, 16697, 822],
![0, 0, 20892, 1057],
![0, 0, 28132, 1137],
![0, 0, 28132, 1137],
![0, 0, 32843, 1183],
![0, 0, 38405, 1449],
![0, 0, 55523, 1965],
![0, 0, 63714, 2179],
![0, 0, 65472, 3726],
![0, 0, 80870, 4477],
![0, 0, 92404, 5033],
![0, 0, 92404, 5033],
![0, 0, 550000, 5033]]]
private def pointRunTable (rect : Fin 4) : List Mass := pointRunTables.getD rect.val []
private theorem lossRun_zero (rect : Fin 4) (k : Fin 4) :
    (lossRunTable rect).getD 0 (fun _ => 0) k = 0 := by
  fin_cases rect <;> fin_cases k <;> decide +kernel
private theorem lossRun_step (rect : Fin 4) (i : Fin 18) (k : Fin 4) :
    max ((lossRunTable rect).getD i.val (fun _ => 0) k)
      (beforeCuts (rankWeight rect) (lossWeight rect) i.val k) =
      (lossRunTable rect).getD (i.val + 1) (fun _ => 0) k := by
  fin_cases rect <;> fin_cases i <;> fin_cases k <;> decide +kernel
private theorem lossRun_len (rect : Fin 4) : (lossRunTable rect).length = 19 := by
  fin_cases rect <;> decide
private theorem pointRun_zero (rect : Fin 4) (k : Fin 4) :
    (pointRunTable rect).getD 0 (fun _ => 0) k = 0 := by
  fin_cases rect <;> fin_cases k <;> decide +kernel
private theorem pointRun_step (rect : Fin 4) (i : Fin 17) (k : Fin 4) :
    max ((pointRunTable rect).getD i.val (fun _ => 0) k) (cutWeight rect 2 i.val k) =
      (pointRunTable rect).getD (i.val + 1) (fun _ => 0) k := by
  fin_cases rect <;> fin_cases i <;> fin_cases k <;> decide +kernel
private theorem pointRun_len (rect : Fin 4) : (pointRunTable rect).length = 18 := by
  fin_cases rect <;> decide
private theorem lossLimit_eq_fast (rect : Fin 4) :
    lossLimit rect =
      (∑ i ∈ range 18,
        dotQ (fun k => (lossRunTable rect).getD (i + 1) (fun _ => 0) k - (lossRunTable rect).getD i (fun _ => 0) k)
          (((initialMass rect) :: rescueHistTable rect).getD i (fun _ => 0))) +
      seedLimitVal rect + rankRound rect := by
  unfold lossLimit
  have hR : ∀ i ≤ 18, ∀ k,
      P1_7_4.running (beforeCuts (rankWeight rect) (lossWeight rect)) i k =
        (lossRunTable rect).getD i (fun _ => 0) k := by
    intro i hi k
    have hlen := lossRun_len rect
    exact running_eq_table _ (lossRunTable rect) (lossRun_zero rect)
      (fun j hj => lossRun_step rect ⟨j, by omega⟩) i (by omega) k
  have hH : ∀ i < 18, ∀ k,
      beforeCuts (initialMass rect) (history rect) i k =
        ((initialMass rect) :: rescueHistTable rect).getD i (fun _ => 0) k := by
    intro i hi k
    cases i with
    | zero => rfl
    | succ j => exact history_eq_table rect (by omega) k
  rw [weightedBill_eq_of_tables 18 _ _ (lossRunTable rect) ((initialMass rect) :: rescueHistTable rect) hR hH,
      seedLimit_eq_val rect]
private theorem pointLimit_eq_fast (rect : Fin 4) :
    pointLimit rect =
      ∑ i ∈ range 17,
        dotQ (fun k => (pointRunTable rect).getD (i + 1) (fun _ => 0) k - (pointRunTable rect).getD i (fun _ => 0) k)
          (initialMass rect) := by
  unfold pointLimit weightedBill
  have hR : ∀ i ≤ 17, ∀ k,
      P1_7_4.running (cutWeight rect 2) i k = (pointRunTable rect).getD i (fun _ => 0) k := by
    intro i hi k
    have hlen := pointRun_len rect
    exact running_eq_table _ (pointRunTable rect) (pointRun_zero rect)
      (fun j hj => pointRun_step rect ⟨j, by omega⟩) i (by omega) k
  refine sum_congr rfl fun i hi => ?_
  have hlt : i < 17 := mem_range.mp hi
  unfold dotQ
  refine sum_congr rfl fun k _ => ?_
  dsimp only
  rw [hR (i + 1) (by omega) k, hR i (by omega) k]
theorem rescue_fee_bound (rect : Fin 4) : rescueFee rect ≤ 41000000000000000 := by
  unfold rescueFee
  rw [lossLimit_eq_fast rect, pointLimit_eq_fast rect]
  fin_cases rect <;> decide +kernel
theorem rank_guard (rect : Fin 4) :
    rankB rect < p ∧ 0≤rankWeight rect 1 ∧ 0≤rankWeight rect 2 := by
  fin_cases rect <;> decide +kernel
end Lower6960.FarSummitRescueGeometry
end
end Z7000FarGeo0
section Z7000FarGeo1
set_option autoImplicit true
section Merged_R6960RescueGeometryFee
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Lower6960.FarSummitRescueGeometry
open Finset Polynomial
open K1 (K p)
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated)
open K1_14_2 (Ambient ODE)
open K1_14_2_2 (mass mass_mono ODECaps)
open K1_14_3 (Surface Parent)
open P1_7_4 (ODEGuard Mass massQ dotQ dotQ_mono_mass massQ_mono dotQ_scale_add)
open P1_7_4_3 (mix)
open HighCore82268JointRank (fixed_fee_linear)
open Lower6960.FarSummitRescueGeometry (persistentTotal persistentTop siteRatio density)
open scoped Classical BigOperators
def Initial.rankMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {G Q₀ : Jet} {rect : Fin 4} (ini : Initial F G Q₀ rect) : Finset K :=
  Γ.filter (fun γ=>∃ J∈ini.rankExit,OnMark F J γ)
theorem fixedFee_eq (B J : ℕ) :
    fixedFee B J = (mix B J (mu+2*lambda*(B-1 : ℕ))
      (min (mu+2*lambda*(B-1 : ℕ)) (lambda*(2*J-1 : ℕ)))).ceil.toNat+B^2 := by
  have he : 2*density*(endpointDegree : ℚ)=2*lambda := by unfold lambda density; ring
  have hl : density*(endpointDegree : ℚ)=lambda := rfl
  have hm : siteRatio endpointDegree=mu := rfl
  unfold fixedFee persistentTop persistentTotal
  rw [he,hl,hm]
theorem Initial.rank_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {G Q₀ : Jet} {rect : Fin 4} (ini : Initial F G Q₀ rect) (hi : M.E.natDegree≤11303) :
    (ini.rankMarks.card : ℚ)≤dotQ (rankWeight rect) (massQ ini.rankExit)+rankRound rect := by
  let S := ini.rankExit
  let B := max 2 (mass S 2)
  let J := max 1 (min (mass S 1) B)
  obtain ⟨E,caps,roots⟩ := ini.rank_ode
  have mass_cap (k : Fin 4) : mass S k ≤ initialCap rect k :=
    (mass_mono (subset_union_left : S⊆ini.rankExit∪ini.parents) k).trans (ini.fits k)
  have hBm : B≤mass S 2+2 := max_le (by omega) (by omega)
  have hJm : J≤mass S 1+1 := max_le (by omega) ((min_le_left _ _).trans (by omega))
  have hB : B≤rankB rect := hBm.trans (Nat.add_le_add_right (mass_cap 2) 2)
  have hJ : J≤rankJ rect := hJm.trans (Nat.add_le_add_right (mass_cap 1) 1)
  have hB2 : 2≤B := le_max_left _ _
  have hJ1 : 1≤J := le_max_left _ _
  have hJB : J≤B := max_le (by omega) (min_le_right _ _)
  have degree : E.natDegree≤B := by
    have top : E.coeff E.natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr caps.1
    have hn : (E.coeff E.natDegree).coeff (E.coeff E.natDegree).natDegree≠0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr top
    exact (Nat.le_add_left _ _).trans ((caps.2.2 _ _ hn).trans (le_max_right _ _))
  have ocaps : ODECaps E B J := ⟨caps.1,(le_min caps.2.1 degree).trans (le_max_right _ _),
    fun j i hz => (caps.2.2 j i hz).trans (le_max_right _ _)⟩
  obtain ⟨small,cJ,cB⟩ := rank_guard rect
  have guard : ODEGuard B J := ⟨hB2,hJ1,hJB,hB.trans_lt small⟩
  have count : ini.rankMarks.card≤fixedFee B J :=
    fixed_count F hi guard E ocaps (filter_subset _ _)
      (fun γ mem => roots γ (mem_filter.mp mem).1 (mem_filter.mp mem).2)
  have lin := fixed_fee_linear lambda mu tau (pivot rect) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hJB hB hJ
  have fee : (fixedFee B J : ℚ) ≤
      rankWeight rect 1 * J + rankWeight rect 2 * B + 2*lambda*pivot rect^2+1 := by
    rw [fixedFee_eq]
    exact lin
  have hJq : (J : ℚ)≤(mass S 1 : ℚ)+1 := by exact_mod_cast hJm
  have hBq : (B : ℚ)≤(mass S 2 : ℚ)+2 := by exact_mod_cast hBm
  have hjfee := mul_le_mul_of_nonneg_left hJq cJ
  have hbfee := mul_le_mul_of_nonneg_left hBq cB
  have hdot : dotQ (rankWeight rect) (massQ ini.rankExit) =
      rankWeight rect 1 * (mass S 1 : ℚ)+rankWeight rect 2 * (mass S 2 : ℚ) := by
    simp [dotQ,rankWeight,massQ,Fin.sum_univ_succ,S]
  refine (Nat.cast_le.mpr count).trans (fee.trans ?_)
  rw [hdot,rankRound]
  linarith only [hjfee,hbfee]
private theorem card_round {a : ℕ} {q : ℚ} (bound : (a : ℚ)≤q) : a≤q.ceil.toNat := by
  have ceil_cast : (q.ceil : ℚ) ≤ (q.ceil.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat q.ceil
  exact_mod_cast bound.trans (Rat.le_ceil.trans ceil_cast)
theorem CutBooks.curve_bin_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} {R : Run F Crt G}
    (C : CutBooks R) (hiM : M.E.natDegree≤11303) {i : ℕ} (hi : i<17) :
    ((curveMarks F (C.cover i)).card : ℚ)≤
      dotQ (lossWeight R.rect i) (massQ (R.lost i))+((C.cover i).cost 0 : ℚ) := by
  have global : ((C.cover i).cost 0 : ℚ)≤seedLimit R.rect :=
    (single_le_sum (fun j _=>Nat.cast_nonneg (α:=ℚ) ((C.cover j).cost 0))
      (mem_range.mpr hi)).trans C.seed_bill
  have localCap : ((C.cover i).cost 0 : ℚ)≤ dotQ (cutWeight R.rect 0 i) (history R.rect i) :=
    (C.costQ hi 0).trans (dotQ_mono_mass (fun _=>Nat.cast_nonneg _)
      (fun k=>(massQ_mono sdiff_subset k).trans (R.live_history hi k)))
  have prime : (C.cover i).cost 0 < p := by exact_mod_cast global.trans_lt (seed_limit_small R.rect)
  obtain ⟨ok,degree⟩ := rate_spec R.rect hi
  have count := rated_curve_count F (curve_tariff F hiM) ok (C.cover i)
    global ((min_le_min le_rfl localCap).trans degree) prime
  calc
    _ ≤ (degreeRate R.rect i : ℚ)*((C.cover i).cost 0 : ℚ) +
          (heightRate R.rect i : ℚ)*((C.cover i).cost 1 : ℚ)+((C.cover i).cost 0 : ℚ) := count
    _ ≤ (degreeRate R.rect i : ℚ)*dotQ (cutWeight R.rect 0 i) (massQ (R.lost i)) +
          (heightRate R.rect i : ℚ)*dotQ (cutWeight R.rect 1 i) (massQ (R.lost i)) +
          ((C.cover i).cost 0 : ℚ) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (C.costQ hi 0) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (C.costQ hi 1) (Nat.cast_nonneg _))) le_rfl
    _ = _ := by rw [dotQ_scale_add]; rfl
def CutBooks.lossMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} {R : Run F Crt G} (C : CutBooks R) :
    Finset K := R.initial.rankMarks ∪ (range 17).biUnion (fun i=>curveMarks F (C.cover i))
theorem CutBooks.loss_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} {R : Run F Crt G}
    (C : CutBooks R) (hi : M.E.natDegree≤11303) : C.lossMarks.card ≤ (lossLimit R.rect).ceil.toNat := by
  apply card_round
  have cum : (C.lossMarks.card : ℚ) ≤ (R.initial.rankMarks.card : ℚ) +
      ∑ i∈range 17,((curveMarks F (C.cover i)).card : ℚ) := by
    exact_mod_cast (show C.lossMarks.card ≤ R.initial.rankMarks.card +
      ∑ i∈range 17,(curveMarks F (C.cover i)).card from
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have sum_cuts := sum_le_sum (fun _ mem=>C.curve_bin_count hi (mem_range.mp mem))
    (s:=range 17)
  rw [sum_add_distrib] at sum_cuts
  have both := add_le_add (R.initial.rank_count hi) sum_cuts
  have joint := R.joint_bill (rankWeight R.rect) (lossWeight R.rect)
  have seed := C.seed_bill
  have total := cum.trans both
  unfold lossLimit
  linarith only [total,joint,seed]
def CutBooks.paid {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} {R : Run F Crt G} (C : CutBooks R) :
    Finset K := ((C.lossMarks ∪ C.pointMarks) ∪ R.initial.seedMarks) ∪ R.initial.ordinateMarks
theorem CutBooks.paid_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} {R : Run F Crt G}
    (C : CutBooks R) (hi : M.E.natDegree≤11303) : C.paid.card≤rescueFee R.rect := by
  have h1 := card_union_le ((C.lossMarks∪C.pointMarks)∪R.initial.seedMarks) R.initial.ordinateMarks
  have h2 := card_union_le (C.lossMarks∪C.pointMarks) R.initial.seedMarks
  have h3 := card_union_le C.lossMarks C.pointMarks
  have rate := C.loss_count hi
  have points := card_round C.point_bill
  have seeds := R.initial.seed_count
  have ordinates := R.initial.ordinate_count
  unfold rescueFee CutBooks.paid
  omega
theorem exceptional_prefix {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.E.natDegree} (Crt : CRTLift D)
    (lo : 5486≤M.E.natDegree) (hi : M.E.natDegree≤11303)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (common : PrefixRows.Common
      (evaluated Crt (word M) FarSummitHelperSource.helperBank.shape (FarSummitHelperSource.helperCutoff M.E.natDegree)) G) :
    ∃ (paid : Finset K) (S : Finset Surface),
      paid.card ≤ 41000000000000000 ∧
      (∀ q∈S,Parent q ∧ SurfacePass Crt (word M) q) ∧
      ∀ γ∈Γ,jetAt G (M.label γ) (F.scalar γ)=0 → γ∈paid ∨ ∃ q∈S,OnSurface F q γ := by
  classical
  by_cases small : K1_14_2_2_2_1.jetDegree G ≤ 1 ∧ K1_14_2_2_2_1.seedDegree G ≤ 19
  · let T := Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ)=0)
    have sub : T ⊆ Γ := Finset.filter_subset _ _
    have words : RetainedShortening.Word 178324 142374 M.word F.scalar T := by
      refine ⟨F.distinct.mono sub,?_,?_⟩
      · intro γ hγ
        rcases (F.mark γ (sub hγ)).scalar_degree with zero|degree
        · simp [zero]
        · change ((F.scalar γ).natDegree:ℤ)≤131071+M.overhead at degree
          unfold P1.ModelAt.overhead at degree
          omega
      · intro γ hγ
        let mark := F.mark γ (sub hγ)
        exact ⟨mark.bad.support,mark.bad.agreement,mark.scalar_hits⟩
    have ng := (FarSummitHelperSource.helper_common_caps Crt (word M) lo (by omega)
      common.1 common.2.2.1 common.2.1 common.2.2.2).1
    have priced := Lower6960.ShortOde.pivot_jet_count (a:=178324) (d:=142374) (u:=19)
      (by decide) (by decide) (by decide) words M.label (label_injective M) small.1 ng small.2
      (fun _ hγ => (Finset.mem_filter.mp hγ).2)
    refine ⟨T,∅,priced.trans Lower6960.ShortOde.pivot_price,?_,?_⟩
    · simp
    · intro γ hγ zero
      exact Or.inl (Finset.mem_filter.mpr ⟨hγ,zero⟩)
  obtain ⟨R,C,S,geom,cover⟩ := inventory F Crt lo (by omega) noPole residues common small
  refine ⟨C.paid,S,(C.paid_count (by omega)).trans (rescue_fee_bound R.rect),geom,?_⟩
  intro γ hγ zero
  rcases cover γ hγ zero with seed | ordinate | rank | point | ⟨i,hi,curve,mem,on⟩ | retained
  · exact Or.inl (mem_union_left _ (mem_union_right _ seed))
  · exact Or.inl (mem_union_right _ ordinate)
  · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_filter.mpr ⟨hγ,rank⟩)))))
  · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_right _ point)))
  · have cuts : γ∈(range 17).biUnion (fun i=>curveMarks F (C.cover i)) :=
      mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_curveMarks (F:=F) hγ mem on⟩
    exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ cuts))))
  · exact Or.inr retained
end Lower6960.FarSummitRescueGeometry
end
end Merged_R6960RescueGeometryFee
end Z7000FarGeo1
end

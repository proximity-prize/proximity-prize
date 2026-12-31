import ProximityPrize.SubmissionLower.Arc013
import ProximityPrize.SubmissionLower.SurfaceElim
import ProximityPrize.SubmissionLower.Arc010

set_option linter.all false
set_option Elab.async false

section UnitSlateord7_8
-- SweepWindow
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P I : Ideal (MvPolynomial Coord E)}
  {R H : MvPolynomial Coord E} {s v l r : ℕ}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}

theorem sweep_joint_degree (hd : dim I = 2) (hr : Prime R)
    (hm : R ∈ I) (hf : H ∉ Ideal.span {R}) (hg : H ∈ I) :
    affineDegree I ≤ (R.totalDegree:ℚ)*H.totalDegree := by
  have hi := Ideal.isPrime_span_singleton_of_prime hr
  have hi' : dim (Ideal.span {R}) = 3 := by
    have he := natDegree_affineHilbertPolynomial_span_singleton_add_one hr.ne_zero hi.ne_top
    rw [Nat.card_eq_fintype_card,Fintype.card_fin] at he
    exact Nat.succ.inj he
  have h₁ : dim (Ideal.span {R} ⊔ Ideal.span {H}) ≤ 2 :=
    (cut_drop hi hf).trans_eq (by rw [hi'])
  have h₂ : Ideal.span {R} ⊔ Ideal.span {H} ≤ I :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hm)
      ((Ideal.span_singleton_le_iff_mem _).mpr hg)
  have h₃ := (coeff_mono (B:=ordinary E Coord) h₂ h₁).trans
    (coeff_principal hi hi' hf (show (ordinary E Coord).lifts H H.totalDegree from ⟨H,le_rfl,rfl⟩))
  rw [←affineDegree_span_singleton hr.ne_zero,ordinary_coeff hi',ordinary_coeff hd]
  norm_num [Nat.factorial] at h₃ ⊢
  linarith only [h₃]

theorem section_tight {R : MvPolynomial (Fin 3) E} {n c : ℕ} (hr : R ≠ 0) (hc : (c:ℚ) ≤ R.totalDegree) (hc' : c ≤ n/100) :
    99*c*(n:ℚ)^2/200 ≤ (affineHilbertFunction (Ideal.span {R}) n:ℚ) := by
  have h₁ : (100:ℚ)*c ≤ n := by exact_mod_cast (show 100*c ≤ n by omega)
  have h₀ := Nat.cast_nonneg (α:=ℚ) c
  by_cases hh : n < R.totalDegree
  · refine le_trans ?_ (Nat.cast_le.mpr (section_full hr hh))
    rw [choose3]
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (n:ℚ)),sq_nonneg (n:ℚ), Nat.cast_nonneg (α:=ℚ) n, pow_nonneg (Nat.cast_nonneg (α:=ℚ) n) 3]
  rw [affineHilbertFunction_span_singleton hr (by omega : R.totalDegree ≤ n),
    Nat.card_fin,choose3,choose3,Nat.cast_sub (by omega : R.totalDegree ≤ n)]
  have h₂ : (R.totalDegree:ℚ) ≤ n := by exact_mod_cast le_of_not_gt hh
  have he : ((n:ℚ)-R.totalDegree+1)*(n-R.totalDegree+2)*(n-R.totalDegree+3)
      ≤ ((n:ℚ)-c+1)*(n-c+2)*(n-c+3) := by
    gcongr <;> first | apply mul_nonneg <;> linarith | linarith
  have ha : 0 ≤ (n:ℚ)-100*c := by linarith
  have hn := Nat.cast_nonneg (α:=ℚ) n
  linarith only [he, mul_nonneg (mul_nonneg h₀ hn) ha, mul_nonneg h₀ ha,
    sq_nonneg (c:ℚ),pow_nonneg h₀ 3,h₀]

def SpanFits (v r : ℕ) (a b : ℚ) : Prop :=
    (181 ≤ v ∧ 77870 ≤ r ∧ b ≤ 13650*a) ∨
    (175 ≤ v ∧ 77965 ≤ r ∧ b ≤ 13200*a) ∨
    (159 ≤ v ∧ 78220 ≤ r ∧ b ≤ 12100*a) ∨
    (97 ≤ v ∧ 80110 ≤ r ∧ b ≤ 7500*a) ∨
    (55 ≤ v ∧ 78000 ≤ r ∧ b ≤ 4200*a) ∨
    (25 ≤ v ∧ 92050 ≤ r ∧ b ≤ 2200*a)
theorem sweep_window {a b : ℚ} {m : ℕ}
    (ha : 0 < a) (ha' : a ≤ 1900000) (hm : a ≤ 248*m)
    (hb : 40000 ≤ b) (hx : SpanFits v r a b) :
    ∃ n c k j : ℕ, 2*n ≤ k*v ∧ k+j ≤ r ∧ j ≤ 37000 ∧ c ≤ m ∧ c ≤ n/4 ∧
      (n:ℚ)*a < j*b ∧ ((n:ℚ)*b+1 < c*(n:ℚ)^2/3 ∨
        c ≤ n/100 ∧ (n:ℚ)*b+1 < 99*c*(n:ℚ)^2/200) := by
  have hmin : 77250 ≤ r := by rcases hx with h|h|h|h|h|h <;> omega
  by_cases hhi : 850*a ≤ b
  · rcases hx with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
    · by_cases hmid : 5000*a ≤ b
      · refine ⟨6852300,min m 68523,75717,1371,by omega,by omega,by decide,
          min_le_left _ _,by omega,?_,?_⟩
        · push_cast;linarith
        right
        refine ⟨by omega,?_⟩
        rcases le_total m 68523 with h|h
        · rw [min_eq_left h];push_cast;linarith
        rw [min_eq_right h];push_cast;linarith
      · refine ⟨2510000,min m 25100,27735,2953,by omega,by omega,by decide,
          min_le_left _ _,by omega,?_,?_⟩
        · push_cast;linarith
        right
        refine ⟨by omega,?_⟩
        rcases le_total m 25100 with h|h
        · rw [min_eq_left h];push_cast;linarith
        rw [min_eq_right h];push_cast;linarith
    · by_cases hmid : 5000*a ≤ b
      · refine ⟨6626400,min m 66264,75731,1326,by omega,by omega,by decide,
          min_le_left _ _,by omega,?_,?_⟩
        · push_cast;linarith
        right
        refine ⟨by omega,?_⟩
        rcases le_total m 66264 with h|h
        · rw [min_eq_left h];push_cast;linarith
        rw [min_eq_right h];push_cast;linarith
      · refine ⟨2510000,min m 25100,28686,2953,by omega,by omega,by decide,
          min_le_left _ _,by omega,?_,?_⟩
        · push_cast;linarith
        right
        refine ⟨by omega,?_⟩
        rcases le_total m 25100 with h|h
        · rw [min_eq_left h];push_cast;linarith
        rw [min_eq_right h];push_cast;linarith
    · by_cases hmid : 5000*a ≤ b
      · refine ⟨6074200,min m 60742,76406,1215,by omega,by omega,by decide,
          min_le_left _ _,by omega,?_,?_⟩
        · push_cast;linarith
        right
        refine ⟨by omega,?_⟩
        rcases le_total m 60742 with h|h
        · rw [min_eq_left h];push_cast;linarith
        rw [min_eq_right h];push_cast;linarith
      · refine ⟨2510000,min m 25100,31573,2953,by omega,by omega,by decide,
          min_le_left _ _,by omega,?_,?_⟩
        · push_cast;linarith
        right
        refine ⟨by omega,?_⟩
        rcases le_total m 25100 with h|h
        · rw [min_eq_left h];push_cast;linarith
        rw [min_eq_right h];push_cast;linarith
    · by_cases hmid : 5000*a ≤ b
      · refine ⟨3765000,min m 37650,77629,754,by omega,by omega,by decide,
          min_le_left _ _,by omega,?_,?_⟩
        · push_cast;linarith
        right
        refine ⟨by omega,?_⟩
        rcases le_total m 37650 with h|h
        · rw [min_eq_left h];push_cast;linarith
        rw [min_eq_right h];push_cast;linarith
      · refine ⟨2510000,min m 25100,51753,2953,by omega,by omega,by decide,
          min_le_left _ _,by omega,?_,?_⟩
        · push_cast;linarith
        right
        refine ⟨by omega,?_⟩
        rcases le_total m 25100 with h|h
        · rw [min_eq_left h];push_cast;linarith
        rw [min_eq_right h];push_cast;linarith
    · by_cases hmid : 2400*a ≤ b
      · refine ⟨2108400,min m 21084,76670,879,by omega,by omega,by decide,
          min_le_left _ _,by omega,?_,?_⟩
        · push_cast;linarith
        right
        refine ⟨by omega,?_⟩
        rcases le_total m 21084 with h|h
        · rw [min_eq_left h];push_cast;linarith
        rw [min_eq_right h];push_cast;linarith
      · refine ⟨1204800,min m 12048,43811,1418,by omega,by omega,by decide,
          min_le_left _ _,by omega,?_,?_⟩
        · push_cast;linarith
        right
        refine ⟨by omega,?_⟩
        rcases le_total m 12048 with h|h
        · rw [min_eq_left h];push_cast;linarith
        rw [min_eq_right h];push_cast;linarith
    · refine ⟨1104400,min m 11044,88352,1300,by omega,by omega,by decide,
        min_le_left _ _,by omega,?_,?_⟩
      · push_cast;linarith
      right
      refine ⟨by omega,?_⟩
      rcases le_total m 11044 with h|h
      · rw [min_eq_left h];push_cast;linarith
      rw [min_eq_right h];push_cast;linarith
  let t := min 163000 ⌊9220*b/a⌋₊
  have ht : t ≤ 163000 := min_le_left _ _
  have hta : (t:ℚ)*a ≤ 9220*b :=
    (le_div_iff₀ ha).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
      (Nat.floor_le (by have : 0 < b := (by linarith); positivity)))
  have hlo : 193 ≤ (t:ℚ) := by
    have hh : (193:ℚ) ≤ 9220*b/a := (le_div_iff₀ ha).mpr (by linarith)
    exact_mod_cast (le_min (by decide : 193 ≤ 163000) (Nat.le_floor hh))
  have hm' : 3*b+3 < 4*(t:ℚ)*m ∧ 3*b+3 < 4*(t:ℚ)*t := by
    have hx := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) t)
    rcases le_total 163000 ⌊9220*b/a⌋₊ with hh|hh
    · have he : (t:ℚ) = 163000 := by rw [show t = 163000 from min_eq_left hh];norm_num
      rw [he] at hx ⊢
      constructor <;> linarith
    have hh' := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (9220*b/a))
    rw [show ⌊9220*b/a⌋₊ = t from (min_eq_right hh).symm] at hh'
    have hta' := mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α:=ℚ) t)
    have ht' := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℚ) t)
    constructor <;> linarith
  refine ⟨4*t,min m t,r-37000,37000,?_,by omega,by decide,min_le_left _ _,by omega,?_,?_⟩
  · rcases hx with ⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩
    · exact le_trans (by omega : 2*(4*t) ≤ 39990*181) (Nat.mul_le_mul (by omega) h₁)
    · exact le_trans (by omega : 2*(4*t) ≤ 40060*175) (Nat.mul_le_mul (by omega) h₁)
    · exact le_trans (by omega : 2*(4*t) ≤ 40360*159) (Nat.mul_le_mul (by omega) h₁)
    · exact le_trans (by omega : 2*(4*t) ≤ 42400*97) (Nat.mul_le_mul (by omega) h₁)
    · exact le_trans (by omega : 2*(4*t) ≤ 40750*55) (Nat.mul_le_mul (by omega) h₁)
    exact le_trans (by omega : 2*(4*t) ≤ 52800*25) (Nat.mul_le_mul (by omega) h₁)
  · push_cast; linarith
  left
  have hc : 3*b+3 < 4*(t:ℚ)*(min m t:ℕ) := by
    rcases le_total m t with h|h
    · rw [min_eq_left h];exact hm'.1
    rw [min_eq_right h];exact hm'.2
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hlo,mul_lt_mul_of_pos_left hc (show (0:ℚ)<t by linarith)]

theorem tangent_wide [CharP E 2130706433] [Infinite E] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hi : I.IsPrime) (hd : dim I = 2)
    (hip : I ≤ P) (ht : Tangent D I) (hr : Prime R) (hm : R ∈ I)
    (hr' : pderiv 3 R ≠ 0) (h₀ : R.totalDegree ≤ 248)
    (hh : H ∈ I) (hh' : pderiv 3 H ∉ I)
    (ha : affineDegree I ≤ 1900000)
    (hz : 40000 ≤ affineDegree P) (hx : SpanFits v r (affineDegree I) (affineDegree P))
    (hs : v ≤ s) : Tangent D P := by
  have he := Projection.base_dim hi hd hh hh'
  have hb : (Projection.base I).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨p,hp,hp'⟩ := Projection.prime_surface hb he
  have hp₀ : Projection.lower E p ∈ I := by
    change p ∈ Projection.base I
    rw [hp'];exact Ideal.mem_span_singleton_self _
  have hp₁ : Projection.lower E p ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
  have hbound : affineDegree I ≤ 248*p.totalDegree := by
    apply (sweep_joint_degree hd hr hm (Projection.independent hp₁ (Projection.lower_degree3 _) hr') hp₀).trans
    exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
      (by positivity) (by norm_num)
  obtain ⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩ :=
    sweep_window (affineDegree_pos hi.ne_top) ha hbound hz hx
  have hne : T.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty] at hh
    apply h.excess
    exact load_unit h.dim_eq (by rw [hh,card_empty,Nat.cast_zero]; positivity)
  obtain ⟨z,hz⟩ := hne
  have hsmall := curve_section_bound h.prime h.dim_eq (h.sites z hz) n
  have hlarge : (n:ℚ)*affineDegree P+1 <
      (affineHilbertFunction (Ideal.span {p}) n:ℚ) := by
    rcases hspace with h₀|⟨hd₀,h₀⟩
    · exact h₀.trans_le (section_min hp.ne_zero (Nat.cast_le.mpr hm') hn')
    exact h₀.trans_le (section_tight hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
  rw [affineDegree,show (affineHilbertPolynomial P).natDegree = 1 from h.dim_eq] at hlarge
  norm_num [Nat.factorial] at hlarge
  rw [←hp'] at hlarge
  have hrank := ((Nat.cast_le.mpr (Projection.base_bound P n) :
      (affineHilbertFunction (Projection.base P) n:ℚ) ≤ affineHilbertFunction P n).trans
      hsmall).trans_lt hlarge
  have hsub : Projection.base I ≤ Projection.base P := fun _ hg => hip hg
  obtain ⟨g,hg,hg',hdg⟩ := shrink_section hsub (Nat.cast_lt.mp hrank)
  let L := Projection.lower E g
  have hdg' : L.totalDegree ≤ n := (totalDegree_rename_le _ _).trans hdg
  have hcost : Tariff B s v L k := by
    have hk : 2*n ≤ k*s := hn.trans (Nat.mul_le_mul_left k hs)
    have hk' : 2*n ≤ k*v := hn
    constructor
    · rw [h.speeds.first]
      exact WeightCap.of_total (by omega)
    rw [h.speeds.second]
    have hcap : WeightCap (fun i : Fin 3 => i.val) (g.totalDegree*2) g :=
      weight_ordinary (k:=2) (fun i : Fin 3 => show i.val ≤ 2 by omega) g
    apply (hcap.mono (show g.totalDegree*2 ≤ k*v by omega)).substitute (Projection.lower E).toRingHom
    · intro x
      change WeightCap Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
      rw [rename_C];exact WeightCap.const _
    intro i
    change WeightCap Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
    rw [rename_X];exact WeightCap.var _
  have hc' : Still D P j₁ L := h.still hcost (t:=1) (by decide) (by omega)
    (fun z hz => thick_one.mpr (h.sites z hz L hg)) hc.samples hc.deriv
  apply trace_tangent hi hd hip h.prime h.dim_eq ht (show L ∉ I from hg') hc' (by omega)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
    (affineDegree_pos hi.ne_top).le) ht'

end Aster71.Trace
end
end UnitSlateord7_8

section UnitSlateord7_7
-- SweepSmall
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P : Ideal (MvPolynomial Coord E)}
  {F G : MvPolynomial Coord E} {s v l r : ℕ} {i : Coord} {w : Set Coord}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}

theorem tangent_lower [CharP E 2130706433] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hz : affineDegree P ≤ 40000)
    (hs : 25 ≤ s) (hv : 25 ≤ v) (hf : 77250 ≤ r) (hl : l ≤ r)
    (hj : Set.InjOn (fun z => j z 0) (T : Set K)) : Tangent D P := by
  have hmany : 1 < T.card := by
    by_contra! h'
    apply h.excess
    have he : 1 ≤ (r:ℚ)/l := by
      rw [le_div_iff₀ (by exact_mod_cast h.speeds.pos),one_mul]
      exact_mod_cast hl
    exact load_unit h.dim_eq ((show (T.card:ℚ) ≤ 1 by exact_mod_cast h').trans he)
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hmany
  have hm : j x 0 ≠ j y 0 := fun he => hne (hj hx hy he)
  have hu : ∀ w : Finset Coord, ∀ g ∈ supported E (insert 0 (w:Set Coord)), g ∈ P → D g ∈ P := by
    intro w
    induction w using Finset.induction_on with
    | empty =>
      intro g hg hgp
      rw [Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord) = {0} by ext; simp] at hg
      rw [base_vanish h.prime (h.sites _ hx) (h.sites _ hy) hm hg hgp,map_zero]
      exact Ideal.zero_mem _
    | @insert i w hi ih =>
      rw [coe_insert,Set.insert_comm]
      by_cases hed : i = 0
      · subst i
        simpa using ih
      let u := insert (0:Coord) (w:Set Coord)
      have hw₀ : (0:Coord) ∈ u := Set.mem_insert _ _
      have hi' : i ∉ u := by simp [u,hi,hed]
      obtain ⟨g,hg,hwg,hg₀,hdg⟩ := on_pair h.prime h.dim_eq (h.sites _ hx) hz hed
      obtain ⟨f,hf',hfw,hfd,hfp⟩ :=
        pair_rel h.prime (h.sites _ hx) (h.sites _ hy) hm hwg hg hg₀ hdg
      have hd := h.impose hc hf' (k:=9600) (n:=2) (by omega) (by omega) (by omega)
      have hh : f ∈ supported E (insert i u) :=
        supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
      exact insert_variable h.prime ih hi' hh hf' hfp (hd 1 (by decide))
  intro g hg
  exact hu univ g (mem_supported.mpr (by simp)) hg

end Aster71.Trace
end
end UnitSlateord7_7

section UnitSlateord7_22
-- SweepPersist

set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}

namespace Trace
def pulse (v : ℕ) := if 181 ≤ v then 78024 else if 175 ≤ v then 78116 else if 159 ≤ v then 78373 else if 97 ≤ v then 80258 else if 55 ≤ v then 84155 else 92206
def bound (v : ℕ) := if 181 ≤ v then 13650 else if 175 ≤ v then 13200 else if 159 ≤ v then 12100 else if 97 ≤ v then 7500 else if 55 ≤ v then 4200 else 2200
theorem base_pulse (v : ℕ) : 77250 ≤ pulse v ∧ pulse v ≤ 92206 := by
  unfold pulse
  split_ifs <;> omega

theorem use_pulse {v : ℕ} {a b : ℚ} (hv : 25 ≤ v) (he : b ≤ (bound v:ℚ)*a) :
    SpanFits v (pulse v) a b := by
  unfold bound at he
  unfold pulse
  split
  · rename_i h
    rw [ite_eq_left h] at he
    exact Or.inl ⟨h,by decide,by simpa using he⟩
  rename_i ha₁
  rw [ite_eq_right ha₁] at he
  right
  split
  · rename_i h
    rw [ite_eq_left h] at he
    exact Or.inl ⟨h,by decide,by simpa using he⟩
  rename_i ha₀
  rw [ite_eq_right ha₀] at he
  right
  split
  · rename_i h
    rw [ite_eq_left h] at he
    exact Or.inl ⟨h,by decide,by simpa using he⟩
  rename_i h₀
  rw [ite_eq_right h₀] at he
  right
  split
  · rename_i h
    rw [ite_eq_left h] at he
    exact Or.inl ⟨h,by decide,by simpa using he⟩
  rename_i h
  rw [ite_eq_right h] at he
  split
  · rename_i h'
    rw [ite_eq_left h'] at he
    exact Or.inr (Or.inl ⟨h',by decide,by simpa using he⟩)
  rename_i h'
  rw [ite_eq_right h'] at he
  exact Or.inr (Or.inr ⟨hv,by decide,by simpa using he⟩)

theorem degree_budget {v : ℕ} :
    75298*494 ≤ (pulse v-75298)*bound v := by
  unfold pulse bound
  split_ifs <;> decide
/-- The residual plane after fixing the degree-nine factor has slope at most 170.
The determinant charge can use this smaller degree. -/
def slim (s v : ℕ) := if s ≤ 170 ∧ 55 ≤ v ∧ v < 97 then 78346 else pulse v
theorem slim_base (s v : ℕ) : 77250 ≤ slim s v ∧ slim s v ≤ 92206 := by
  unfold slim
  split
  · decide
  exact base_pulse _
theorem slim_span {s v : ℕ} {a b : ℚ} (hv : 25 ≤ v) (he : b ≤ (bound v:ℚ)*a) :
    SpanFits v (slim s v) a b := by
  unfold slim
  split
  · rename_i h
    have hu : bound v = 4200 := by unfold bound;split_ifs <;> omega
    rw [hu] at he
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.1,by decide,by simpa using he⟩))))
  exact use_pulse hv he
theorem slim_budget {s v : ℕ} (hs : s ≤ 494) : 75298*s ≤ (slim s v-75298)*bound v := by
  unfold slim
  split
  · have hu : bound v = 4200 := by unfold bound;split_ifs <;> omega
    rw [hu]; omega
  exact (Nat.mul_le_mul_left _ hs).trans degree_budget

end Trace

open Trace in
theorem Trace.long_fit [CharP E 2130706433] {c₀ : ℕ} (h : Trace B₀ D T j₀ l s v₀ c₀)
    {i : Coord} (hjet : JetData f ι u d j₀ T i n) (h₀ : M.value = 0)
    (hreg : ∀ z ∈ T, M.Regular d (j₀ z))
    (h₁ : M.Small B₀.S s) (h₂ : M.Small B₀.T v₀)
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n) (hmax : r.surface ≤ 75298)
    (hs : v₀ ≤ s) (hv : 25 ≤ v₀) (hq : 77250 ≤ c₀ ∧ c₀ ≤ 92206)
    (hs' : 75298*s ≤ (c₀-75298)*bound v₀)
    (hspan : ∀ a b : ℚ, b ≤ (bound v₀:ℚ)*a → SpanFits v₀ c₀ a b) (hl : l ≤ 49584)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 1900000) (hle : G ≤ D)
    (ht : Tangent (M.differential d) G)
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 248)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G)
    (hcheck : M.check d b ι u n r.x ∉ G) :
    M.check d b ι u n r.x ∈ D ∧
      Tangent (M.differential d) D := by
  let H := M.check d b ι u n r.x
  obtain ⟨hb,hx,hx',_⟩ := hr.bounds
  have h' : b.d ≤ r.x := by omega
  have hfee : Tariff B₀ s v₀ H (r.wt b.d) :=
    ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
  have hc := Motion.controlled h₁ h₂ hreg
  have hc' := hr.charges.1
  generalize hδ : (18809:ℕ) = δ at hc' hb
  let t := r.x-δ
  have ht' : 0 < t := by unfold t;omega
  
  have hlen : (c₀-75298)*t < 2130706433 := by
    have ht₀ : t ≤ 37236 := by unfold t;omega
    exact lt_of_le_of_lt (Nat.mul_le_mul (show c₀-75298 ≤ 17000 by omega) ht₀) (by decide)
  have hw : r.wt b.d ≤ 75298*t :=
    hc'.le.trans (Nat.mul_le_mul_right t hmax)
  have hstill : Still (M.differential d) D ((c₀-75298)*t) H :=
    h.still hfee ht' (by
      have he : 75298*t+(c₀-75298)*t=t*c₀ := by
        rw [← Nat.add_mul,Nat.add_sub_of_le (show 75298 ≤ c₀ by omega),Nat.mul_comm]
      rw [←he]
      exact Nat.add_le_add_right hw _) (hjet.check hreg h₀ b hδ (by omega) hn)
      (fun z hz => Tangent.thickened (hreg z hz).velocity _) hc.deriv
  have htotal : 0 < (c₀-75298)*t := Nat.mul_pos (by omega) ht'
  refine ⟨by simpa using hstill 0 htotal,?_⟩
  by_cases hz : affineDegree D ≤ 40000
  · exact h.tangent_lower hc hz (hv.trans hs) hv (by omega) (by omega) hjet.values
  by_cases hmid : affineDegree D ≤ (bound v₀:ℚ)*affineDegree G
  · exact h.tangent_wide hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
      (le_of_not_ge hz) (hspan _ _ hmid) hs
  refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
  have hcost : H.totalDegree ≤ (c₀-75298)*t*bound v₀ := by
    have hh := hfee.first
    rw [h.speeds.first] at hh
    exact (total_of_cap hh).trans ((Nat.mul_le_mul_right s hw).trans (by
      have hbudget := Nat.mul_le_mul_right t hs'
      rw [Nat.mul_right_comm 75298 s, Nat.mul_right_comm (c₀-75298) (bound v₀)] at hbudget
      exact hbudget))
  calc
    _ ≤ (((c₀-75298)*t*bound v₀:ℕ):ℚ)*affineDegree G :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
    _ = (((c₀-75298)*t:ℕ):ℚ)*((bound v₀:ℚ)*affineDegree G) := by push_cast;ring
    _ < _ := mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by exact_mod_cast htotal)

open Trace in
theorem Trace.wide_long [CharP E 2130706433] (h : Trace B₀ D T j₀ l s v₀ (pulse v₀))
    {i : Coord} (hjet : JetData f ι u d j₀ T i n) (h₀ : M.value = 0)
    (hreg : ∀ z ∈ T, M.Regular d (j₀ z))
    (h₁ : M.Small B₀.S s) (h₂ : M.Small B₀.T v₀)
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n) (hmax : r.surface ≤ 75298)
    (hs : v₀ ≤ s) (hv : 25 ≤ v₀) (hs' : s ≤ 494) (hl : l ≤ 49584)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 1900000) (hle : G ≤ D)
    (ht : Tangent (M.differential d) G)
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 248)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G)
    (hcheck : M.check d b ι u n r.x ∉ G) :
    M.check d b ι u n r.x ∈ D ∧
      Tangent (M.differential d) D  :=
  h.long_fit hjet h₀ hreg h₁ h₂ hr hn hmax hs hv (base_pulse v₀)
    ((Nat.mul_le_mul_left _ hs').trans degree_budget) (fun _ _ => use_pulse hv)
    hl hp hd hgd hle ht hU hU' hU'' hdeg hR hR' hcheck

open Trace in
theorem Trace.slim_long [CharP E 2130706433] (h : Trace B₀ D T j₀ l s v₀ (slim s v₀))
    {i : Coord} (hjet : JetData f ι u d j₀ T i n) (h₀ : M.value = 0)
    (hreg : ∀ z ∈ T, M.Regular d (j₀ z))
    (h₁ : M.Small B₀.S s) (h₂ : M.Small B₀.T v₀)
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n) (hmax : r.surface ≤ 75298)
    (hs : v₀ ≤ s) (hv : 25 ≤ v₀) (hs' : s ≤ 494) (hl : l ≤ 49584)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 1900000) (hle : G ≤ D)
    (ht : Tangent (M.differential d) G)
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 248)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G)
    (hcheck : M.check d b ι u n r.x ∉ G) :
    M.check d b ι u n r.x ∈ D ∧
      Tangent (M.differential d) D  :=
  h.long_fit hjet h₀ hreg h₁ h₂ hr hn hmax hs hv (slim_base s v₀)
    (slim_budget hs') (fun _ _ => slim_span hv)
    hl hp hd hgd hle ht hU hU' hU'' hdeg hR hR' hcheck

end Aster71
end
end UnitSlateord7_22

section UnitSlateord7_23
-- SweepPrices

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Trace

def buffer (v : ℕ) := pulse v * 75298 + 1510 * 104000
def price (v : ℕ) := buffer v + 117790
def cash (v : ℕ) (cut : Bool) := pulse v * 75298 + Shadow.tariffLimit cut * 103300
def fresh (v : ℕ) (cut : Bool) := cash v cut + 117790
theorem fresh_le (v : ℕ) (cut : Bool) : fresh v cut ≤ price v := by
  unfold fresh price cash buffer Shadow.tariffLimit
  split <;> omega

theorem wide_costs (v : ℕ) (cut : Bool) {r : Rate} {l : ℕ} (hc : r.c+1 ≤ 117790) (hm : r.surface ≤ 75298)
    (hprod : (r.c+1)*r.surface+117790 ≤ 7718000000) :
    ((r.c+1:ℚ)/l)*(49000/l) ≤ (cash v cut)/(l:ℚ)^2 ∧
    ((pulse v)/(l:ℚ))*(r.surface/l) + ((r.c+1:ℚ)/l)*((Shadow.tariffLimit cut:ℚ)/l) ≤ (cash v cut)/(l:ℚ)^2 ∧
    (cash v cut)/(l:ℚ)^2 + ((r.c+1:ℚ)/l)*(1/l) ≤ (fresh v cut)/(l:ℚ)^2 := by
  have hh : (r.c:ℚ)+1 ≤ 117790 := by exact_mod_cast hc
  have hv : (r.surface:ℚ) ≤ 75298 := by exact_mod_cast hm
  unfold fresh cash Shadow.tariffLimit pulse
  rw [pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
  refine ⟨div_le_div_of_nonneg_right ?_ (by positivity),
    div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
  · split_ifs <;> push_cast <;> linarith only [hh]
  · by_cases hx : r.c+1 ≤ 103300
    · split_ifs <;> push_cast <;> linarith only [hv,show (r.c:ℚ)+1 ≤ 103300 by exact_mod_cast hx]
    have hu : 103300*r.surface ≤ (r.c+1)*r.surface :=
      Nat.mul_le_mul_right _ (by omega)
    have hm' : (r.surface:ℚ) ≤ 74750 := by
      exact_mod_cast (show r.surface ≤ 74750 by omega)
    split_ifs <;> push_cast <;> linarith only [hh,hm']
  · push_cast; linarith only [hh]

end Aster71.Trace
end
end UnitSlateord7_23

section UnitSlateord7_21
-- SweepCurve

set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

theorem Trace.wide_closed (h : Trace B₀ D T j₀ l s v₀ (Trace.pulse v₀))
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hlaw : R ∈ D) (hsep : pderiv 3 R ∉ D)
    (hreg : ∀ z ∈ T, (scalarMotion d R).Regular d (j₀ z))
    (hsp : (scalarMotion d R).Small B₀.T v₀)
    (htan : Tangent ((scalarMotion d R).differential d) D)
    (hsing : (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∈ D)
    (haux : ∃ S ∈ D, active S 2 ∧ ∀ z ∈ T, eval (j₀ z) (pderiv 2 S) ≠ 0)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 0 < v₀) (hl : l ≤ 49584) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : Trace.Cut k D ((scalarMotion d R).differential d) ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 0) :
    False := by
  have hpay := (Trace.base_pulse v₀).1
  have hl' := h.speeds.pos
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point D h.prime
  have hD : φ (scalarMotion d R).D ≠ 0 := by
    have h₀ : φ (pderiv 3 R) ≠ 0 := hsep
    simpa only [scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh htan hD (by rw [scalar_rate,map_mul])
  have hm : ∀ a, φ (MvPolynomial.X 0) ≠ baseMap φ a := by
    intro a ha'
    have hx : MvPolynomial.X 0 - C a ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker,map_sub]
      exact sub_eq_zero.mpr ha'
    have he (z : K) (hz : z ∈ T) : j₀ z 0 = a := by
      have h' := h.sites z hz _ hx
      rwa [aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
    have ht : T.card ≤ 1 := card_le_one.mpr fun z hz y hy => hjet.values hz hy
      ((he z hz).trans (he y hy).symm)
    refine h.excess (load_unit h.dim_eq ?_)
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (show T.card*l ≤ (Trace.pulse v₀) from
      (Nat.mul_le_mul_right l ht).trans (by omega))
  obtain ⟨hd',hx,_⟩ := hr.bounds
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.pair (b:=b) hjet.constant hjet.unit
    hjet.char hjet.fresh hm (by omega : b.d < r.x) (by omega : 2*r.x ≤ n)
    (RingHom.mem_ker.mp hsing)
  let g : Reconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x :=
    ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hs : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (g.orbit.lower i)
  have hg := g.covered (lifted E) hbase hjet rfl hreg hs h.sites
    hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 1 (4*L) := by
    refine g.orbit_rank hbase hι hd hjet.fresh hchar hr hn hn' hsp
      (fun i hi' => by rw [hi];omega) hv hlaw hR hcut h.dim_eq
      (e:=2*L) (by change L<2*L;linarith) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j₀ z) 1 t := by
    obtain ⟨S,hS,hA,hV⟩ := haux
    refine Trace.regular_curve h.prime h.dim_eq (h.sites z hz) hlaw ?_ hS hA (hV z hz)
    have hi' := (hreg z hz).unit
    change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R * MvPolynomial.pderiv 3 R) ≠ 0 at hi'
    rw [map_mul] at hi'
    exact left_ne_zero_of_mul hi'
  have hm' := hg.mass h.prime h.dim_eq (by decide) he hu
    (b:=45*L) (by
      norm_num [Nat.factorial]
      linarith only [hp])
  apply h.excess
  refine cap_mono hm' (fun _ => le_rfl) ?_
  obtain ⟨w,hw⟩ := h3
  have hw' : 0 < w := by omega
  have hbase' : L * (w:ℚ)^1 ≤ coeff (B₀.chart E) (RingHom.ker φ) 1 := by
    apply Box.grow_coeff hw' _ _ h.dim_eq
    · exact fun i => (Nat.mul_le_mul_right _ (show w ≤ l*v₀ from
        (show w ≤ l by omega).trans (Nat.le_mul_of_pos_right l hv))).trans (ha i)
    intro i
    rw [hi,mul_comm]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rw [←hw]
    exact (Nat.le_mul_of_pos_right l hv).trans hb
  have hpp : 0 < Trace.pulse v₀ := by omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
  rw [pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
  push_cast
  have hx := mul_le_mul_of_nonneg_right (show (77250:ℚ) ≤ Trace.pulse v₀ by exact_mod_cast hpay)
    (show 0 ≤ L*(w:ℚ) by positivity)
  linarith only [hx,show 0 < L*(w:ℚ) by positivity]

end Aster71
end
end UnitSlateord7_21

section UnitSlateord7_20
-- SweepCap
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

theorem Trace.wide_cap [CharP E 2130706433]
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75298) (hl : l ≤ 49584) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : v₀ ≤ s) (hv : 25 ≤ v₀) (hs' : s ≤ 494)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 1900000)
    (ht : Tangent ((scalarMotion d R).differential d) G)
    (h₁ : (scalarMotion d R).Small B₀.S s) (h₂ : (scalarMotion d R).Small B₀.T v₀)
    (hreg : ∀ z ∈ T, (scalarMotion d R).Regular d (j₀ z))
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 248)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G)
    (hV : V ∉ Ideal.span {U}) (hV' : V ∈ G)
    (hRk : ShortEq k R) (hUk : ShortEq k U) (hVk : ShortEq k V)
    (hL : ∀ z ∈ T, eval (j₀ z) L ≠ 0)
    (haux : ∃ S ∈ G, active S 2 ∧ ∀ x, eval x L ≠ 0 → eval x (pderiv 2 S) ≠ 0)
    (hsep : Shadow.Isolated d G R U V L)
    (hcheck : (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ G) :
    RateCap (B₀.chart E) G T j₀ (fun _ => 1) 1 ((Trace.pulse v₀)/(l:ℚ)) := by
  have hpos : 0 < Trace.pulse v₀ := lt_of_lt_of_le (by decide) (Trace.base_pulse v₀).1
  intro D hle hprime hdim
  let U₁ := incident D T j₀
  have hY : U₁ ⊆ T := incident_sub
  have hj := hjet.sub hY (le_refl 3)
  rw [←load_incident]
  by_contra hex
  have h : Trace B₀ D U₁ j₀ l s v₀ (Trace.pulse v₀) :=
    ⟨hprime,hdim,he,hj.inj,fun z hz => (mem_incident.mp hz).2,by simpa using hex⟩
  have hy : U₁.Nonempty := by
    by_contra! hh
    exact hex (load_unit hdim (by change (U₁.card:ℚ) ≤ _;rw [hh,card_empty,Nat.cast_zero];positivity))
  obtain ⟨y,hy⟩ := hy
  have hz := h.sites y hy
  have hrd : pderiv 3 R ∉ D := by
    intro h'
    have hu : eval (j₀ y) (pderiv 3 R * pderiv 3 R) ≠ 0 := (hreg y (hY hy)).unit
    rw [map_mul,←aeval_eq_eval,hz _ h',zero_mul] at hu
    exact hu rfl
  have hld : L ∉ D := fun h' => hL _ (hY hy) (by rw [←aeval_eq_eval];exact hz _ h')
  have hreg' := fun z hz => hreg z (hY hz)
  obtain ⟨hc,hc'⟩ := h.wide_long hj rfl hreg' h₁ h₂ hr (by omega) hmax hs hv hs' hl hp hd hgd hle
    ht hU hU' hU'' hdeg hR hR' hcheck
  obtain ⟨Z₀,hZ,hZ',hZ''⟩ := haux
  refine h.wide_closed hj (hle hR) hrd hreg' h₂ hc' hc
    ⟨Z₀,hle hZ,hZ',fun z hz => hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
    he.index hl h3 he.second (by intro i;rwa [he.first,mul_one]) he.vertical hRk ?_
  intro J hjp hjd hgen hcheck' hjt
  have hju := hgen _ (hle hU') hUk
  have hjv := hgen _ (hle hV') hVk
  have hjdim := prime_second hU hju hV hjv
  by_contra! hdim'
  have hjg := hsep J hjp (by omega) (hgen _ (hle hR) hRk) (fun h' => hrd (hjd h'))
    hjt hju hjv (fun h' => hld (hjd h'))
  exact hcheck (hjg hcheck')

end Aster71
end
end UnitSlateord7_20

section UnitSlateord7_19
-- SweepBand

set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

variable {b₀ w₀ w₁ : ℕ}

theorem Trace.wide_trim [CharP E 2130706433]
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75298) (hl : l ≤ 49584) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : v₀ ≤ s) (hv : 25 ≤ v₀) (hs' : s ≤ 494)
    (hh : Heavy B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 49000)
    (hU : Prime U) (hU' : U ∈ G) (hi : 3 ∈ U.vars)
    (hu : Law U 3 b₀ w₀) (hb : 2*(b₀-1) ≤ s) (hb' : b₀ ≤ 248) (hw : w₀ ≤ 107) (hws : 33*v₀ ≤ 20*s+19) (hwv : 2*(w₀-3)+1 ≤ v₀)
    (hV : V ∉ Ideal.span {U}) (hVd : V.totalDegree ≤ 7652) (hVw : WeightCap Fin.val 3284 V)
    {cut : Bool} (hcut : cut → 125 ≤ v₀ ∧ 338 ≤ s ∧ V.totalDegree ≤ 280 ∧ WeightCap Fin.val 119 V)
    (hVz : ∀ z ∈ T, eval (j₀ z) V = 0)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G) (hreg : ∀ z ∈ T, eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hLaw : Law R 3 b₀ w₁) (hw' : 2*(w₁-3)+1 ≤ v₀)
    (hRk : ShortEq k R) (hUk : ShortEq k U) (hVk : ShortEq k V) :
    Cap (load G T j₀ (fun _ => 1)) 2 (((Trace.cash v₀ cut)/(l:ℚ)^2)*coeff (B₀.chart E) G 2) := by
  have hc : r.c+1 ≤ 117790 := by have := hr.tight;omega
  have h₁ : (scalarMotion d R).Small B₀.S s := by
    rw [he.first];exact hLaw.first he.ordinary hb
  have h₂ : (scalarMotion d R).Small B₀.T v₀ := by
    rw [he.second];exact hLaw.second hw'
  have hreg' (z : K) (hz : z ∈ T) : (scalarMotion d R).Regular d (j₀ z) :=
    (hjet.aligned z hz).full_regular (by rw [←aeval_eq_eval];exact hh.sites z hz R hR) (hreg z hz)
  have hmem : V ∈ G := hh.contains (he.ordinary_charge V)
    (t:=1) (by decide) (by omega)
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval];exact hVz z hz))
  have hdeg := hu.ordinary.trans hb'
  have ht := hh.wide_implies_tangent he (p:=2130706433) (by decide) (by decide)
    hLaw hb hw' hjet.aligned hreg hR hR' (by omega) hU' hU (by omega) ⟨V,hV,hVd,hVz⟩
  have hcheck : (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ G := by
    intro h'
    have hstable : Stable G T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R 49000 :=
      ⟨hh,hjet,hR,hR',hreg',h₁,h₂,ht,h'⟩
    exact hstable.closed (by decide) hι hd' hchar hr hn hn' he.index hl h3 he.second
      (by intro i;rwa [he.first,mul_one]) he.vertical hRk
      (chart_two hU' hUk hU hV hmem (Or.inl hVk))
  obtain ⟨L,hL,hcost,haux,hsep⟩ := Shadow.split_wide hh.prime hh.dim_eq hR hR' ht he (hv.trans hs) hs' hv
    hU hi hu hb (by omega) hw hws hwv hV hVd hVw hcut hU' hmem
  have hgd : affineDegree G ≤ 1900000 := by
    refine (joint_degree hh.dim_eq hU hU' hV hmem).trans ?_
    exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide : 248*7652 ≤ 1900000)
  have hpd := active_partial (hdeg.trans_lt (by decide : 248 < 2130706433)) hi
  let Y₀ := T.filter (fun z => eval (j₀ z) L ≠ 0)
  have hy : Y₀ ⊆ T := filter_subset _ _
  have hj := hjet.sub hy (le_refl 3)
  have hreg₁ := fun z hz => hreg' z (hy hz)
  have hyc := Trace.wide_cap hj he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs' hh.prime hh.dim_eq hgd
    ht h₁ h₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
    (L:=L) (fun z hz => (mem_filter.mp hz).2) haux hsep hcheck
  refine cap_mono ?_ (fun _ => le_rfl)
    (mul_le_mul_of_nonneg_right (wide_costs v₀ cut (l:=l) hc hmax hr.charges.2.2.1.le).2.1 (coeff_nonneg hh.dim_eq.le))
  refine hh.curves.discard (d:=2) hh.pos (by decide) le_rfl hh.prime hh.dim_eq hL
    (hcost.allowed he.pos he.horizontal he.vertical) ?_
  by_contra hex
  have hplus : 0 < Trace.pulse v₀ := lt_of_lt_of_le (by decide) (Trace.base_pulse v₀).1
  have hheavy : Heavy B₀ G Y₀ j₀ s v₀ l ((Trace.pulse v₀)/(l:ℚ)) r.surface :=
    ⟨hh.prime,hh.dim_eq,fun z hz => hh.sites z (hy hz),he.pos,he.horizontal,he.vertical,
      by positivity,hyc,hex⟩
  exact hcheck (hheavy.singular hr (by omega) hj hreg₁ rfl h₁ h₂)

end Aster71
end
end UnitSlateord7_19

section UnitSlateord7_3
-- SweepReduced

set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

variable {b₀ w₀ w₁ : ℕ}

theorem JetData.wide_reduced [CharP E 2130706433]
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75298) (hl : l ≤ 49584) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : v₀ ≤ s) (hv : 25 ≤ v₀) (hs' : s ≤ 494)
    (hu : Law U 3 b₀ w₀) (hb : 2*(b₀-1) ≤ s) (hw : 2*(w₀-3)+1 ≤ v₀) (hws : 33*v₀ ≤ 20*s+19)
    (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 248) (hw' : w₀ ≤ 107) (hq : Prime U)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000)
    {cut : Bool} (haux : ∃ V, V ∉ Ideal.span {U} ∧ V.totalDegree ≤ 7652 ∧ WeightCap Fin.val 3284 V ∧
      (cut → 125 ≤ v₀ ∧ 338 ≤ s ∧ V.totalDegree ≤ 280 ∧ WeightCap Fin.val 119 V) ∧
      ShortEq k V ∧ ∀ z ∈ T, eval (j₀ z) V = 0) :
    RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _ => 1) 2 ((Trace.fresh v₀ cut)/(l:ℚ)^2) := by
  obtain ⟨V,hV,hVd,hVw,hcut,hVk,hVz⟩ := haux
  have hc' := hr.bounds.2.2.2.1
  have hc : r.c+1 ≤ 117790 := by have := hr.tight;omega
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hcost,_,hend⟩ := Trace.wide_costs v₀ cut (l:=l) hc hmax hr.charges.2.2.1.le
  intro P hP hprime hdim
  let W₀ := incident P T j₀
  let C₀ := (r.c+1:ℚ)/l
  let A₀ := C₀*(49000/l)
  let M₀ := coeff (B₀.chart E) P 2
  have hm : 0 ≤ M₀ := coeff_nonneg hdim.le
  have hC : 0 ≤ C₀ := by unfold C₀;positivity
  have hW : W₀ ⊆ T := incident_sub
  have hz (z : K) (hw : z ∈ W₀) : j₀ z ∈ zeroLocus E P := (mem_incident.mp hw).2
  have hj := hjet.sub hW (le_refl 3)
  have hcur := ((hj.curve hu hi (by omega : b₀<2130706433) he hb hw hr
    (by omega) (by omega)).restrict hP)
  have hbase := hP (Ideal.mem_span_singleton_self U)
  rw [←load_incident]
  have hdir : (Trace.cash v₀ cut)/(l:ℚ)^2 ≤ (Trace.fresh v₀ cut)/(l:ℚ)^2 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) (by positivity)
  by_cases hh : Cap (load P W₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hh (fun _ => le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
  have hh₀ : Heavy B₀ P W₀ j₀ s v₀ l C₀ 49000 :=
    ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa [A₀,M₀] using hh⟩
  obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ :=
    hh₀.full he hj.aligned (by omega) hu hi (by omega : b₀<2130706433) hbase
  let S₀ := W₀.filter (fun z => eval (j₀ z) (pderiv 3 R) ≠ 0)
  have hS : S₀ ⊆ W₀ := filter_subset _ _
  have hwt : 2*(a-3)+1 ≤ v₀ := by omega
  refine cap_mono ?_ (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hend hm)
  refine hcur.discard (d:=2) hC (by decide) le_rfl hprime hdim hunk (hf.allowed he hb hwt) ?_
  by_cases hex : Cap (load P S₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hex (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
  have hh₁ : Heavy B₀ P S₀ j₀ s v₀ l C₀ 49000 :=
    ⟨hprime,hdim,fun z hz' => hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
      by simpa [A₀,M₀] using hex⟩
  exact Trace.wide_trim (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs'
    hh₁ hq hbase hi hu hb hb' hw' hws hw hV hVd hVw hcut (fun z hz => hVz _ (hW (hS hz))) hmem hunk
    (fun z hz => (mem_filter.mp hz).2) hf hwt (hder.wide_short hd' hU hu' ((hu.ordinary.trans hb').trans (by decide : 248≤275)))
    (hU.wide_short hu' ((hu.ordinary.trans hb').trans (by decide : 248≤275))) hVk

end Aster71
end
end UnitSlateord7_3

section UnitFourthCompare
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E} {δ : Derivation ℤ F F}
  {φ : MvPolynomial Coord E →+* F} {M N : Motion E Coord}
  {T : Finset K} {f : Family} {ι : K →+* E} {u : E}
  {j : K → Coord → E} {B : Box Coord}
  {s v l n y : ℕ} {a : ℚ} {P Q : Ideal (MvPolynomial Coord E)}

def Normal (d : Derivation ℤ E E) (M : Motion E Coord) :=
  M.differential d M.D = M.D * M.R

theorem Orbit.flow_eq (h : Orbit φ M d δ) (g : Orbit φ N d δ) (hv : M.value = N.value)
    (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0) :
    unwind φ M.D (M.flow d) n = unwind φ N.D (N.flow d) n := by
  ext i
  by_cases hi : i < n
  · have hm := Horizontal.recurrence.mp (h.horizontal hc)
    have hn := Horizontal.recurrence.mp (g.horizontal hc)
    induction i with
    | zero =>
      rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_eq_eval_zero]
      rw [unwind_value _ _ _ hi,unwind_value _ _ _ hi,Motion.flow,Motion.flow,hv]
    | succ i ih =>
      have hh : (i+1:F) ≠ 0 := by
        simpa using (map_ne_zero_iff (φ.comp MvPolynomial.C) (RingHom.injective _)).mpr (hc i hi)
      apply mul_left_cancel₀ hh
      rw [← hm i (by omega),← hn i (by omega),ih (by omega)]
  simp only [unwind,Polynomial.ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi)]

open Polynomial in
theorem Orbit.check_iff (h : Orbit φ M d δ) (g : Orbit φ N d δ) (hv : M.value = N.value)
    (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0) (b : f.Basis) (ι : K →+* E) (u : E)
    (hy : b.d ≤ y) (hn : 2*y ≤ n) :
    φ (M.check d b ι u n y) = 0 ↔ φ (N.check d b ι u n y) = 0 := by
  have hh (L₁ : Motion E Coord) (hz : Orbit φ L₁ d δ) :
      Presents φ L₁.D (b.sourceL ι u L₁.D (L₁.flow d) n) (b.sourceR ι u L₁.D (L₁.flow d) n)
        ((translate ι u b.P).map (baseMap φ) -
          (translate ι u b.Q).map (baseMap φ) * unwind φ L₁.D (L₁.flow d) n)
        ((translate ι u b.R).map (baseMap φ) -
          (translate ι u b.S).map (baseMap φ) * unwind φ L₁.D (L₁.flow d) n) n :=
    ⟨hz.denom,defect_eval (fun _ => rfl) (unwind_coeff hz.denom (L₁.flow d)) _ _,
      defect_eval (fun _ => rfl) (unwind_coeff hz.denom (L₁.flow d)) _ _⟩
  have he : y+b.d+(y-b.d) ≤ n := by omega
  unfold Motion.check
  rw [(hh M h).square_zero he,(hh N g).square_zero he,h.flow_eq g hv hc]

def Parallel (d : Derivation ℤ E E) (P : Ideal (MvPolynomial Coord E)) (M N : Motion E Coord) :=
  ∀ A, N.D * M.differential d A - M.D * N.differential d A ∈ P

theorem Parallel.tangent (h : Parallel d P M N) (hp : Q.IsPrime) (hle : P ≤ Q)
    (hm : M.D ∉ Q) (ht : Tangent (M.differential d) Q) : Tangent (N.differential d) Q := by
  intro A hA
  have hh : M.D * N.differential d A ∈ Q := by
    have := Q.sub_mem (Q.mul_mem_left N.D (ht A hA)) (hle (h A))
    simpa only [sub_sub_cancel] using this
  exact (hp.mem_or_mem hh).resolve_left hm

theorem Parallel.check (h : Parallel d P M N) (hp : Q.IsPrime) (hle : P ≤ Q)
    (hm : M.D ∉ Q) (hn : N.D ∉ Q) (ht : Tangent (M.differential d) Q)
    (hM : Normal d M) (hN : Normal d N) (hv : M.value = N.value)
    (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0) (b : f.Basis) (ι : K →+* E) (u : E)
    (hy : b.d ≤ y) (hlen : 2*y ≤ n) :
    M.check d b ι u n y ∈ Q ↔ N.check d b ι u n y ∈ Q := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point Q hp
  have hm' : φ M.D ≠ 0 := hm
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh ht hm' (by rw [show M.differential d M.D = M.D * M.R from hM,map_mul])
  have he (A : MvPolynomial Coord E) : φ (N.differential d A) = φ N.D * δ (φ A) := by
    have h₀ := RingHom.mem_ker.mp (hle (h A))
    rw [map_sub,map_mul,map_mul,hδ.coeff,sub_eq_zero,mul_left_comm] at h₀
    exact mul_left_cancel₀ hm' h₀.symm
  have hn' : φ N.D ≠ 0 := hn
  have hg : Orbit φ N d δ := by
    refine ⟨he,hn',mul_left_cancel₀ hn' ?_⟩
    rw [← he, show N.differential d N.D = N.D * N.R from hN, map_mul]
  exact hδ.check_iff hg hv hc b ι u hy hlen

theorem Heavy.parallel (h : Heavy B P T j s v l a 49000) (hs : Speeds B l s v)
    (hu : s ≤ 456) (hM : M.Small B.S s) (hN : N.Small B.S 456)
    (hm : ∀ z ∈ T, M.Regular d (j z)) (hn : ∀ z ∈ T, N.Regular d (j z)) :
    Parallel d P M N := by
  rw [hs.first] at hM hN
  have hh (i : Coord) : N.D * M.v i - M.D * N.v i ∈ P := by
    refine h.contains (hs.ordinary_charge _) (t:=1) (by decide) ?_ ?_
    · have h₀ := total_of_cap (hN.denom.mul (hM.velocity i))
      have h₁ := total_of_cap (hM.denom.mul (hN.velocity i))
      have h₂ := (totalDegree_sub ..).trans (max_le_max h₀ h₁)
      omega
    intro z hz
    rw [thick_one,aeval_eq_eval,map_sub,map_mul,map_mul,(hm z hz).velocity,(hn z hz).velocity,
      mul_left_comm,sub_self]
  intro A
  unfold Motion.differential
  rw [dr_apply,dr_apply,mul_add,mul_add,mul_sum,mul_sum,mul_left_comm N.D M.D,
    add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply Ideal.sum_mem
  intro i _
  rw [← mul_assoc,← mul_assoc,← sub_mul]
  exact Ideal.mul_mem_right _ _ (hh i)

end Aster71
end

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {n p : ℕ}
  {P : Ideal (MvPolynomial Coord E)} {H F Q : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {B : Box Coord} {s v l r : ℕ} {c : ℚ} {J : Type}
  {T : Finset J} {u : J → Coord → E}
theorem Heavy.fast_tangent [CharP E p] [Infinite E]
    (h : Heavy B P T u s v l c r) (hs : Speeds B l s v) (hc : Controlled B D T u s v)
    (hp : 18700 < p) (hr : 49000 ≤ r)
    (hH : H ∈ P) (hH' : pderiv 3 H ∉ P) (hb : H.totalDegree ≤ 259)
    (haux : ∀ Q ∈ P, Prime Q → Q ∣ H → pderiv 3 Q ∉ P →
      ∃ F, F ∉ Ideal.span {Q} ∧ F.totalDegree ≤ 7652 ∧ ∀ z ∈ T, eval (u z) F = 0) :
    Tangent D P := by
  have ht := h.impose hs hc (F:=H) (n:=18700)
    (fun z hz => by rw [←aeval_eq_eval]; exact h.sites z hz H hH) (by omega)
  obtain ⟨Q,hq,hq',hd,hq₁,hq₂⟩ := regular_factor h.prime hH hH' ht
  have h₀ : H ≠ 0 := by rintro rfl; exact hH' (by simp)
  have hb' := (totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
  by_cases he : affineDegree P ≤ 107
  · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
    intro F hf hf'
    have hl : F.totalDegree ≤ 107 := by exact_mod_cast hf'.trans he
    exact h.impose hs hc (fun z hz => by rw [←aeval_eq_eval]; exact h.sites z hz F hf) (by omega)
  obtain ⟨F,hf,hf',hfv⟩ := haux Q hq hq' hd hq₁
  have t := h.impose hs hc hfv (n:=18700) (by omega)
  apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
  have h₁ : (Q.totalDegree:ℚ) ≤ 259 := by exact_mod_cast hb'
  have h₂ : (F.totalDegree:ℚ) ≤ 7652 := by exact_mod_cast hf'
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  norm_num
  linarith only [h₃,he]

end Aster71
end

set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {M : Motion E Coord} {R : MvPolynomial Coord E} {c : ℚ} {m : ℕ}

theorem Heavy.fast_implies_tangent [CharP E p] [Infinite E]
    (h : Heavy B P T j s v l c m) (hs : Speeds B l s v) (hp : 18700 < p)
    (hr : 49000 ≤ m)
    {M : Motion E Coord} (hQ : Law Q 3 b w)
    (h₁ : M.Small B.S s) (h₂ : M.Small B.T v) (hx : ∀ z ∈ T, M.Regular d (j z))
    (hH : Q ∈ P) (hH' : pderiv 3 Q ∉ P) (bmax : b ≤ 259)
    (hR : R ∈ P) (hR' : Prime R) (hR'' : R.totalDegree ≤ 259)
    (haux : ∃ F, F ∉ Ideal.span {R} ∧ F.totalDegree ≤ 7652 ∧
      ∀ z ∈ T, eval (j z) F = 0) :
    Tangent (M.differential d) P := by
  refine h.fast_tangent hs (Motion.controlled h₁ h₂ hx) hp hr hH hH'
    (hQ.ordinary.trans bmax) ?_
  intro F _ hF _ _
  by_cases hd : F ∣ R
  · obtain ⟨L,hL,hL',hs⟩ := haux
    have hd' : R ∣ F := (hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
    exact ⟨L,fun he => hL (Ideal.mem_span_singleton.mpr (hd'.trans
      (Ideal.mem_span_singleton.mp he))),hL',hs⟩
  exact ⟨R,fun he => hd (Ideal.mem_span_singleton.mp he),hR''.trans (by decide),
    fun z hz => by rw [←aeval_eq_eval];exact h.sites z hz R hR⟩

end Aster71
end
end UnitFourthCompare

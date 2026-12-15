import ProximityPrize.SubmissionLower.Port79_41

/-!
Independent degree projections at weights four and seven to extract
the same companion from either extreme of the small factor region.
This extends the discrete box majorant of Part42 and the multiplicity
argument of Part41. Neither projection changes the sharp loss estimate.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Koala6979.Dual84
noncomputable section
open MvPolynomial Finset
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Part41
variable {F ι:Type*} [Field F] (D:Surfaces F ι) {J:Columns}
def Large (m b j:ℕ):Prop :=
  m ≤ b+5*j ∨ m=350 ∧ (999 ≤ b+4*j ∨ 999 ≤ b+7*j)

private theorem shape_pow {f:Jets F} (hf:f ≠ 0) (d:ℕ) :
    (shape4 (f ^ d)).b = d * (shape4 f).b ∧
    (shape4 (f ^ d)).j = d * (shape4 f).j ∧
    (shape4 (f ^ d)).t = d * (shape4 f).t:=by
  induction d with
  | zero => simp [shape4,weightedTotalDegree,support_one]
  | succ d ih =>
    rw [pow_succ]
    obtain ⟨hb,hj,ht⟩:=shape4_mul_eq (pow_ne_zero d hf) hf
    rw [hb,hj,ht,ih.1,ih.2.1,ih.2.2]
    simp [Nat.succ_mul]

private theorem prefix_mono (n:ℕ → ℕ):Monotone (prefixMass n):=by
  intro a b hab
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)


def caps (g:Jets F):Shape:= ⟨g.totalDegree,g.weightedTotalDegree Fin.val,g.degreeOf 3⟩
/-- Discrete slicing. The polynomials below are scaled by 864. -/
private def v0 (m _y:ℤ):=864*m
private def v1 (m y:ℤ):=432*y*(2*m-y)
private def v2 (m y:ℤ):=108*y^2*(2*m-y)
private def v3 (m y:ℤ):=y^3*(24*m-11*y)

private def Slice (k:ℤ) (V U:ℤ → ℤ → ℤ):Prop:=
  (∀ m y,0 ≤ y → y ≤ m → 0 ≤ V m y) ∧
  ∀ m y,k ≤ y → y ≤ m → U (m-1) (y-k) + V (m-1) (y-k) ≤ V m y

private theorem first_slice:Slice 1 v1 v0:=by
  constructor
  · intro m y hy hm
    have h:0 ≤ 2*m-y:=by omega
    unfold v1
    positivity
  · intro m y _ _
    unfold v0 v1
    linarith

private theorem second_slice:Slice 2 v2 v1:=by
  constructor
  · intro m y hy hm
    have h:0 ≤ 2*m-y:=by omega
    unfold v2
    positivity
  · intro m y hy hm
    unfold v1 v2
    linarith only [hy,hm]

private theorem third_slice:Slice 3 v3 v2:=by
  constructor
  · intro m y hy hm
    have h:0 ≤ 24*m-11*y:=by omega
    unfold v3
    positivity
  · intro m y hy hm
    have h:=mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ y-2 by omega)
    unfold v2 v3
    linarith only [h,sq_nonneg (y-3),hy]

/-- Pay one coordinate by differencing the potential across its slices. -/
private theorem slices {α:Type} [DecidableEq α] {k:ℤ} {V U:ℤ → ℤ → ℤ}
    (step:Slice k V U) (hk:1 ≤ k)
    {m y x cost:ℤ} (hx:0 ≤ x) (hc:0 ≤ cost) (hm:y ≤ m)
    {r:ℕ} (hy:k*r ≤ y) {A:ℕ → Finset α}
    (ha: ∀ i < r,cost * ((A i).card:ℤ) ≤ x * U (m-i-1) (y-k*i-k)) :
    cost * (((range r).biUnion A).card:ℤ) ≤ x * V m y:=by
  have hdom (i:ℕ):y-k*i ≤ m-i:=by
    refine sub_le_sub hm ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk (Int.natCast_nonneg i)
  have bound: ∀ n:ℕ,n ≤ r →
      cost * (∑ i ∈ range n,((A i).card:ℤ)) + x * V (m-n) (y-k*n) ≤ x * V m y:=by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hkn:k*((n:ℤ)+1) ≤ y:=
        (mul_le_mul_of_nonneg_left (show (n:ℤ)+1 ≤ r by omega)
          (show 0 ≤ k by omega)).trans hy
      rw [mul_add,mul_one] at hkn
      have h:=step.2 (m-n) (y-k*n) (by omega) (hdom n)
      have hs:=mul_le_mul_of_nonneg_left h hx
      rw [mul_add] at hs
      rw [Finset.sum_range_succ,Nat.cast_succ,show m-((n:ℤ)+1) = m-n-1 by omega,
        show y-k*((n:ℤ)+1) = y-k*n-k by ring,mul_add cost,add_assoc]
      refine le_trans (add_le_add le_rfl ?_) (ih (by omega))
      exact (add_le_add (ha n hn) le_rfl).trans hs
  have hend:=step.1 (m-r) (y-k*r) (sub_nonneg.mpr hy) (hdom r)
  have hcard: (((range r).biUnion A).card:ℤ) ≤ ∑ i ∈ range r,((A i).card:ℤ):=by
    exact_mod_cast (Finset.card_biUnion_le :
      ((range r).biUnion A).card ≤ ∑ i ∈ range r,(A i).card)
  exact (mul_le_mul_of_nonneg_left hcard hc).trans
    ((le_add_of_nonneg_right (mul_nonneg hx hend)).trans (bound r le_rfl))

private def columns (x y:ℕ):Finset (Fin 4 →₀ ℕ):=
  (range (y/3+1)).biUnion fun c =>
    (range ((y-3*c)/2+1)).biUnion fun b =>
      (range (y-3*c-2*b+1)).biUnion fun a =>
        (range (x+1-(a+b+c))).image fun z =>
          Finsupp.equivFunOnFinite.symm ![z,a,b,c]

/-- A linear upper bound on the count of choices of exponent zero,
valid even when x is smaller than y. -/
private theorem columns_volume (x y:ℕ) (M:ℤ)
    (hx: (x:ℤ)+4 ≤ M) (hy: (y:ℤ)+6 ≤ M) :
    864*M * ((columns x y).card:ℤ) ≤ ((x:ℤ)+4) * v3 M ((y:ℤ)+6):=by
  have hX:0 ≤ (x:ℤ)+4:=by omega
  have hC:0 ≤ 864*M:=by omega
  unfold columns
  refine slices (r:=y/3+1) third_slice (by decide) hX hC hy (by omega) ?_
  intro c hc
  refine slices (m:=M-c-1) (y:= (y:ℤ)+6-3*(c:ℤ)-3) (r:= (y-3*c)/2+1)
    second_slice (by decide) hX hC (by omega) (by omega) ?_
  intro b hb
  refine slices (m:=M-c-1-b-1) (y:= (y:ℤ)+6-3*(c:ℤ)-3-2*(b:ℤ)-2)
    (r:=y-3*c-2*b+1) first_slice (by decide) hX hC (by omega) (by omega) ?_
  intro a ha
  have hcard: (((range (x+1-(a+b+c))).image fun z =>
      (Finsupp.equivFunOnFinite.symm ![z,a,b,c]:Fin 4 →₀ ℕ)).card:ℤ) ≤
      ((x+1-(a+b+c):ℕ):ℤ):=
    Int.ofNat_le.mpr (Finset.card_image_le.trans_eq (Finset.card_range _))
  refine (mul_le_mul_of_nonneg_left hcard hC).trans ?_
  unfold v0
  by_cases h:a+b+c ≤ x+1
  · rw [Nat.cast_sub h]
    push_cast
    have hpos:=mul_nonneg (sub_nonneg.mpr hx)
      (show (0:ℤ) ≤ (a:ℤ) + b + c + 3 by omega)
    linarith only [hpos]
  · rw [Nat.sub_eq_zero_of_le (by omega:x+1 ≤ a+b+c),Nat.cast_zero,mul_zero]
    exact mul_nonneg hX (by omega)

private theorem quartic_am (a b:ℤ) (ha:0 ≤ a) (hb:0 ≤ b) :
    256*a*b^3 ≤ 27*(a+b)^4:=by
  have h:=mul_nonneg (sq_nonneg (3*a-b))
    (show 0 ≤ 3*a^2 + 14*a*b + 27*b^2 by positivity)
  linarith only [h]

private theorem index_lower {g:Jets F} {m:Fin 4 →₀ ℕ} (hm:m ∈ g.support) :
    m 1 + 2*m 2 + 3*m 3 ≤ (caps g).j:=by
  have ht:Finsupp.weight (fun i:Fin 4 => i.val) m ≤ (caps g).j:=
    Finset.le_sup (f:=fun v => Finsupp.weight (fun i:Fin 4 => i.val) v) hm
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (fun _ => by simp),Fin.sum_univ_four] at ht
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,smul_eq_mul,mul_zero,zero_add] at ht
  change m 1 * 1 + m 2 * 2 + m 3 * 3 ≤ (caps g).j at ht
  omega

private theorem supported_columns {x y:ℕ} {g:Jets F}
    (h:g.totalDegree ≤ x ∧ g.weightedTotalDegree Fin.val ≤ y) :
    g.support ⊆ columns x y:=by
  intro m hm
  have hb:m 0 + m 1 + m 2 + m 3 ≤ x:=by
    have ht:= (MvPolynomial.le_totalDegree hm).trans h.1
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_four] at ht
    exact ht
  have hj:m 1 + 2*m 2 + 3*m 3 ≤ y:= (index_lower hm).trans h.2
  simp only [columns,mem_biUnion,mem_range,mem_image]
  refine ⟨m 3,by omega,m 2,by omega,m 1,by omega,m 0,by omega,?_⟩
  ext i
  fin_cases i <;> simp


namespace W4
abbrev denom:ℕ:=2 * 107^3
def BoxBound (F:Type*) [Field F]:Prop:=
  ∀ (U:Submodule F (Jets F)) (x y:ℕ),x ≤ 32160 → y ≤ 13920 →
    (∀ g ∈ U,g.totalDegree ≤ x ∧ g.weightedTotalDegree Fin.val ≤ y) →
      denom * Module.finrank F U ≤ 81 * (x + 4*y + 28)^4

private theorem volume_optimum (x y n:ℤ) (hx:0 < x) (hy:0 < y)
    (h:864 * max x y * n ≤ x * v3 (max x y) y) :
    2*107^3*n ≤ 81*(x+4*y)^4:=by
  unfold v3 at h
  rcases le_total y x with hxy | hxy
  · rw [max_eq_left hxy] at h
    have h1:864*n ≤ y^3*(24*x-11*y):=by
      refine le_of_mul_le_mul_left ?_ hx
      linarith only [h]
    have h2:=quartic_am (24*x-11*y) (107*y) (by omega) (by omega)
    linarith only [h1,h2]
  · rw [max_eq_right hxy] at h
    have h1:864*n ≤ 13*x*y^3:=by
      refine le_of_mul_le_mul_left ?_ hy
      linarith only [h]
    have h2:=quartic_am (24*x) (96*y) (by omega) (by omega)
    have h3:0 ≤ x*y^3:=by positivity
    linarith only [h1,h2,h3]

/-- The box estimate follows by coefficient injection, three discrete
slices and a quartic inequality. This works also for x < y. -/
theorem box_bound (F:Type*) [Field F]:BoxBound F:=by
  classical
  intro U x y _ _ hb
  let D:=columns x y
  let A:U →ₗ[F] (↥D → F):=
    { toFun:=fun g m => g.val.coeff m.val
      map_add' :=by intro g h; funext m; simp
      map_smul' :=by intro c g; funext m; simp }
  have hi:Function.Injective A:=by
    intro g h he
    apply Subtype.ext
    ext m
    by_cases hm:m ∈ D
    · exact congrFun he ⟨m,hm⟩
    · have hz (f:U):f.val.coeff m = 0:=
        MvPolynomial.notMem_support_iff.mp fun hmf =>
          hm (supported_columns (hb _ f.property) hmf)
      exact (hz g).trans (hz h).symm
  have hd:=LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hd
  refine (Nat.mul_le_mul_left denom hd).trans ?_
  have h:=volume_optimum ((x:ℤ)+4) ((y:ℤ)+6) (D.card:ℤ)
    (by omega) (by omega) (columns_volume x y _ (le_max_left _ _) (le_max_right _ _))
  rw [show (x:ℤ)+4 + 4*((y:ℤ)+6) = (x:ℤ) + 4*(y:ℤ)+28 by ring] at h
  unfold denom
  exact_mod_cast h

def tailCoord (m u i:ℕ):ℕ:=87868 - (i+1-u) * m

def quarticDen:ℕ:=2 * 107^3

def quartic (m u i:ℕ):ℕ:=81 * tailCoord m u i ^ 4 / quarticDen

def tailBound (m u i:ℕ):ℕ:=81 * tailCoord m u i ^ 5 / (5*m*quarticDen)

private theorem fifth_step (m u i:ℕ) (hi:u ≤ i+1) :
    5*m * tailCoord m u (i+1) ^ 4 + tailCoord m u (i+1) ^ 5 ≤
      tailCoord m u i ^ 5:=by
  by_cases hz:tailCoord m u (i+1) = 0
  · simp [hz]
  have he:tailCoord m u i = tailCoord m u (i+1) + m:=by
    unfold tailCoord at hz ⊢
    rw [show i+1+1-u = (i+1-u)+1 by omega,Nat.succ_mul] at hz ⊢
    omega
  rw [he]
  set y:=tailCoord m u (i+1)
  calc
    _ ≤ (5*m*y^4 + y^5) + (10*m^2*y^3 + 10*m^3*y^2 + 5*m^4*y + m^5):=
      Nat.le_add_right _ _
    _ = (y+m)^5:=by ring

/-- An integral majorant obtained by finite differences. This is deliberately
a little weaker than summing the individual floors. It suffices for both cases. -/
theorem quartic_tail {n:ℕ → ℕ} {m u k:ℕ} (hm:0 < m) (hk:u ≤ k)
    (hvol: ∀ i ≥ k,quarticDen * n i ≤ 81 * tailCoord m u i ^ 4) (a:ℕ) :
    prefixMass n (k+a) ≤ prefixMass n k + tailBound m u k:=by
  let C₀:=5*m*quarticDen
  have hC:0 < C₀:=by unfold C₀ quarticDen; positivity
  have hstep (i:ℕ) (hi:k ≤ i) :
      C₀ * n (i+1) + 81 * tailCoord m u (i+1) ^ 5 ≤ 81 * tailCoord m u i ^ 5:=by
    change 5*m*quarticDen * n (i+1) + _ ≤ _
    rw [mul_assoc (5*m)]
    calc
      _ ≤ 5*m * (81 * tailCoord m u (i+1) ^ 4) + 81 * tailCoord m u (i+1) ^ 5:=
        Nat.add_le_add (Nat.mul_le_mul_left _ (hvol (i+1) (by omega))) le_rfl
      _ = 81 * (5*m * tailCoord m u (i+1) ^ 4 + tailCoord m u (i+1) ^ 5):=by ring
      _ ≤ _:=Nat.mul_le_mul_left 81 (fifth_step m u i (by omega))
  have htel:C₀ * prefixMass n (k+a) + 81 * tailCoord m u (k+a) ^ 5 ≤
      C₀ * prefixMass n k + 81 * tailCoord m u k ^ 5:=by
    induction a with
    | zero => exact le_rfl
    | succ a ih =>
      change C₀ * prefixMass n (k+a+1) + 81 * tailCoord m u (k+a+1) ^ 5 ≤ _
      have he:prefixMass n (k+a+1) = prefixMass n (k+a) + n (k+a+1):=by
        unfold prefixMass
        rw [Finset.sum_range_succ]
      rw [he,mul_add]
      have h:=hstep (k+a) (by omega)
      omega
  have hd:prefixMass n (k+a) - prefixMass n k ≤ tailBound m u k:=by
    apply (Nat.le_div_iff_mul_le hC).mpr
    rw [mul_comm,Nat.mul_sub_left_distrib]
    omega
  omega

/-- A small integer test for the contradiction after prefix and tail comparison. -/
def Certified (m u k:ℕ):Prop:=
  0 < m ∧ u ≤ k ∧
  3*k*supportSize + (k+2)*quartic m u k + 3*tailBound m u k <
    3*(sourceMass - 3*supportSize) + (k+2)*supportSize

theorem cert:Certified 999 301 427:=by unfold Certified; decide

theorem incompatible_volume {n:ℕ → ℕ} {m u k:ℕ} (hc:Certified m u k)
    (hn:Antitone n) (h0:n 0 = supportSize) (hl:Losses n k)
    (hs: ∃ t,sourceMass - 3*supportSize ≤ prefixMass n t)
    (hvol: ∀ i ≥ k,quarticDen * n i ≤ 81 * tailCoord m u i ^ 4):False:=by
  obtain ⟨t,ht⟩:=hs
  obtain ⟨hm,hk,htest⟩:=hc
  have hpre:=prefix_bound hn hl
  rw [h0] at hpre
  have hcap:n k ≤ quartic m u k:=by
    apply (Nat.le_div_iff_mul_le (show 0 < quarticDen by decide)).mpr
    rw [mul_comm]
    exact hvol k le_rfl
  have hh:=Nat.mul_le_mul_left (k+2) hcap
  have ht' := (ht.trans (prefix_mono n (Nat.le_add_left t k))).trans
    (quartic_tail hm hk hvol t)
  omega

def BoxVolume (F:Type*) [Field F]:Prop:=
  ∀ x ≤ 32160,∀ y ≤ 13920,∀ V:Submodule F (Jets F),V ≤ Box4Submodule F x y 4320 →
    quarticDen * Module.finrank F V ≤ 81 * (x + 4*y + 28)^4

theorem volume (F:Type*) [Field F]:BoxVolume F:=by
  intro x hx y hy V hV
  exact box_bound F V x y hx hy (fun g hg => ⟨(mem_box4Submodule_iff.mp (hV hg)).1,
      (mem_box4Submodule_iff.mp (hV hg)).2.1⟩)

theorem volume_after_division (hv:BoxVolume F)
    {V:Submodule F (Jets F)} (hV:V ≤ Box4Submodule F 32160 13920 4320)
    {f:Jets F} (hf:f ≠ 0) {m a:ℕ} (hm:m ≤ (shape4 f).b + 4 * (shape4 f).j)
    (hd: ∀ W ∈ V,f ^ a ∣ W) :
    quarticDen * Module.finrank F V ≤ 81 * (87868 - a * m)^4:=by
  have ha:=pow_ne_zero a hf
  by_cases hz:V = ⊥
  · rw [hz,finrank_bot,mul_zero]
    exact Nat.zero_le _
  have hn: ∃ W ∈ V,W ≠ 0:=by
    by_contra! he
    exact hz (eq_bot_iff.mpr he)
  obtain ⟨W,hw,hw0⟩:=hn
  obtain ⟨R,he⟩:=hd W hw
  have hr:R ≠ 0:=fun h => hw0 (by rw [he,h,mul_zero])
  have hbox:=mem_box4Submodule_iff.mp (hV hw)
  have hsum:=shape4_mul_eq ha hr
  rw [← he] at hsum
  let x:=32160 - (shape4 (f ^ a)).b
  let y:=13920 - (shape4 (f ^ a)).j
  have hxy:x + 4*y + 28 ≤ 87868 - a*m:=by
    have hle:=Nat.mul_le_mul_left a hm
    rw [Nat.mul_add,mul_left_comm a 4] at hle
    have heq:=shape_pow hf a
    unfold x y
    omega
  have hquot:quotientSubmodule V (f ^ a) ≤ Box4Submodule F x y 4320:=by
    intro q hq
    have hmem:=mem_box4Submodule_iff.mp (quotientSubmodule_le_box4_sub hV ha hq)
    exact mem_box4Submodule_iff.mpr
      ⟨hmem.1,hmem.2.1,hmem.2.2.trans (Nat.sub_le _ _)⟩
  rw [← finrank_quotientSubmodule V ha hd]
  exact (hv x (Nat.sub_le _ _) y (Nat.sub_le _ _) _ hquot).trans
    (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left hxy 4))

theorem escape_large_factor [CharP F K1.p] (hv:BoxVolume F)
    (hd:Down J) (hb:BankColumns J) (hcard:J.card = supportSize)
    {m u k:ℕ} (hc:Certified m u k) (hl:Losses (ranks D J) k)
    (hs: ∃ t,sourceMass - 3*supportSize ≤ prefixMass (ranks D J) t)
    {f:Jets F} (hf:Irreducible f) (hp:f.totalDegree < K1.p) (hm:m ≤ (shape4 f).b + 4 * (shape4 f).j) :
    ∃ W ∈ layer D J u,¬ f ∣ W:=by
  by_contra! h
  apply incompatible_volume hc (ranks_anti D J) ((ranks_zero D J).trans hcard) hl hs
  intro i _
  exact volume_after_division hv (layer_box D hb i) hf.ne_zero hm
    (forced_power D hd hb hf hp h i)

end W4

namespace W7
abbrev denom:ℕ:=2 * 179^3
def BoxBound (F:Type*) [Field F]:Prop:=
  ∀ (U:Submodule F (Jets F)) (x y:ℕ),x ≤ 32160 → y ≤ 13920 →
    (∀ g ∈ U,g.totalDegree ≤ x ∧ g.weightedTotalDegree Fin.val ≤ y) →
      denom * Module.finrank F U ≤ 81 * (x + 7*y + 46)^4

private theorem volume_optimum (x y n:ℤ) (hx:0 < x) (hy:0 < y)
    (h:864 * max x y * n ≤ x * v3 (max x y) y) :
    2*179^3*n ≤ 81*(x+7*y)^4:=by
  unfold v3 at h
  rcases le_total y x with hxy | hxy
  · rw [max_eq_left hxy] at h
    have h1:864*n ≤ y^3*(24*x-11*y):=by
      refine le_of_mul_le_mul_left ?_ hx
      linarith only [h]
    have h2:=quartic_am (24*x-11*y) (179*y) (by omega) (by omega)
    linarith only [h1,h2]
  · rw [max_eq_right hxy] at h
    have h1:864*n ≤ 13*x*y^3:=by
      refine le_of_mul_le_mul_left ?_ hy
      linarith only [h]
    have h2:=quartic_am (24*x) (168*y) (by omega) (by omega)
    have h3:0 ≤ x*y^3:=by positivity
    linarith only [h1,h2,h3]

/-- The box estimate follows by coefficient injection, three discrete
slices and a quartic inequality. This works also for x < y. -/
theorem box_bound (F:Type*) [Field F]:BoxBound F:=by
  classical
  intro U x y _ _ hb
  let D:=columns x y
  let A:U →ₗ[F] (↥D → F):=
    { toFun:=fun g m => g.val.coeff m.val
      map_add' :=by intro g h; funext m; simp
      map_smul' :=by intro c g; funext m; simp }
  have hi:Function.Injective A:=by
    intro g h he
    apply Subtype.ext
    ext m
    by_cases hm:m ∈ D
    · exact congrFun he ⟨m,hm⟩
    · have hz (f:U):f.val.coeff m = 0:=
        MvPolynomial.notMem_support_iff.mp fun hmf =>
          hm (supported_columns (hb _ f.property) hmf)
      exact (hz g).trans (hz h).symm
  have hd:=LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hd
  refine (Nat.mul_le_mul_left denom hd).trans ?_
  have h:=volume_optimum ((x:ℤ)+4) ((y:ℤ)+6) (D.card:ℤ)
    (by omega) (by omega) (columns_volume x y _ (le_max_left _ _) (le_max_right _ _))
  rw [show (x:ℤ)+4 + 7*((y:ℤ)+6) = (x:ℤ) + 7*(y:ℤ)+46 by ring] at h
  unfold denom
  exact_mod_cast h

def tailCoord (m u i:ℕ):ℕ:=129646 - (i+1-u) * m

def quarticDen:ℕ:=2 * 179^3

def quartic (m u i:ℕ):ℕ:=81 * tailCoord m u i ^ 4 / quarticDen

def tailBound (m u i:ℕ):ℕ:=81 * tailCoord m u i ^ 5 / (5*m*quarticDen)

private theorem fifth_step (m u i:ℕ) (hi:u ≤ i+1) :
    5*m * tailCoord m u (i+1) ^ 4 + tailCoord m u (i+1) ^ 5 ≤
      tailCoord m u i ^ 5:=by
  by_cases hz:tailCoord m u (i+1) = 0
  · simp [hz]
  have he:tailCoord m u i = tailCoord m u (i+1) + m:=by
    unfold tailCoord at hz ⊢
    rw [show i+1+1-u = (i+1-u)+1 by omega,Nat.succ_mul] at hz ⊢
    omega
  rw [he]
  set y:=tailCoord m u (i+1)
  calc
    _ ≤ (5*m*y^4 + y^5) + (10*m^2*y^3 + 10*m^3*y^2 + 5*m^4*y + m^5):=
      Nat.le_add_right _ _
    _ = (y+m)^5:=by ring

/-- An integral majorant obtained by finite differences. This is deliberately
a little weaker than summing the individual floors. It suffices for both cases. -/
theorem quartic_tail {n:ℕ → ℕ} {m u k:ℕ} (hm:0 < m) (hk:u ≤ k)
    (hvol: ∀ i ≥ k,quarticDen * n i ≤ 81 * tailCoord m u i ^ 4) (a:ℕ) :
    prefixMass n (k+a) ≤ prefixMass n k + tailBound m u k:=by
  let C₀:=5*m*quarticDen
  have hC:0 < C₀:=by unfold C₀ quarticDen; positivity
  have hstep (i:ℕ) (hi:k ≤ i) :
      C₀ * n (i+1) + 81 * tailCoord m u (i+1) ^ 5 ≤ 81 * tailCoord m u i ^ 5:=by
    change 5*m*quarticDen * n (i+1) + _ ≤ _
    rw [mul_assoc (5*m)]
    calc
      _ ≤ 5*m * (81 * tailCoord m u (i+1) ^ 4) + 81 * tailCoord m u (i+1) ^ 5:=
        Nat.add_le_add (Nat.mul_le_mul_left _ (hvol (i+1) (by omega))) le_rfl
      _ = 81 * (5*m * tailCoord m u (i+1) ^ 4 + tailCoord m u (i+1) ^ 5):=by ring
      _ ≤ _:=Nat.mul_le_mul_left 81 (fifth_step m u i (by omega))
  have htel:C₀ * prefixMass n (k+a) + 81 * tailCoord m u (k+a) ^ 5 ≤
      C₀ * prefixMass n k + 81 * tailCoord m u k ^ 5:=by
    induction a with
    | zero => exact le_rfl
    | succ a ih =>
      change C₀ * prefixMass n (k+a+1) + 81 * tailCoord m u (k+a+1) ^ 5 ≤ _
      have he:prefixMass n (k+a+1) = prefixMass n (k+a) + n (k+a+1):=by
        unfold prefixMass
        rw [Finset.sum_range_succ]
      rw [he,mul_add]
      have h:=hstep (k+a) (by omega)
      omega
  have hd:prefixMass n (k+a) - prefixMass n k ≤ tailBound m u k:=by
    apply (Nat.le_div_iff_mul_le hC).mpr
    rw [mul_comm,Nat.mul_sub_left_distrib]
    omega
  omega

/-- A small integer test for the contradiction after prefix and tail comparison. -/
def Certified (m u k:ℕ):Prop:=
  0 < m ∧ u ≤ k ∧
  3*k*supportSize + (k+2)*quartic m u k + 3*tailBound m u k <
    3*(sourceMass - 3*supportSize) + (k+2)*supportSize

theorem cert:Certified 999 301 401:=by unfold Certified; decide

theorem incompatible_volume {n:ℕ → ℕ} {m u k:ℕ} (hc:Certified m u k)
    (hn:Antitone n) (h0:n 0 = supportSize) (hl:Losses n k)
    (hs: ∃ t,sourceMass - 3*supportSize ≤ prefixMass n t)
    (hvol: ∀ i ≥ k,quarticDen * n i ≤ 81 * tailCoord m u i ^ 4):False:=by
  obtain ⟨t,ht⟩:=hs
  obtain ⟨hm,hk,htest⟩:=hc
  have hpre:=prefix_bound hn hl
  rw [h0] at hpre
  have hcap:n k ≤ quartic m u k:=by
    apply (Nat.le_div_iff_mul_le (show 0 < quarticDen by decide)).mpr
    rw [mul_comm]
    exact hvol k le_rfl
  have hh:=Nat.mul_le_mul_left (k+2) hcap
  have ht' := (ht.trans (prefix_mono n (Nat.le_add_left t k))).trans
    (quartic_tail hm hk hvol t)
  omega

def BoxVolume (F:Type*) [Field F]:Prop:=
  ∀ x ≤ 32160,∀ y ≤ 13920,∀ V:Submodule F (Jets F),V ≤ Box4Submodule F x y 4320 →
    quarticDen * Module.finrank F V ≤ 81 * (x + 7*y + 46)^4

theorem volume (F:Type*) [Field F]:BoxVolume F:=by
  intro x hx y hy V hV
  exact box_bound F V x y hx hy (fun g hg => ⟨(mem_box4Submodule_iff.mp (hV hg)).1,
      (mem_box4Submodule_iff.mp (hV hg)).2.1⟩)

theorem volume_after_division (hv:BoxVolume F)
    {V:Submodule F (Jets F)} (hV:V ≤ Box4Submodule F 32160 13920 4320)
    {f:Jets F} (hf:f ≠ 0) {m a:ℕ} (hm:m ≤ (shape4 f).b + 7 * (shape4 f).j)
    (hd: ∀ W ∈ V,f ^ a ∣ W) :
    quarticDen * Module.finrank F V ≤ 81 * (129646 - a * m)^4:=by
  have ha:=pow_ne_zero a hf
  by_cases hz:V = ⊥
  · rw [hz,finrank_bot,mul_zero]
    exact Nat.zero_le _
  have hn: ∃ W ∈ V,W ≠ 0:=by
    by_contra! he
    exact hz (eq_bot_iff.mpr he)
  obtain ⟨W,hw,hw0⟩:=hn
  obtain ⟨R,he⟩:=hd W hw
  have hr:R ≠ 0:=fun h => hw0 (by rw [he,h,mul_zero])
  have hbox:=mem_box4Submodule_iff.mp (hV hw)
  have hsum:=shape4_mul_eq ha hr
  rw [← he] at hsum
  let x:=32160 - (shape4 (f ^ a)).b
  let y:=13920 - (shape4 (f ^ a)).j
  have hxy:x + 7*y + 46 ≤ 129646 - a*m:=by
    have hle:=Nat.mul_le_mul_left a hm
    rw [Nat.mul_add,mul_left_comm a 7] at hle
    have heq:=shape_pow hf a
    unfold x y
    omega
  have hquot:quotientSubmodule V (f ^ a) ≤ Box4Submodule F x y 4320:=by
    intro q hq
    have hmem:=mem_box4Submodule_iff.mp (quotientSubmodule_le_box4_sub hV ha hq)
    exact mem_box4Submodule_iff.mpr
      ⟨hmem.1,hmem.2.1,hmem.2.2.trans (Nat.sub_le _ _)⟩
  rw [← finrank_quotientSubmodule V ha hd]
  exact (hv x (Nat.sub_le _ _) y (Nat.sub_le _ _) _ hquot).trans
    (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left hxy 4))

theorem escape_large_factor [CharP F K1.p] (hv:BoxVolume F)
    (hd:Down J) (hb:BankColumns J) (hcard:J.card = supportSize)
    {m u k:ℕ} (hc:Certified m u k) (hl:Losses (ranks D J) k)
    (hs: ∃ t,sourceMass - 3*supportSize ≤ prefixMass (ranks D J) t)
    {f:Jets F} (hf:Irreducible f) (hp:f.totalDegree < K1.p) (hm:m ≤ (shape4 f).b + 7 * (shape4 f).j) :
    ∃ W ∈ layer D J u,¬ f ∣ W:=by
  by_contra! h
  apply incompatible_volume hc (ranks_anti D J) ((ranks_zero D J).trans hcard) hl hs
  intro i _
  exact volume_after_division hv (layer_box D hb i) hf.ne_zero hm
    (forced_power D hd hb hf hp h i)

end W7
theorem large_price [CharP F K1.p] [Infinite F] [DecidableEq ι] {κ:Type*}
    (hpair:MixedPairs D) (hd:Down J) (hb:BankColumns J) (hcard:J.card = supportSize)
    (hht: ∀ i ∈ D.T,(D.P i).height = 2)
    (hpc: ∀ i (hi:i ∈ D.T),@Koala6977.HigherDetect.PrimeCases F _ (D.P i) (D.prime i hi))
    {m u k:ℕ} (mode:Mode m u k)
    (hs: ∃ t,sourceMass - 3*supportSize ≤ prefixMass (ranks D J) t)
    (A:Finset κ) (part:κ → Finset ι) (c:κ → Shape)
    (hcover:D.T = A.biUnion part) (hdis: (A:Set κ).PairwiseDisjoint part)
    (hc: ∀ z ∈ A,CommonChart D (part z) (c z))
    {H:Jets F} (hH:H ≠ 0) (hp:H.totalDegree < K1.p)
    (hlarge: ∀ f:Jets F,Irreducible f → f ∣ H → Large m (shape4 f).b (shape4 f).j) :
    1920*u * mass D D.T H ≤ ∑ z ∈ A,B_A (c z) (ch (shape4 H)) bank:=by
  by_cases hunit:IsUnit H
  · rw [mass_unit D hunit,mul_zero]
    exact Nat.zero_le _
  have hnum:Certified m u k ∧ k < 766:=by
    rcases mode with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact ⟨full_cert,by decide⟩
    · exact ⟨divided_cert,by decide⟩
  have hl:=losses_of_prime_cases D hd hb hht hpc hnum.2
  have havoid: ∀ f:Jets F,Irreducible f → f ∣ H → ∃ W ∈ layer D J u,¬ f ∣ W:=by
    intro f hf hdiv
    have hdeg := (totalDegree_le_of_dvd_of_isDomain hdiv hH).trans_lt hp
    rcases hlarge f hf hdiv with h5 | ⟨hm,h4 | h7⟩
    · exact escape_large_factor D (box_volume F) hd hb hcard hnum.1 hl hs hf hdeg h5
    · have hu:u = 301:=by unfold Mode at mode; omega
      rw [hu]
      exact W4.escape_large_factor D (W4.volume F) hd hb hcard W4.cert
        (losses_of_prime_cases D hd hb hht hpc (by decide)) hs hf hdeg h4
    · have hu:u = 301:=by unfold Mode at mode; omega
      rw [hu]
      exact W7.escape_large_factor D (W7.volume F) hd hb hcard W7.cert
        (losses_of_prime_cases D hd hb hht hpc (by decide)) hs hf hdeg h7
  obtain ⟨Q,hQ,hQ0,hcop⟩:=avoid_product hH hunit havoid
  exact price_on_charts D hpair A part c hcover hdis hc hH hQ0 hcop
    (mem_box4Submodule_iff.mp (layer_box D hb u hQ)) ((mem_layer D).mp hQ).2

/-- End-to-end order accounting for a factored simultaneous equation.
Small factors are indexed by occurrence. H includes all large multiplicities.
No disjointness between small and large incidences is required. -/
theorem retained_price [CharP F K1.p] [Infinite F] [DecidableEq ι] {κ τ:Type*}
    (hpair:MixedPairs D) (ha:AdditiveOrders D)
    (hd:Down J) (hb:BankColumns J) (hcard:J.card = supportSize)
    (hht: ∀ i ∈ D.T,(D.P i).height = 2)
    (hpc: ∀ i (hi:i ∈ D.T),@Koala6977.HigherDetect.PrimeCases F _ (D.P i) (D.prime i hi))
    {m u k r:ℕ} (mode:Mode m u k)
    (hs: ∃ t,sourceMass - 3*supportSize ≤ prefixMass (ranks D J) t)
    (A:Finset κ) (part:κ → Finset ι) (c:κ → Shape)
    (hcover:D.T = A.biUnion part) (hdis: (A:Set κ).PairwiseDisjoint part)
    (hc: ∀ z ∈ A,CommonChart D (part z) (c z))
    (H:Jets F) (B:Finset τ) (f:τ → Jets F) (cost:τ → ℕ)
    (hne:H * (∏ z ∈ B,f z) ≠ 0)
    (hbox:InBox (shape4 (H * (∏ z ∈ B,f z))) bank)
    (hord:OnAll D r (H * (∏ z ∈ B,f z)))
    (hlarge: ∀ g:Jets F,Irreducible g → g ∣ H → Large m (shape4 g).b (shape4 g).j)
    (hsmall: ∀ z ∈ B,DirectInput D u (f z) (cost z)) :
    1920 * u * r * (∑ i ∈ D.T,D.w i) ≤
      (∑ z ∈ A,B_A (c z) (ch (shape4 H)) bank) + ∑ z ∈ B,cost z:=by
  have hH:=left_ne_zero_of_mul hne
  have hB:=right_ne_zero_of_mul hne
  have hp:H.totalDegree < K1.p:=by
    have hdeg: (H * (∏ z ∈ B,f z)).totalDegree ≤ 32160:=hbox.1
    exact ((totalDegree_le_of_dvd_of_isDomain (dvd_mul_right _ _) hne).trans hdeg).trans_lt
      (by decide)
  have hbig:=large_price D hpair hd hb hcard hht hpc mode hs
    A part c hcover hdis hc hH hp hlarge
  have hsum:r * (∑ i ∈ D.T,D.w i) ≤ mass D D.T (H * (∏ z ∈ B,f z)):=by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right _ (D.order i hi r _ hne (hord i hi))
  rw [mul_assoc (1920*u) r]
  refine (Nat.mul_le_mul_left _ hsum).trans ?_
  rw [mass_mul D ha hH hB,mass_prod D ha B f hB,mul_add,Finset.mul_sum]
  exact Nat.add_le_add hbig (Finset.sum_le_sum fun z hz =>
    direct_price D hpair (Finset.prod_ne_zero_iff.mp hB z hz) (hsmall z hz))

end
end Koala6979.Dual84

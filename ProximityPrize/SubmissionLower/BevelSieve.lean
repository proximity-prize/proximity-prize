import ProximityPrize.SubmissionLower.BevelUpper
import ProximityPrize.SubmissionLower.DoubleUpper
import ProximityPrize.SubmissionLower.CroppedPole
import ProximityPrize.SubmissionLower.CroppedReserve
import ProximityPrize.SubmissionLower.Arc025
set_option linter.all false
set_option Elab.async false

section AgMerge_BevelRank
set_option autoImplicit false

section BevelRank
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


def liftJet (β : k) (s₀ : Scales k) : Form k →ₐ[Polynomial k] Form k :=
  aeval ![xx 0-cc (Polynomial.C β),xx 1,cc s₀.A*xx 2,cc s₀.B*xx 3]

theorem lift_stable (β : k) (s₀ : Scales k) : Contact.Stable (liftJet β s₀) := by
  intro i
  rw [liftJet,aeval_X]
  fin_cases i
  · exact Submodule.sub_mem _ (var_box 0) (const_box _)
  · exact var_box 1
  · exact coeff_box _ (var_box 2)
  · exact coeff_box _ (var_box 3)

theorem lift_form (α β : k) (s₀ : Scales k) (x : Shape) (i : ℕ) :
    tube α β (liftJet β s₀ (monomial x (localX α^i))) = colForm α x i := by
  rw [mono_eq]
  simp only [liftJet,map_mul,map_pow,aeval_X,algHom_C,Matrix.cons_val,tube_X,tube_C,
    map_sub,algebraMap_eq,colForm,unitJet,Jet.raw,lineX]
  rw [show cc s₀.A * (-2*xx 1) = -xx 1 by linear_combination -(xx 1)*s₀.two,
      show cc s₀.B * (6*xx 2) = xx 2 by linear_combination (xx 2)*s₀.six]
  ring

theorem area_eq [CharP k 2130706433] (α β : k) (a w z q₀ L m : ℕ) :
    area α β a w z q₀ L m = targets α a w z q₀ L m := by
  apply le_antisymm (area_le ..)
  obtain ⟨s₀⟩ := scales_exist k
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨hx,_⟩ := mem_sigma.mp j.property
  refine ⟨_,stable_cap (lift_stable β s₀) (F:=monomial j.val.1 (localX α ^ j.val.2)) ?_,
    congrArg (project α m) (lift_form α β s₀ j.val.1 j.val.2)⟩
  exact member.mpr fun y hy => (mem_singleton.mp (support_monomial_subset hy)).symm ▸ hx

def drop (i : ℕ) (x : Shape) := vec (x 0-i) (x 1) (x 2) (x 3)

theorem drop_ok (hx : x ∈ tiles a w z q₀ L) : offset L x.degree ≤ x 0 := by
  have h := (mem_filter.mp hx).2
  rw [slope_eq,deg_eq] at h
  rw [offset,deg_eq]
  omega

theorem drop_inj (hx : i ≤ x 0) (hy : i ≤ y 0) (he : drop i x = drop i y) : x = y := by
  have h (j : Coord) := DFunLike.congr_fun he j
  have h₀ : x 0-i = y 0-i := h 0
  ext j
  fin_cases j
  · change x 0 = y 0
    omega
  · exact h 1
  · exact h 2
  · exact h 3

theorem drop_form (α : k) (j : ℕ) (hx : i ≤ x 0) :
    colForm α x j = lead α ^ i * colForm α (drop i x) j := by
  change (unitJet α).raw j (x 0) (x 1) (x 2) (x 3) =
    lead α ^ i * (unitJet α).raw j (x 0-i) (x 1) (x 2) (x 3)
  simp only [Jet.raw,unitJet]
  conv => lhs; rw [←Nat.add_sub_of_le hx,pow_add]
  ring

theorem lead_cancel (h : lineX α ^ m ∣ lead α ^ i * F) : lineX α ^ (m-i) ∣ F := by
  let U := xx 0 + lineX α*xx 1 + lineX α^2*xx 2 + lineX α^3*xx 3
  have eu : lead α = lineX α * U := by unfold U lead;ring
  have hn : ¬lineX α ∣ U := by
    intro hd
    have h₀ : lineX α ∣ xx 0 := by
      have he : U = xx 0 + lineX α*(xx 1 + lineX α*xx 2 + lineX α^2*xx 3) := by
        unfold U; ring
      rw [he] at hd
      exact (dvd_add_left (dvd_mul_right _ _)).mp hd
    have ht := map_dvd (MvPolynomial.eval (fun _ : Coord => (1 : Polynomial k))) h₀
    rw [lineX,MvPolynomial.eval_C,MvPolynomial.eval_X] at ht
    exact (Polynomial.prime_X_sub_C α).not_isUnit (isUnit_of_dvd_one ht)
  rw [eu,mul_pow,mul_assoc] at h
  exact (line_prime α).pow_dvd_of_dvd_mul_left _ (fun hh => hn ((line_prime α).dvd_of_dvd_pow hh))
    (cancel_line h)

end Aster71.Bevel
end
end
end BevelRank

section BevelFree
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


abbrev Idx (a w z q₀ L m : ℕ) := ↥(keys a w z q₀ L m)
def layer (a w z q₀ L m q : ℕ) := Finset.univ.filter fun j : Idx a w z q₀ L m =>
  q = j.val.1.degree

theorem degree_at (j : ↥(layer a w z q₀ L m q)) : q = j.val.val.1.degree :=
  (mem_filter.mp j.property).2

theorem enough (j : ↥(layer a w z q₀ L m q)) : offset L q ≤ j.val.val.1 0 := by
  rw [congrArg (offset L) (degree_at j)]
  exact drop_ok (mem_sigma.mp j.val.property).1

def smaller (j : ↥(layer a w z q₀ L m q)) :
    ↥(DoubleCut.marks a w z q₀ (m-offset L q)) :=
  ⟨⟨drop (offset L q) j.val.val.1,j.val.val.2⟩,by
    obtain ⟨hx,hi⟩ := mem_sigma.mp j.val.property
    obtain ⟨ha,hw,hd,hc,_⟩ := tile.mp hx
    refine mem_sigma.mpr ⟨Hinge.inside.mpr ⟨?_,?_,hd,hc⟩,?_⟩
    · rw [deg_eq] at ha ⊢
      exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.sub_le _ _) le_rfl) le_rfl) le_rfl) ha
    · rw [ord_eq] at hw ⊢
      exact hw
    rw [congrArg (offset L) (degree_at j)]
    exact hi⟩

theorem smaller_inj : Function.Injective (smaller (a:=a) (w:=w) (z:=z) (q₀:=q₀) (L:=L) (m:=m) (q:=q)) := by
  intro i j he
  have hx := drop_inj (enough i) (enough j) (congrArg (fun u => u.val.1) he)
  have ht : i.val.val.2 = j.val.val.2 := congrArg (fun u => u.val.2) he
  exact Subtype.ext (Subtype.ext (Sigma.ext hx (heq_of_eq ht)))

theorem cut_rows {ι : Type} [Fintype ι] (f : ι → Form k) (d : ι → ℕ) (c : ι → k)
    (hf : ∀ j, IsHomogeneous (f j) (d j)) (hr : lineX α ^ m ∣ ∑ j, c j • f j) (q : ℕ) :
    lineX α ^ m ∣ ∑ j : ↥(univ.filter (fun j => q = d j)), c j.val • f j.val := by
  let B := (homogeneousComponent (σ:=Coord) (R:=Polynomial k) q).restrictScalars k
  have he : lineX α ^ m ∣ B (∑ j, c j • f j) := by
    rw [line_coeff] at hr ⊢
    intro x
    rw [LinearMap.restrictScalars_apply,coeff_homogeneousComponent]
    split
    · exact hr x
    exact dvd_zero _
  rw [map_sum] at he
  rw [sum_coe_sort _ (fun j => c j • f j),sum_filter]
  refine Eq.mp (congrArg (fun v => lineX α ^ m ∣ v) (sum_congr rfl ?_)) he
  intro i _
  rw [map_smul,LinearMap.restrictScalars_apply,homogeneousComponent_of_mem (hf i)]
  split <;> simp

variable [CharP k 2130706433]

theorem independent (h : DoubleCut.BalancedC a w z q₀ n) (hm : m ≤ n) (α : k) (L : ℕ) :
    LinearIndependent k (fun j : Idx a w z q₀ L m => col α m j.val.1 j.val.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let f (i : Idx a w z q₀ L m) := colForm α i.val.1 i.val.2
  let d (i : Idx a w z q₀ L m) := i.val.1.degree
  have hf (i) : IsHomogeneous (f i) (d i) := by
    rw [show d i = _ from deg_eq i.val.1]
    exact raw_hom ..
  let q := d j
  let I := layer a w z q₀ L m q
  let v (i : ↥I) := colForm α (smaller i).val.1 (smaller i).val.2
  let b (i : ↥I) := c i.val
  have hs : lineX α ^ m ∣ ∑ i : ↥I, b i • f i.val :=
    cut_rows f d c hf ((project_rows α m c f).mp hc) q
  have hh (i : ↥I) : f i.val = lead α ^ offset L q * v i := drop_form α _ (enough i)
  simp_rw [hh,←mul_smul_comm,←mul_sum] at hs
  have h₀ : lineX α ^ (m-offset L q) ∣ ∑ i, b i • v i := lead_cancel hs
  have hl : LinearIndependent k (fun i : ↥I =>
      DoubleCut.columnListC α a w z q₀ (m-offset L q) (smaller i)) :=
    (h.independent ((Nat.sub_le m _).trans hm) α).comp _ smaller_inj
  exact Fintype.linearIndependent_iff.mp hl b ((project_rows α _ b v).mpr h₀)
    ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem rank (h : DoubleCut.BalancedC a w z q₀ n) (hm : m ≤ n) (α β : k) (L : ℕ) :
    finrank k (area α β a w z q₀ L m) = bill a w z q₀ L m := by
  rw [area_eq]
  have he := finrank_span_eq_card (independent h hm α L)
  rw [Fintype.card_coe,keys_card] at he
  exact he

end Aster71.Bevel
end
end
end BevelFree
end AgMerge_BevelRank

section AgMerge_BevelShadow
set_option autoImplicit false

section BevelShadow
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}
def shadowC (H : Form k) (α β : k) (a w z q₀ L₀ m : ℕ) : Submodule k (Image α m) :=
  (frame k a w z q₀ L₀).map ((channel α β m).comp (LinearMap.mulLeft k H))

def modTestC (H : Form k) (α β : k) (a w z q₀ L₀ m : ℕ) :=
  (shadowC H α β a w z q₀ L₀ m).mkQ.comp (channel α β m)

theorem shadow_leC (hb : H ∈ frame k b u t₀ r₀ L₁) (ha : b ≤ a) (hw : u ≤ w) (hz : t₀ ≤ z) (hr : r₀≤q₀) (hL : L₁≤L₀) :
    shadowC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) m ≤ area α β a w z q₀ L₀ m := by
  rintro _ ⟨F,hF,rfl⟩
  refine ⟨H*F,?_,rfl⟩
  have hg := product hb hF
  rwa [Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr,Nat.add_sub_of_le hL] at hg

theorem modTest_zeroC : modTestC H α β a w z q₀ L₀ m F = 0 ↔
    ∃ G ∈ frame k a w z q₀ L₀,lineX α^m ∣ tube α β (F-H*G) := by
  rw [modTestC,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨G,hG,he⟩
    refine ⟨G,hG,?_⟩
    rw [←channel_zero,map_sub,sub_eq_zero]
    exact he.symm
  rintro ⟨G,hG,he⟩
  rw [←channel_zero,map_sub,sub_eq_zero] at he
  exact ⟨G,hG,he.symm⟩

theorem shadow_dimC (hp : Precision α β H j) (a w z q₀ L₀ m : ℕ) :
    finrank k (shadowC H α β a w z q₀ L₀ m) = finrank k (area α β a w z q₀ L₀ (m-j)) := by
  apply same_rank
  intro F
  change channel α β m (H*F) = 0 ↔ channel α β (m-j) F = 0
  rw [channel_zero,channel_zero,hp.cancel]

theorem modTest_boundC [CharP k 2130706433] (hb : H ∈ frame k b u t₀ r₀ L₁) (ha : b ≤ a)
    (hw : u ≤ w) (hz : t₀ ≤ z) (hr : r₀≤q₀) (hL : L₁≤L₀) (hp : Precision α β H j) (hB : DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n) (hm : m-j ≤ n)
    (P : Submodule k (Form k)) (hP : P ≤ frame k a w z q₀ L₀) :
    finrank k (P.map (modTestC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) m)) + bill (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) (m-j)
      ≤ bill a w z q₀ L₀ m := by
  let f := channel α β m
  let V := shadowC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) m
  have hl : V ≤ (frame k a w z q₀ L₀).map f := shadow_leC hb ha hw hz hr hL
  have h₁ : Module.Finite k ((frame k a w z q₀ L₀).map f) := area_finite
  have hg := cut_domain _ f _ hl
  rw [show finrank k V = bill (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) (m-j) from
    (shadow_dimC hp _ _ _ _ _ m).trans (rank hB hm α β _)] at hg
  have h₂ : Module.Finite k ((frame k a w z q₀ L₀).map (V.mkQ.comp f)) := by
    rw [Submodule.map_comp]
    infer_instance
  change finrank k (P.map (V.mkQ.comp f)) + _ ≤ _
  refine (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
  exact hg.le.trans (area_bound ..)


end Aster71.Bevel
end
end
end BevelShadow

section BevelReserve
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}
def volume (a w z q₀ L₀ d n : ℕ) :=
  ∑ x ∈ tiles a w z q₀ L₀, (n-d*x.degree)

def stock (k : Type) [Field k] (a w l q₀ L₀ d n : ℕ) :=
  seriesSpace k (tiles a w l q₀ L₀) (fun x => n-d*x.degree)

instance stock_finite : Module.Finite k (stock k a w l q₀ L₀ d n) := space_finite

theorem stock_dim (k : Type) [Field k] (a w l q₀ L₀ d n : ℕ) :
    finrank k (stock k a w l q₀ L₀ d n) = volume a w l q₀ L₀ d n := series_dim ..

theorem stock_mem : F ∈ stock k a w l q₀ L₀ d n ↔
    ∀ x ∈ F.support,x ∈ tiles a w l q₀ L₀ ∧ (F.coeff x).natDegree + d*x.degree < n := by
  rw [stock,series_mem]
  exact forall_congr' fun x => forall_congr' fun _ => and_congr_right' (by omega)

theorem stock_le : stock k a w l q₀ L₀ d n ≤ frame k a w l q₀ L₀ :=
  fun _ hF => member.mpr fun x hx => (stock_mem.mp hF x hx).1

theorem stock_iff (hn : 0<n) :
    F ∈ stock k a w z q₀ L₀ d n ↔ F ∈ frame k a w z q₀ L₀ ∧ altitude d F < n := by
  constructor
  · intro h
    refine ⟨stock_le h,?_⟩
    have he : altitude d F ≤ n-1 := by
      refine altitude_iff.mpr fun x hx => ?_
      have := (stock_mem.mp h x hx).2
      omega
    omega
  rintro ⟨h₁,h₂⟩
  exact stock_mem.mpr fun x hx => ⟨member.mp h₁ x hx,(ceiling d F x hx).trans_lt h₂⟩

variable {ι : Type} {pin msg : ι → k}

variable {μ : ι → ℕ}
structure MeterC (b u a w z q₀ L₀ t₀ r₀ L₁ m e δ : ℕ) : Prop where
  size : b ≤ a
  width : u ≤ w
  cap : t₀ ≤ z
  joint : r₀≤q₀
  sloped : L₁≤L₀
  high : ∃ n,m ≤ n ∧ DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n
  /-- The shadow for a given contact order may be computed in a larger frame. -/
  localFee : ∀ j ≤ b+u, ∃ U, L₀ ≤ U ∧
    bill a w z q₀ U (m-e*j) ≤ δ + bill (a-b) (w-u) (z-t₀) (q₀-r₀) (U-L₁) (m-(e+1)*j)

variable {δ : ℕ}

theorem MeterC.fee [CharP k 2130706433] (h : MeterC H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ)
    (hh : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁) (hH : Atom R H) (hp : Precision α β H j) (d n : ℕ) :
    ∃ B, finrank k ((stock k a w z q₀ L₀ d n).map
      (modTestC H α β (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) B (m-e*j))) ≤ δ := by
  obtain ⟨t,ht,hb⟩ := h.high
  obtain ⟨U,hu,hl⟩ := h.localFee j (contact_bound hH hp.divides)
  have he : stock k a w z q₀ L₀ d n ≤ frame k a w z q₀ U := by
    intro F hF
    obtain ⟨hs,hx⟩ := caps.mp (stock_le hF)
    exact caps.mpr ⟨hs,WeightCap.mono hx hu⟩
  refine ⟨U-L₁,?_⟩
  have hh := modTest_boundC (H:=H) hh
    h.size h.width h.cap h.joint (h.sloped.trans hu) hp hb (show m-e*j-j ≤ t by omega)
    (stock k a w z q₀ L₀ d n) he
  rw [Nat.succ_mul,←Nat.sub_sub] at hl
  exact Nat.le_of_add_le_add_right (hh.trans hl)


section
def reserveC (pin msg : ι → k) (μ : ι → ℕ) (H : Form k) (a w z q₀ L₀ d n : ℕ) : Submodule k (Form k) where
  carrier := {F | F ∈ stock k a w z q₀ L₀ d n ∧ congruent pin msg μ H F}
  zero_mem' := ⟨zero_mem _,fun _ => ⟨0,by rw [mul_zero,sub_zero,map_zero];exact dvd_zero _⟩⟩
  add_mem' := by
    rintro F G ⟨hF,h₁⟩ ⟨hG,h₂⟩
    refine ⟨Submodule.add_mem _ hF hG,fun i => ?_⟩
    obtain ⟨F',hf⟩ := h₁ i
    obtain ⟨G',hg⟩ := h₂ i
    use F'+G'
    rw [mul_add,add_sub_add_comm,map_add]
    exact dvd_add hf hg
  smul_mem' := by
    rintro c F ⟨hF,hh⟩
    refine ⟨Submodule.smul_mem _ _ hF,fun i => ?_⟩
    obtain ⟨G,hg⟩ := hh i
    use c • G
    rw [mul_smul_comm,←smul_sub,AlgHom.map_smul_of_tower,Algebra.smul_def]
    exact dvd_mul_of_dvd_right hg _

theorem in_reserveC : F ∈ reserveC pin msg μ H a w z q₀ L₀ d n ↔
    F ∈ stock k a w z q₀ L₀ d n ∧ congruent pin msg μ H F := Iff.rfl

theorem reserve_leC : reserveC pin msg μ H a w z q₀ L₀ d n ≤ stock k a w z q₀ L₀ d n :=
  fun _ hf => hf.1

instance finite_reserveC : Module.Finite k (reserveC pin msg μ H a w z q₀ L₀ d n) :=
  Submodule.finiteDimensional_of_le reserve_leC

variable [Fintype ι]

theorem reserve_boundC [CharP k 2130706433] (h : MeterC H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ)
    (hh : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁) (hH : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    volume a w z q₀ L₀ d n ≤ 262144*δ+finrank k (reserveC pin msg (fun i => m-e*μ i) H a w z q₀ L₀ d n) := by
  choose B hB using fun i => h.fee hh hH (hp i) d n
  let f (i : ι) := modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (B i) (m-e*μ i)
  let T (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
    (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (B i) (m-e*μ i)
  let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
  let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
  have ht := simultaneous (V:=stock k a w z q₀ L₀ d n)
    (W:=reserveC pin msg (fun i => m-e*μ i) H a w z q₀ L₀ d n) (P:=T) f (by
      intro F hF hh
      refine in_reserveC.mpr ⟨hF,fun i => ?_⟩
      obtain ⟨G,_,hg⟩ := modTest_zeroC.mp (hh i)
      exact ⟨G,hg⟩)
  rw [stock_dim] at ht
  refine ht.trans (Nat.add_le_add_right ?_ _)
  rw [←hc,←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ => hB i

end


end Aster71.Bevel
end
end
end BevelReserve
end AgMerge_BevelShadow

section AgMerge_BevelPile
set_option autoImplicit false

section BevelPile
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

def count (a w z q₀ L₀ : ℕ) := (tiles a w z q₀ L₀).card
def shelf (k : Type) [Field k] (l a w z q₀ L₀ : ℕ) := Banner.palette l (frame k a w z q₀ L₀)
def stack (k : Type) [Field k] (l a w z q₀ L₀ h : ℕ) := Banner.palette l (stock k a w z q₀ L₀ 0 h)

theorem in_shelf : P ∈ shelf k l a w z q₀ L₀ ↔ P.natDegree≤l ∧ ∀ i,P.coeff i ∈ frame k a w z q₀ L₀ :=
  mem_palette

theorem in_stack : P ∈ stack k l a w z q₀ L₀ h ↔ P.natDegree≤l ∧ ∀ i,P.coeff i ∈ stock k a w z q₀ L₀ 0 h :=
  mem_palette

theorem stack_le : stack k l a w z q₀ L₀ h ≤ shelf k l a w z q₀ L₀ := palette_mono le_rfl stock_le

theorem stock_full : stock k a w z q₀ L₀ d n ≤ physical k a w w d n := by
  intro F hf
  refine DoubleCut.relax (q₀:=q₀) (z:=z) (series_mem.mpr fun x hx => ⟨?_,(series_mem.mp hf x hx).2⟩)
  exact (mem_filter.mp (series_mem.mp hf x hx).1).1

theorem stack_full : stack k l a w z q₀ L₀ h ≤ slab k l a w h := palette_mono le_rfl stock_full

theorem shelf_full : shelf k l a w z q₀ L₀ ≤ rack k l a w :=
  palette_mono le_rfl (fun _ hf => (Clipped.caps.mp (DoubleCut.caps.mp (caps.mp hf).1).1).1)

instance finite_stack : Module.Finite k (stack k l a w z q₀ L₀ h) :=
  Submodule.finiteDimensional_of_le stack_full

theorem stack_dim (k : Type) [Field k] (l a w z q₀ L₀ h : ℕ) :
    finrank k (stack k l a w z q₀ L₀ h)=(l+1)*(h*count a w z q₀ L₀) := by
  rw [stack,palette_dim,stock_dim,volume]
  simp [count,smul_eq_mul,mul_comm]

theorem cell_mono (ha : a≤b) (hs : L₀≤L₁) :
    frame k a w z q₀ L₀ ≤ frame k b w z q₀ L₁ := by
  intro F hF
  refine member.mpr fun x hx => ?_
  have h := member.mp hF x hx
  rw [tile] at h ⊢
  omega

theorem shelf_product (hF : F ∈ frame k b u r r₀ L₁) (hP : P ∈ shelf k l a w z q₀ L₀) :
    LC F * P ∈ shelf k l (b+a) (u+w) (r+z) (r₀+q₀) (L₁+L₀) := by
  obtain ⟨hd,h⟩ := in_shelf.mp hP
  refine in_shelf.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i => ?_⟩
  rw [Polynomial.coeff_C_mul]
  exact product hF (h i)

theorem shelf_const (D : Polynomial k) (hP : P ∈ shelf k l a w z q₀ L₀) :
    LC (cc D) * P ∈ shelf k l a w z q₀ L₀ := by
  have hc : cc D ∈ frame k 0 0 0 0 0 := caps.mpr ⟨DoubleCut.caps.mpr ⟨const_box D,WeightCap.const _⟩,WeightCap.const _⟩
  simpa only [zero_add] using shelf_product hc hP

theorem thin (hh : 0<h) :
    F ∈ stock k a w z q₀ L₀ 0 h ↔ F ∈ frame k a w z q₀ L₀ ∧ ∀ x,(F.coeff x).natDegree<h := by
  constructor
  · intro hF
    refine ⟨stock_le hF,fun x => ?_⟩
    by_cases hx : x ∈ F.support
    · simpa only [zero_mul,add_zero] using (stock_mem.mp hF _ hx).2
    rw [MvPolynomial.notMem_support_iff.mp hx,Polynomial.natDegree_zero]
    exact hh
  rintro ⟨hF,hg⟩
  exact stock_mem.mpr fun x hx => ⟨member.mp hF x hx,by simpa using hg x⟩

theorem paint (f : Polynomial k → Polynomial k) (hf : f 0=0)
    (hF : F ∈ frame k a w z q₀ L₀) : repaint f F ∈ frame k a w z q₀ L₀ := by
  refine member.mpr fun x hx => member.mp hF x ?_
  by_contra he
  exact mem_support_iff.mp hx (by rw [repaint_coeff f hf,notMem_support_iff.mp he,hf])

theorem divide_cell (hD : 0<D.natDegree) (hF : F ∈ frame k a w z q₀ L₀) :
    ∃ G ∈ stock k a w z q₀ L₀ 0 D.natDegree,∃ R ∈ frame k a w z q₀ L₀,F=G+cc D*R := by
  have hd : (0:Polynomial k)%D=0 := by simp
  have hq : (0:Polynomial k)/D=0 := by simp
  refine ⟨repaint (· % D) F,(thin hD).mpr ⟨paint _ hd hF,fun x => ?_⟩,
    repaint (· / D) F,paint _ hq hF,?_⟩
  · rw [repaint_coeff _ hd]
    exact Polynomial.natDegree_mod_lt _ hD.ne'
  ext x : 1
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_C_mul,repaint_coeff _ hd,repaint_coeff _ hq]
  exact (EuclideanDomain.mod_add_div _ _).symm

theorem divide_shelf (hD : 0<D.natDegree) (hP : P ∈ shelf k l a w z q₀ L₀) :
    ∃ Q ∈ stack k l a w z q₀ L₀ D.natDegree,∃ S ∈ shelf k l a w z q₀ L₀,P=Q+LC (cc D)*S := by
  obtain ⟨hd,h⟩ := in_shelf.mp hP
  have hp (i : Fin (l+1)) := divide_cell hD (h i.val)
  choose G hG R hR he using hp
  let v (i : Fin (l+1)) : stock k a w z q₀ L₀ 0 D.natDegree := ⟨G i,hG i⟩
  let rows₀ (i : Fin (l+1)) : frame k a w z q₀ L₀ := ⟨R i,hR i⟩
  refine ⟨collect l _ v,⟨v,rfl⟩,collect l _ rows₀,⟨rows₀,rfl⟩,?_⟩
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_add,Polynomial.coeff_C_mul]
  rcases lt_or_ge i (l+1) with hi|hi
  · rw [collect_low v hi,collect_low rows₀ hi]
    exact he ⟨i,hi⟩
  rw [collect_high v hi,collect_high rows₀ hi,mul_zero,add_zero]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)


end Aster71.Bevel
end
end
end BevelPile

section BevelTangent
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem first_var : xx 0 ∈ frame k 1 0 0 0 1 := by
  refine member.mpr fun x hx => ?_
  rw [MvPolynomial.support_X,mem_singleton] at hx
  subst x
  rw [tile,ord_eq,deg_eq]
  simp [Finsupp.single_apply]

theorem raise_cell (hh : 0<h) (hF : F ∈ stock k a w z q₀ L₀ 0 h) :
    xx 0 * F ∈ stock k (a+1) w z q₀ (L₀+1) 0 h := by
  obtain ⟨hb,hf⟩ := (thin hh).mp hF
  refine (thin hh).mpr ⟨?_,?_⟩
  · simpa only [zero_add,add_comm 1] using product first_var hb
  rw [mul_comm]
  exact Light.mul_var hh hf _


theorem drop_cell (hh : 0<h) (hF : xx 0 * F ∈ stock k a w z q₀ L₀ 0 h) :
    F ∈ stock k (a-1) w z q₀ (L₀-1) 0 h ∧ (a=0 → F=0) := by
  have ht := Banner.drop_column hh (stock_full hF)
  refine ⟨stock_mem.mpr fun x hx => ?_,ht.2⟩
  have hz : Finsupp.single (0:Coord) 1 + x ∈ (xx 0 * F).support := by
    rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_X_mul]
    exact MvPolynomial.mem_support_iff.mp hx
  have he := (stock_mem.mp hF _ hz).1
  rw [tile,deg_eq] at he
  have hx' := (phys_mem.mp ht.1 x hx)
  have hy := entry.mp hx'.1
  simp only [Finsupp.add_apply,Finsupp.single_apply] at he
  norm_num at he
  exact ⟨tile.mpr ⟨hy.1,hy.2.1,by omega,by omega,by rw [deg_eq];omega⟩,hx'.2⟩

theorem stock_mono (ha : a≤b) (hs : L₀≤L₁) : stock k a w z q₀ L₀ 0 h ≤ stock k b w z q₀ L₁ 0 h := by
  intro F hF
  refine stock_mem.mpr fun x hx => ⟨?_,(stock_mem.mp hF x hx).2⟩
  exact member.mp (cell_mono ha hs (stock_le hF)) x hx

theorem raise_one (hh : 0<h) (hP : P ∈ stack k l a w z q₀ L₀ h) :
    tangent k*P ∈ stack k (l+1) (a+1) w z q₀ (L₀+1) h := by
  obtain ⟨hd,hc⟩ := in_stack.mp hP
  refine in_stack.mpr ⟨Polynomial.natDegree_mul_le.trans ?_,fun i => ?_⟩
  · rw [tangent_degree]
    omega
  rw [tangent_coeff]
  refine Submodule.sub_mem _ ?_ (raise_cell hh (hc i))
  cases i with
  | zero => rw [Polynomial.coeff_X_mul_zero];exact Submodule.zero_mem _
  | succ i => rw [Polynomial.coeff_X_mul];exact stock_mono (Nat.le_succ _) (Nat.le_succ _) (hc i)

theorem drop_coeff (hh : 0<h) (hP : tangent k*P ∈ stack k l a w z q₀ L₀ h) (i : ℕ) :
    P.coeff i ∈ stock k (a-1) w z q₀ (L₀-1) 0 h ∧ (a=0 → P.coeff i=0) := by
  induction i with
  | zero =>
    apply drop_cell hh
    have he := (in_stack.mp hP).2 0
    rw [tangent_coeff,Polynomial.coeff_X_mul_zero,zero_sub] at he
    exact (Submodule.neg_mem_iff _).mp he
  | succ i ih =>
    apply drop_cell hh
    have he := (in_stack.mp hP).2 (i+1)
    rw [tangent_coeff,Polynomial.coeff_X_mul] at he
    exact (Submodule.sub_mem_iff_right _ (stock_mono (Nat.sub_le _ _) (Nat.sub_le _ _) ih.1)).mp he

theorem drop_one (hh : 0<h) (hP : tangent k*P ∈ stack k l a w z q₀ L₀ h) :
    P ∈ stack k (l-1) (a-1) w z q₀ (L₀-1) h ∧ (a=0 → P=0) := by
  refine ⟨in_stack.mpr ⟨?_,fun i => (drop_coeff hh hP i).1⟩,fun ha => ?_⟩
  · by_cases he : P=0
    · rw [he,Polynomial.natDegree_zero];omega
    have hd := (in_stack.mp hP).1
    rw [Polynomial.natDegree_mul (tangent_ne _) he,tangent_degree] at hd
    omega
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (drop_coeff hh hP i).2 ha

theorem raise_many (hh : 0<h) (hP : P ∈ stack k l a w z q₀ L₀ h) (b : ℕ) :
    tangent k ^ b * P ∈ stack k (l+b) (a+b) w z q₀ (L₀+b) h := by
  induction b with
  | zero => simpa only [pow_zero,one_mul,add_zero] using hP
  | succ b ih =>
    rw [pow_succ',mul_assoc]
    exact raise_one hh ih

theorem drop_many (hh : 0<h) (hP : tangent k ^ b * P ∈ stack k l a w z q₀ L₀ h) :
    P ∈ stack k (l-b) (a-b) w z q₀ (L₀-b) h ∧ (a < b → P=0) := by
  induction b generalizing l a L₀ with
  | zero =>
    rw [pow_zero,one_mul] at hP
    exact ⟨hP,by omega⟩
  | succ b ih =>
    rw [pow_succ',mul_assoc] at hP
    obtain ⟨hq,he⟩ := drop_one hh hP
    obtain ⟨hs,hz⟩ := ih hq
    simp only [Nat.sub_sub,add_comm 1] at hs
    refine ⟨hs,fun ha => ?_⟩
    by_cases h₀ : a=0
    · exact (mul_eq_zero.mp (he h₀)).resolve_left (pow_ne_zero _ (tangent_ne k))
    exact hz (by omega)

def remainderCell (k : Type) [Field k] (l a w z q₀ L₀ h b : ℕ) :=
  if b≤a then stack k (l-b) (a-b) w z q₀ (L₀-b) h else ⊥

theorem remainder_eq (hD : 0<D.natDegree) (hl : b≤l) (hs : a≤L₀) (w z q₀ : ℕ) :
    stack k l a w z q₀ L₀ D.natDegree ⊓ atPole D b =
      (remainderCell k l a w z q₀ L₀ D.natDegree b).map (LinearMap.mulLeft k (tangent k ^ b)) := by
  apply le_antisymm
  · intro P hP
    obtain ⟨hp,he⟩ := Submodule.mem_inf.mp hP
    obtain ⟨Q,rfl⟩ := (residue_pole hD (stack_full hp)).mp he
    refine ⟨Q,?_,rfl⟩
    obtain ⟨hq,hz⟩ := drop_many hD hp
    rw [remainderCell]
    split
    · exact hq
    change Q=0
    exact hz (by omega)
  rintro _ ⟨P,hP,rfl⟩
  change tangent k ^ b * P ∈ _
  refine Submodule.mem_inf.mpr ⟨?_,tangent_mem D b P⟩
  rw [remainderCell] at hP
  split at hP
  · rename_i ha
    have hh := raise_many hD hP b
    rwa [Nat.sub_add_cancel hl,Nat.sub_add_cancel ha,Nat.sub_add_cancel (ha.trans hs)] at hh
  change P=0 at hP
  rw [hP,mul_zero]
  exact Submodule.zero_mem _


end Aster71.Bevel
end
end
end BevelTangent

section BevelDepth
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def poleImg (D : Polynomial k) (l a w z q₀ L₀ b : ℕ) :=
  (shelf k l a w z q₀ L₀).map (testPole D b)

def topImg (D : Polynomial k) (l a w z q₀ L₀ b : ℕ) :=
  (stack k l a w z q₀ L₀ D.natDegree).map (testPole D b)

def endImg (D : Polynomial k) (l a w z q₀ L₀ b : ℕ) :=
  (shelf k l a w z q₀ L₀).map (liftPole D b)

theorem decompose (hD : 0 < D.natDegree) (l a w z q₀ L₀ b : ℕ) :
    poleImg D l a w z q₀ L₀ b=topImg D l a w z q₀ L₀ b ⊔ endImg D l a w z q₀ L₀ b := by
  apply le_antisymm
  · rintro _ ⟨P,hP,rfl⟩
    obtain ⟨Q,hQ,S,hS,rfl⟩ := divide_shelf hD hP
    rw [map_add]
    exact Submodule.add_mem_sup ⟨Q,hQ,rfl⟩ ⟨S,hS,rfl⟩
  refine sup_le (Submodule.map_mono stack_le) ?_
  rintro _ ⟨P,hP,rfl⟩
  exact ⟨_,shelf_const D hP,rfl⟩

theorem disjoint (hD : 0 < D.natDegree) (l a w z q₀ L₀ b : ℕ) :
    Disjoint (topImg D l a w z q₀ L₀ b) (endImg D l a w z q₀ L₀ b) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨P,hP,rfl⟩ ⟨Q,_,he⟩
  rw [lift_apply] at he
  rw [pole_eq_zero]
  apply pole_separate (Q:=Q) hD (stack_full hP)
  rw [←pole_eq_zero,map_sub,he,sub_self]

instance top_finite : Module.Finite k (topImg D l a w z q₀ L₀ b) := by
  unfold topImg
  infer_instance

def deficit (l a w z q₀ L₀ b : ℕ) :=
  if b≤a then (l-b+1)*count (a-b) w z q₀ (L₀-b) else 0

theorem end_finite (hn : D≠0) (ih : Module.Finite k (poleImg D l a w z q₀ L₀ b)) :
    Module.Finite k (endImg D l a w z q₀ L₀ (b+1)) := by
  have hs := @shift_finite k _ (Labels k) _ _ (shelf k l a w z q₀ L₀) (atPole D (b+1)) (atPole D b)
  have hh := hs (LinearMap.mulLeft k (LC (cc D)))
  have hp := hh (fun x => pole_shift (b:=b) (P:=x) hn)
  have ht := hp ih
  exact ht

theorem end_rank (hn : D≠0) (l a w z q₀ L₀ b : ℕ) :
    finrank k (endImg D l a w z q₀ L₀ (b+1))=finrank k (poleImg D l a w z q₀ L₀ b) := by
  have hs := @shift_rank k _ (Labels k) _ _ (shelf k l a w z q₀ L₀) (atPole D (b+1)) (atPole D b)
  have hh := hs (LinearMap.mulLeft k (LC (cc D)))
  have hp := hh (fun x => pole_shift (b:=b) (P:=x) hn)
  exact hp

theorem base_rank (D : Polynomial k) (l a w z q₀ L₀ : ℕ) : poleImg D l a w z q₀ L₀ 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨P,hP,rfl⟩
  rw [Submodule.mem_bot,pole_eq_zero,pole_zero]
  exact Submodule.mem_top

theorem all_finite (hD : 0<D.natDegree) (l a w z q₀ L₀ b : ℕ) :
    Module.Finite k (poleImg D l a w z q₀ L₀ b) := by
  induction b with
  | zero => rw [base_rank];infer_instance
  | succ b ih =>
    have hn : D≠0 := Polynomial.ne_zero_of_natDegree_gt hD
    have ht : Module.Finite k (endImg D l a w z q₀ L₀ (b+1)) :=
      end_finite hn ih
    rw [decompose hD]
    exact finite_sup (topImg D l a w z q₀ L₀ (b+1)) (endImg D l a w z q₀ L₀ (b+1)) top_finite ht

theorem rank_step (hD : 0<D.natDegree) (l a w z q₀ L₀ b : ℕ) :
    finrank k (poleImg D l a w z q₀ L₀ (b+1))=
      finrank k (topImg D l a w z q₀ L₀ (b+1))+finrank k (poleImg D l a w z q₀ L₀ b) := by
  have hn := Polynomial.ne_zero_of_natDegree_gt hD
  have hi := all_finite hD l a w z q₀ L₀ b
  have ht : Module.Finite k (endImg D l a w z q₀ L₀ (b+1)) :=
    end_finite hn hi
  rw [decompose hD]
  have he := @add_dim k _ _ _ _ (topImg D l a w z q₀ L₀ (b+1)) (endImg D l a w z q₀ L₀ (b+1))
    top_finite ht (disjoint hD l a w z q₀ L₀ (b+1))
  rw [he]
  exact congrArg (finrank k (topImg D l a w z q₀ L₀ (b+1)) + ·) (end_rank hn l a w z q₀ L₀ b)

theorem top_rank (hD : 0<D.natDegree) (hl : b≤l) (hs : a≤L₀) (w z q₀ : ℕ) :
    finrank k (topImg D l a w z q₀ L₀ b)+D.natDegree*deficit l a w z q₀ L₀ b =
      D.natDegree*((l+1)*count a w z q₀ L₀) := by
  have hr := image_kernel (M:=Labels k) (stack k l a w z q₀ L₀ D.natDegree) (atPole D b)
  have hh : Function.Injective (LinearMap.mulLeft k (tangent k ^ b)) :=
    fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ (tangent_ne k)) h
  rw [remainder_eq hD hl hs,inj_map_dim (k:=k) (M:=Labels k) (N:=Labels k) (remainderCell k l a w z q₀ L₀ D.natDegree b) (f:=LinearMap.mulLeft k (tangent k^b)) hh,stack_dim] at hr
  change finrank k (topImg D l a w z q₀ L₀ b)+finrank k (remainderCell k l a w z q₀ L₀ D.natDegree b)=_ at hr
  rw [mul_left_comm D.natDegree,←hr]
  apply congrArg (Nat.add _)
  rw [deficit,remainderCell]
  by_cases hh : b≤a
  · rw [ite_eq_left hh,ite_eq_left hh,stack_dim];ring
  rw [ite_eq_right hh,ite_eq_right hh,mul_zero,finrank_bot]

theorem rank_depth (hD : 0<D.natDegree) (hb : b≤l) (hs : a≤L₀) (w z q₀ : ℕ) :
    finrank k (poleImg D l a w z q₀ L₀ b)+D.natDegree*(∑ j ∈ range b,deficit l a w z q₀ L₀ (j+1))=
      D.natDegree*(b*((l+1)*count a w z q₀ L₀)) := by
  induction b with
  | zero => rw [base_rank,finrank_bot,sum_range_zero,zero_mul,mul_zero,zero_add]
  | succ b ih =>
    rw [rank_step hD,sum_range_succ,mul_add,add_comm (D.natDegree * _),add_add_add_comm,
      top_rank hD hb hs,ih (by omega)]
    ring


end Aster71.Bevel
end
end
end BevelDepth

section BevelExact
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def degree (a w z p L₀ : ℕ) := ∑ x ∈ tiles a w z p L₀,x.degree
def depth (a w z p L₀ : ℕ) := ∑ x ∈ tiles a w z p L₀,(x 1+x 2+x 3)
def poles (a w z p L₀ : ℕ) := ∑ x ∈ tiles a w z p L₀,(x 0+1).choose 2

def raise0 (v : ℕ) (x : Shape) : Shape := vec (x 0+v) (x 1) (x 2) (x 3)
def drop0 (v : ℕ) (x : Shape) : Shape := vec (x 0-v) (x 1) (x 2) (x 3)

theorem grow (v : ℕ) (x : Shape) : drop0 v (raise0 v x)=x := by
  ext i;fin_cases i
  · exact Nat.add_sub_cancel _ _
  all_goals rfl

theorem shrink (h : v≤x 0) : raise0 v (drop0 v x)=x := by
  ext i;fin_cases i
  · exact Nat.sub_add_cancel h
  all_goals rfl

theorem add_cap (x : Shape) (v a w z p L₀ : ℕ) :
    raise0 v x ∈ tiles (a+v) w z p (L₀+v) ↔ x ∈ tiles a w z p L₀ := by
  rw [tile,tile,ord_eq,deg_eq,ord_eq x,deg_eq x]
  change (x 0+v+x 1+x 2+x 3≤a+v ∧ x 1+2*x 2+3*x 3≤w ∧ x 3≤z ∧ x 2+x 3≤p ∧
    x 0+v+x 1+x 2+x 3+(x 1+x 2+x 3)≤L₀+v) ↔ _
  omega

theorem deficit_sum (hj : j<l) (hs : a≤L₀) (w z p : ℕ) :
    deficit l a w z p L₀ (j+1) = ∑ x ∈ tiles a w z p L₀,if j<x 0 then (l-j) else 0 := by
  rw [←sum_filter,sum_const,smul_eq_mul,mul_comm,deficit]
  split
  · rename_i he
    rw [show l-(j+1)+1=l-j by omega,count]
    apply congrArg ((l-j)*·)
    refine card_nbij' (raise0 (j+1)) (drop0 (j+1)) ?_ ?_ ?_ ?_
    · intro x hx
      have h := (add_cap x (j+1) _ _ _ _ _).mpr hx
      rw [Nat.sub_add_cancel he,Nat.sub_add_cancel (he.trans hs)] at h
      exact mem_filter.mpr ⟨h,show j<x 0+(j+1) by omega⟩
    · intro x hx
      obtain ⟨h,hx'⟩ := mem_filter.mp hx
      change drop0 (j+1) x ∈ tiles (a-(j+1)) w z p (L₀-(j+1))
      rw [←add_cap _ (j+1),shrink (by omega : j+1≤x 0),Nat.sub_add_cancel he,Nat.sub_add_cancel (he.trans hs)]
      exact h
    · exact fun x _ => grow _ _
    · exact fun _ hx => shrink (mem_filter.mp hx).2
  · rename_i he
    have hg : (tiles a w z p L₀).filter (fun x => j<x 0)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,hy⟩ := mem_filter.mp hx
      have hz := (tile.mp hx).1
      rw [deg_eq] at hz;omega
    rw [hg,card_empty,mul_zero]

theorem penalty_sum (hv : v≤l) :
    (∑ j ∈ range v,(l-j))+(v+1).choose 2 = (l+1)*v := by
  induction v with
  | zero => simp
  | succ v ih =>
    specialize ih (by omega)
    rw [sum_range_succ,Nat.choose_succ_succ' (v+1) 1,Nat.choose_one_right,Nat.mul_succ,show 1+1=(2:ℕ) by rfl]
    omega

theorem total_loss (ha : a≤b) (hb : b≤l) (hs : a≤L₀) (w z p : ℕ) :
    (∑ j ∈ range b,deficit l a w z p L₀ (j+1))+poles a w z p L₀+(l+1)*depth a w z p L₀ =
    (l+1)*degree a w z p L₀ := by
  have hh : (∑ j ∈ range b,deficit l a w z p L₀ (j+1)) =
      ∑ x ∈ tiles a w z p L₀,∑ j ∈ range b,if j<x 0 then l-j else 0 := by
    rw [sum_comm (s:=tiles a w z p L₀)]
    exact sum_congr rfl fun j hj => deficit_sum ((mem_range.mp hj).trans_le hb) hs w z p
  rw [hh,poles,depth,degree,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hd := (tile.mp hx).1
  rw [deg_eq] at hd
  have hf : (range b).filter (fun j => j<x 0)=range (x 0) := by
    ext j
    rw [mem_filter,mem_range,mem_range];omega
  rw [←sum_filter,hf,penalty_sum (by omega),deg_eq,←Nat.mul_add]
  ring

theorem exact_rank (hD : 0<D.natDegree) (ha : a≤b) (hb : b≤l) (hs : a≤L₀) (w z p : ℕ) :
    finrank k (poleImg D l a w z p L₀ b)+D.natDegree*((l+1)*degree a w z p L₀)=
    D.natDegree*((l+1)*(b*count a w z p L₀+depth a w z p L₀)+poles a w z p L₀) := by
  rw [←total_loss ha hb hs,mul_add,mul_add,←add_assoc,←add_assoc,rank_depth hD hb hs]
  ring

end Aster71.Bevel
end
end
end BevelExact
end AgMerge_BevelPile

section AgMerge_BevelStore
set_option autoImplicit false

section BevelStore
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem rack_cC (hF : F ∈ frame k a w z q₀ L₀) : LC F ∈ shelf k 0 a w z q₀ L₀ := by
  refine in_shelf.mpr ⟨by simp,fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_C_zero];exact hF
  | succ i => rw [Polynomial.coeff_C_succ];exact zero_mem _

theorem rack_xC (hP : P ∈ shelf k l a w z q₀ L₀) : P*LV ∈ shelf k (l+1) a w z q₀ L₀ := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  refine in_shelf.mpr ⟨(Polynomial.natDegree_mul_le).trans
    (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_mul_X_zero];exact zero_mem _
  | succ i => rw [Polynomial.coeff_mul_X];exact hf i

theorem rack_lineC (hP : P ∈ shelf k l a w z q₀ L₀) (A B : Polynomial k) :
    P*line A B ∈ shelf k (l+1) a w z q₀ L₀ := by
  have h₁ := shelf_const A (rack_xC hP)
  have h₂ := shelf_const B hP
  rw [Banner.line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
  have h₃ : shelf k l a w z q₀ L₀ ≤ shelf k (l+1) a w z q₀ L₀ := palette_mono (Nat.le_succ l) le_rfl
  exact Submodule.add_mem _ h₁ (h₃ h₂)

theorem rack_line_powC (hP : P ∈ shelf k l a w z q₀ L₀) (A B : Polynomial k) (i : ℕ) :
    P*line A B^i ∈ shelf k (l+i) a w z q₀ L₀ := by
  induction i with
  | zero => rwa [pow_zero,mul_one,add_zero]
  | succ i ih =>
    rw [pow_succ,←mul_assoc,←Nat.add_assoc]
    exact rack_lineC ih A B

theorem polar_rackC (hP : P ∈ shelf k l a w z q₀ L₀) (A B C D : Polynomial k) :
    polar l (line A B) (line C D) P ∈ shelf k l a w z q₀ L₀ := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  rw [polar_sum hd]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hx := rack_line_powC (rack_line_powC (rack_cC (hf i)) A B i) C D (l-i)
  rwa [zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx

theorem stable_axis (A : Axis k) (P : Labels k) (hp : P ∈ shelf k l a w z q₀ L₀) :
    A.swap l P ∈ shelf k l a w z q₀ L₀ :=
  polar_rackC hp _ _ _ _

theorem linear_lowerC (a w z q₀ L₀ d n : ℕ) :
    n*count a w z q₀ L₀ ≤ volume a w z q₀ L₀ d n+d*degree a w z q₀ L₀ := by
  rw [count,mul_comm,←smul_eq_mul,←sum_const,volume,degree,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _ => by omega

theorem linear_exactC (hn : d*a≤n) (w z q₀ L₀ : ℕ) :
    n*count a w z q₀ L₀ = volume a w z q₀ L₀ d n+d*degree a w z q₀ L₀ := by
  rw [count,mul_comm,←smul_eq_mul,←sum_const,volume,degree,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun x hx =>
    (Nat.sub_add_cancel ((Nat.mul_le_mul_left d (tile.mp hx).1).trans hn)).symm


theorem stretchC (hh : H ∈ frame k c u t₀ r₀ L₁) (hc : c≤a) (hu : u≤w) (hz : t₀≤z) (hr : r₀≤q₀) (hL : L₁≤L₀)
    (hP : P ∈ shelf k l (a-c) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) : LC H*P ∈ shelf k l a w z q₀ L₀ := by
  have hx := shelf_product hh hP
  rwa [Nat.add_sub_of_le hc,Nat.add_sub_of_le hu,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr,Nat.add_sub_of_le hL] at hx

def store (pin msg : ι → k) (μ : ι → ℕ) (H : Form k) (D : Polynomial k)
    (π : Labels k →ₗ[k] Labels k) (l a w z q₀ L₀ t₀ r₀ L₁ d n : ℕ) :=
  curtail (k:=k) (M:=Labels k) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ L₀ d n)) (LinearMap.mulLeft k (LC H)) π

theorem in_store : P ∈ store pin msg μ H D π l a w z q₀ L₀ t₀ r₀ L₁ d n ↔
    P ∈ Banner.palette l (reserveC pin msg μ H a w z q₀ L₀ d n) ∧
      ∃ S ∈ shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁),π P-LC H*S ∈ atPole D a := by
  unfold store
  exact in_curtail (M:=Labels k) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ L₀ d n))
    (LinearMap.mulLeft k (LC H)) π P

theorem store_le : store pin msg μ H D π l a w z q₀ L₀ t₀ r₀ L₁ d n ≤ Banner.palette l (stock k a w z q₀ L₀ d n) :=
  fun _ hp => palette_mono le_rfl reserve_leC (in_store.mp hp).1

theorem store_sub : store pin msg μ H D π l a w z q₀ L₀ t₀ r₀ L₁ d n ≤ archive pin msg μ H D π l a w d n := by
  intro P hp
  obtain ⟨hP,S,hS,he⟩ := in_store.mp hp
  refine in_archive.mpr ⟨palette_mono le_rfl ?_ hP,S,shelf_full hS,he⟩
  intro F hF
  exact ⟨stock_full hF.1,hF.2⟩

instance store_finite : Module.Finite k (store pin msg μ H D π l a w z q₀ L₀ t₀ r₀ L₁ d n) :=
  Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) store_sub

theorem store_rank (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (ha : H.totalDegree≤a) (hw : Raw.index H≤w) (hz : t₀≤z) (hr : r₀≤q₀) (hL : L₁≤L₀)
    (ht : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (pin msg : ι → k) (μ : ι → ℕ) (d n : ℕ) :
    (l+1)*finrank k (reserveC pin msg μ H a w z q₀ L₀ d n)+
        finrank k (poleImg D l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) a) ≤
      finrank k (poleImg D l a w z q₀ L₀ a)+finrank k (store pin msg μ H D π l a w z q₀ L₀ t₀ r₀ L₁ d n) := by
  have hs := @curtail_bound k _ (Labels k) _ _ (shelf k l a w z q₀ L₀) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ L₀ d n))
  have h₁ := hs (LinearMap.mulLeft k (LC H)) π
  have h₂ := h₁ (all_finite hD l a w z q₀ L₀ a) (palette_finite (l:=l) (V:=reserveC pin msg μ H a w z q₀ L₀ d n))
  have h₃ := h₂ (fun P hP => hp P (palette_mono le_rfl (reserve_leC.trans stock_le) hP))
  have h₄ := h₃ (fun P hP => stretchC ht ha hw hz hr hL hP)
  have h₅ := h₄ (fun P => pole_cancel (P:=P) (b:=a) hh (Polynomial.ne_zero_of_natDegree_gt hD))
  rw [←palette_dim]
  exact h₅


end Aster71.Bevel
end
end
end BevelStore

section BevelCash
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def creditC (l a w z q₀ L₀ t₀ r₀ L₁ b u n L h : ℕ) :=
  (l+1)*(n*count a w z q₀ L₀+L*count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+
    h*depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))+h*poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)

def debitC (l a w z q₀ L₀ t₀ r₀ L₁ b u n h δ c : ℕ) :=
  (l+1)*(n*count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*degree a w z q₀ L₀+h*depth a w z q₀ L₀+262144*δ+c)+h*poles a w z q₀ L₀


theorem residual_columnsC {L : ℕ} (hn : L+131071*(a-b)≤n) (w z q₀ L₀ h : ℕ) :
    (n+h*a)*count (a-b) w z q₀ L₀ =
      volume (a-b) w z q₀ L₀ (131071+h) (n+h*a-L)+(131071+h)*degree (a-b) w z q₀ L₀+L*count (a-b) w z q₀ L₀ := by
  have he : (131071+h)*(a-b) ≤ n+h*a-L := by
    rw [add_mul]
    have := Nat.mul_le_mul_left h (Nat.sub_le a b)
    omega
  rw [←linear_exactC he,←add_mul,Nat.sub_add_cancel (by omega)]

variable [Fintype ι] [CharP k 2130706433]

theorem archive_surplusC (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hl : a≤l) (hs₀ : a≤L₀) (hs₁ : a-H.totalDegree ≤ L₀-L₁)
    (ht : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : MeterC H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ)
    (hn : altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debitC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c <
      creditC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree) :
    (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁)
      (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
      finrank k (store pin msg (fun i => m-e*μ i) H D π l a w z q₀ L₀ t₀ r₀ L₁ (131071+D.natDegree)
        (n+D.natDegree*a)) := by
  let h := D.natDegree
  let L := altitude (131071+h) H
  let b := H.totalDegree
  let u := Raw.index H
  have h₁ := linear_lowerC a w z q₀ L₀ (131071+h) (n+h*a)
  have h₂ := residual_columnsC hn (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) h
  have h₃ := exact_rank hD (show a≤a from le_rfl) hl hs₀ w z q₀
  have h₄ := exact_rank hD (show a-b≤a from Nat.sub_le _ _) hl hs₁ (w-u) (z-t₀) (q₀-r₀)
  have h₅ := reserve_boundC hM ht hh hf hc (131071+h) (n+h*a)
  have h₆ := store_rank hh hD hM.size hM.width hM.cap hM.joint hM.sloped ht hp pin msg (fun i => m-e*μ i)
    (131071+h) (n+h*a)
  exact paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
    (degree a w z q₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) (depth a w z q₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
    (poles a w z q₀ L₀) (poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg


end Aster71.Bevel
end
end
end BevelCash
end AgMerge_BevelStore

set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def topPair {B : Type} [CommSemiring B] (F : MvPolynomial Coord B) :=
  weightedTotalDegree DoubleCut.tag F

theorem pair_mul (hf : F≠0) (hg : G≠0) : topPair (F*G)=topPair F+topPair G := by
  let L := FractionRing (Polynomial k)
  let φ := MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
  have he (T : Form k) : topPair (φ T) = topPair T := by
    unfold topPair weightedTotalDegree φ
    rw [base_support]
  rw [←he,map_mul,topPair,weight_mul _ (base_ne hf) (base_ne hg)]
  exact congrArg₂ Nat.add (he F) (he G)

def topSlope {B : Type} [CommSemiring B] (F : MvPolynomial Coord B) :=
  weightedTotalDegree slope F

theorem slope_mul (hf : F≠0) (hg : G≠0) : topSlope (F*G)=topSlope F+topSlope G := by
  let L := FractionRing (Polynomial k)
  let φ := MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
  have he (T : Form k) : topSlope (φ T) = topSlope T := by
    unfold topSlope weightedTotalDegree φ
    rw [base_support]
  rw [←he,map_mul,topSlope,weight_mul _ (base_ne hf) (base_ne hg)]
  exact congrArg₂ Nat.add (he F) (he G)

theorem joint_box : F ∈ frame k a w z q₀ L₀ ↔
    F.totalDegree≤a ∧ Raw.index F≤w ∧ Clipped.endWeight F≤z ∧ topPair F≤q₀ ∧ topSlope F≤L₀ := by
  rw [caps,DoubleCut.caps,Clipped.clipped_box,topPair,topSlope]
  simp only [weightedTotalDegree,Finset.sup_le_iff,WeightCap]
  tauto

theorem index_caps (H : Form k) :
    Clipped.endWeight H ≤ Raw.index H ∧ topPair H ≤ Raw.index H := by
  constructor
  · refine Finset.sup_le fun x hx => ?_
    rw [Clipped.tag_eq]
    have he : ord x≤Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
    rw [ord_eq] at he
    omega
  · refine Finset.sup_le fun x hx => ?_
    rw [DoubleCut.tag_eq]
    have he : ord x≤Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
    rw [ord_eq] at he
    omega

theorem slope_range (H : Form k) : H.totalDegree ≤ topSlope H ∧
    topSlope H ≤ H.totalDegree+Raw.index H := by
  constructor
  · refine Finset.sup_le fun x hx => ?_
    have he : Finsupp.weight slope x ≤ topSlope H := Finset.le_sup (f:=fun x : Shape => Finsupp.weight slope x) hx
    rw [slope_eq] at he
    change x.degree ≤ topSlope H
    omega
  · refine Finset.sup_le fun x hx => ?_
    rw [slope_eq]
    have he : ord x≤Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
    have ht : x.degree ≤ H.totalDegree := le_totalDegree hx
    rw [ord_eq] at he
    omega

def multipleC (H : Form k) (a w z q₀ L₀ t₀ r₀ L₁ d n : ℕ) :=
  (stock k (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) d
    (n-altitude d H)).map (LinearMap.mulLeft k H)

instance multiple_finiteC : Module.Finite k (multipleC H a w z q₀ L₀ t₀ r₀ L₁ d n) := by
  unfold multipleC
  infer_instance

theorem multiple_dimC (H : Form k) (a w z q₀ L₀ t₀ r₀ L₁ d n : ℕ) :
    finrank k (multipleC H a w z q₀ L₀ t₀ r₀ L₁ d n) ≤
      volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) d (n-altitude d H) := by
  rw [←stock_dim k]
  exact Submodule.finrank_map_le ..

theorem factor_physicalC (ht : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hF : F ∈ stock k a w z q₀ L₀ d n) (hd : H ∣ F) :
    F ∈ multipleC H a w z q₀ L₀ t₀ r₀ L₁ d n := by
  by_cases h₀ : F = 0
  · rw [h₀]
    exact zero_mem _
  obtain ⟨x,hx⟩ := support_nonempty.mpr h₀
  have hn := (Nat.zero_le _).trans_lt (stock_mem.mp hF _ hx).2
  obtain ⟨G,rfl⟩ := hd
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h₀
  obtain ⟨hb,hh⟩ := (stock_iff hn).mp hF
  rw [joint_box,totalDegree_mul_of_isDomain h₁ h₂,index_mul h₁ h₂,
    Clipped.endWeight_eq,degreeOf_mul_eq h₁ h₂,←Clipped.endWeight_eq H,←Clipped.endWeight_eq G,pair_mul h₁ h₂,slope_mul h₁ h₂] at hb
  rw [altitude_mul h₁ h₂] at hh
  have ⟨hv,hq⟩ := index_caps G
  have hs := (slope_range G).2
  refine ⟨G,(stock_iff (by omega)).mpr ⟨joint_box.mpr ⟨by omega,by omega,by omega,by omega,by omega⟩,by omega⟩,rfl⟩


variable {V : Submodule k (Labels k)}
theorem layer_stopC (htop : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp₀ : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hv : V≤Banner.palette l (stock k a w z q₀ L₀ d n))
    (hh : ∀ P ∈ Banner.layer V H l a w d n r,LC H ∣ P) :
    finrank k (Banner.layer V H l a w d n r) ≤ (l+1)*volume (a-H.totalDegree)
      (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) d (n-Raw.altitude d H) := by
  have he : Banner.layer V H l a w d n r ≤ Banner.palette l (multipleC H a w z q₀ L₀ t₀ r₀ L₁ d n) := by
    intro P hP
    obtain ⟨hd,hf⟩ := mem_palette.mp (hv hP.1)
    have ht := (Polynomial.C_dvd_iff_dvd_coeff H P).mp (hh P hP)
    exact mem_palette.mpr ⟨hd,fun i => factor_physicalC htop hp₀ hsl (hf i) (ht i)⟩
  refine (Submodule.finrank_mono (R:=k) (M:=Labels k) he).trans ?_
  rw [palette_dim]
  exact Nat.mul_le_mul_left _ (multiple_dimC ..)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {M : Type} [AddCommGroup M] [Module E M] {ρ : Labels k → M}
  {V : Submodule k (Labels k)} {bill : ℕ → ℕ}

variable {cap : ℕ → Submodule E M} {fees bdr : ℕ → ℕ}

theorem sieveC [Module.Finite k V] (hz : faithful H E ρ) (htop : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp₀ : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hv : V≤Banner.palette l (stock k a w z q₀ L₀ d n))
    (h₀ : cap 0=⊥) (hc : Monotone cap)
    (hf : ∀ t,Module.Finite E (cap t)) (hm : ∀ t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*fees t)
    (hV : ∀ P ∈ V,ρ P ∈ cap (w+1))
    (hg : ∑ t ∈ range (w+1),fees t*bdr t ≤ c)
    (hp : (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H)
      (z-t₀) (q₀-r₀) (L₀-L₁) d (n-Raw.altitude d H) < finrank k V) :
    ∃ t≤w,∃ y ∈ fleet E ρ (Banner.layer V H l a w d n (bdr t)),y ∈ cap (t+1) ∧ y≠0 := by
  by_contra! hx
  have hr : ∀ t≤w,Disjoint (fleet E ρ (Banner.layer V H l a w d n (bdr t))) (cap (t+1)) :=
    fun t ht => Submodule.disjoint_def.mpr (hx t ht)
  have hs : ∀ P ∈ Banner.layer V H l a w d n (bdr w),LC H ∣ P :=
    fun P hP => zero_factor hz (hx w le_rfl _ (enters hP) (hV P hP.1))
  have hh : ∑ r ∈ range (bdr w),due w (fun t => (l+1)*fees t) bdr r ≤ (l+1)*c := by
    apply (due_total ..).trans
    simp_rw [Nat.mul_assoc]
    rw [←mul_sum]
    exact Nat.mul_le_mul_left _ hg
  have hv' : V ≤ physically k l a w d n := hv.trans (palette_mono le_rfl stock_full)
  have hb := layer_bill (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
    (bill:=due w (fun t => (l+1)*fees t) bdr) (m:=bdr w) hz
    (fun r _ => fleet_limit h₀ hc hf hm hV hr r)
  rw [layer_start hv'] at hb
  exact hp.not_ge (hb.trans (Nat.add_le_add hh (layer_stopC htop hp₀ hsl hv hs)))



end Aster71.Bevel
end
end

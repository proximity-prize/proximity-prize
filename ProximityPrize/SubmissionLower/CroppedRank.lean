import ProximityPrize.SubmissionLower.Arc022
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


def tag (i : Coord) := if i = 3 then 1 else 0

theorem tag_eq (x : Shape) : Finsupp.weight tag x = x 3 := by
  rw [Finsupp.weight_eq_sum]
  simp [smul_eq_mul,tag]

theorem caps : F ∈ box k a w l ↔ F ∈ box k a w w ∧ WeightCap tag l F := by
  constructor
  · intro hF
    constructor
    · refine mem_box.mpr fun x hx => ?_
      obtain ⟨hd,hw,_⟩ := entry.mp (mem_box.mp hF x hx)
      exact entry.mpr ⟨hd,hw,by rw [ord_eq] at hw;omega⟩
    · intro x hx
      rw [tag_eq]
      exact (entry.mp (mem_box.mp hF x hx)).2.2
  · rintro ⟨hf,hg⟩
    refine mem_box.mpr fun x hx => ?_
    obtain ⟨hd,hw,_⟩ := entry.mp (mem_box.mp hf x hx)
    exact entry.mpr ⟨hd,hw,by rw [← tag_eq];exact hg x hx⟩

theorem stable_cap {g : Form k →ₐ[Polynomial k] Form k}
    (hg : Contact.Stable g) (hF : F ∈ box k a w l) : g F ∈ box k a w l := by
  rw [caps] at hF ⊢
  refine ⟨hg.in_box hF.1,hF.2.substitute g.toRingHom (fun c => ?_) (fun i => ?_)⟩
  · exact (show g (cc c) = cc c from algHom_C ..).symm ▸ WeightCap.const c
  · intro x hx
    obtain ⟨hd,hw,_⟩ := entry.mp (mem_box.mp (hg i) x hx)
    rw [tag_eq]
    rw [ord_eq] at hw
    rw [deg_eq] at hd
    by_cases hi : i = 3
    · rw [tag, if_pos hi]; omega
    have hi' : i.val ≤ 2 := (by decide : ∀ j : Fin 4, j ≠ 3 → j.val ≤ 2) i hi
    rw [tag, if_neg hi]
    omega

theorem product (hF : F ∈ box k a w l) (hG : G ∈ box k b u z) :
    F*G ∈ box k (a+b) (w+u) (l+z) := by
  rw [caps] at hF hG ⊢
  exact ⟨mul_box hF.1 hG.1,hF.2.mul hG.2⟩

theorem series_cap {g : Shape → ℕ} (hf : F ∈ seriesSpace k (Contact.entries a w l) g) :
    F ∈ box k a w l :=
  mem_box.mpr fun x hx => (series_mem.mp hf x hx).1

theorem relax {g : Shape → ℕ} (hf : F ∈ seriesSpace k (Contact.entries a w l) g) :
    F ∈ seriesSpace k (Contact.entries a w w) g :=
  series_mem.mpr fun x hx => ⟨mem_box.mp (caps.mp (series_cap hf)).1 _ hx,(series_mem.mp hf _ hx).2⟩

theorem normal_cap (α β : k) (s₀ : Scales k) (hF : F ∈ box k a w l) :
    normalized α β s₀ F ∈ box k a w l :=
  stable_cap (g:=dilation α 0) (dilation_stable α 0)
    (stable_cap (g:=recover β s₀.A s₀.B) (recover_stable β s₀.A s₀.B) hF)

end Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

abbrev PairedC (k : Type) [Field k] (a w z m : ℕ) :=
  seriesSpace k (Contact.entries a w z) ord × seriesSpace k (Contact.entries a w z) (rest m)

def registerC (α β : k) (s₀ : Scales k) (a w z m : ℕ) :
    PairedC k a w z m →ₗ[k] Form k where
  toFun v := v.1.val+normalized α β s₀ v.2.val
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,add_add_add_comm]
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,inner_smul,
      map_mul,algHom_C,algebraMap_eq,RingHom.id_apply,mul_add]

theorem register_applyC (α β : k) (s₀ : Scales k) (v : PairedC k a w z m) :
    registerC α β s₀ a w z m v = v.1.val+normalized α β s₀ v.2.val := rfl

theorem paired_dimC (k : Type) [Field k] (z : ℕ) (hm : a+2*w ≤ m) :
    finrank k (PairedC k a w z m) = columns a w z 1 m := by
  letI : Module.Free k (seriesSpace k (Contact.entries a w z) ord) := Module.Free.of_divisionRing k (seriesSpace k (Contact.entries a w z) ord)
  letI : Module.Free k (seriesSpace k (Contact.entries a w z) (rest m)) := Module.Free.of_divisionRing k (seriesSpace k (Contact.entries a w z) (rest m))
  unfold PairedC
  rw [Module.finrank_prod,series_dim,series_dim,←sum_add_distrib,columns]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hd,hi,_⟩ := entry.mp hx
  rw [rest,one_mul]
  omega

theorem high_lowerC [CharP k 2130706433] (α β : k) (z : ℕ) (hm : a+2*w ≤ m) :
    columns a w z 1 m ≤ finrank k (rangeAt α β a w z m) := by
  obtain ⟨s₀⟩ := scales_exist k
  let f := (channel α β m).comp (registerC α β s₀ a w z m)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v h
    have h₁ : registerC α β s₀ a w z m v ∈ LinearMap.ker (channel α β m) :=
      LinearMap.mem_ker.mpr h
    obtain ⟨he,hg⟩ := pair_unique s₀ hm (relax v.1.property) (relax v.2.property) (channel_ker.mp h₁)
    exact Prod.ext (Subtype.ext he) (Subtype.ext hg)
  have hs : LinearMap.range f ≤ rangeAt α β a w z m := by
    rintro _ ⟨v,rfl⟩
    exact ⟨registerC α β s₀ a w z m v,Submodule.add_mem _ (series_cap v.1.property)
      (normal_cap _ _ _ (series_cap v.2.property)),rfl⟩
  have h := Submodule.finrank_mono hs
  rw [LinearMap.finrank_range_of_inj hf,paired_dimC k z hm] at h
  exact h

end Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def BalancedC (a w z n : ℕ) :=
  a+2*w ≤ n ∧ cost a w z n ≤ columns a w z 1 n

def columnListC (α : k) (a w z m : ℕ) (j : ↥(shifted a w z m)) :=
  col α m j.val.1 j.val.2

theorem loss_incC (hm : m ≤ n) (w z : ℕ) (x : Shape) : loss w z m x ≤ loss w z n x :=
  Nat.sub_le_sub_right hm _

variable [CharP k 2130706433]

theorem BalancedC.full (h : BalancedC a w z n) (α β : k) :
    rangeAt α β a w z n = Contact.selected α a w z n :=
  Submodule.eq_of_le_of_finrank_le (Contact.upper ..)
    ((Contact.selected_bound ..).trans (h.2.trans (high_lowerC α β z h.1)))

theorem BalancedC.free (h : BalancedC a w z n) (α : k) :
    LinearIndependent k (columnListC α a w z n) := by
  apply linearIndependent_iff_card_le_finrank_span.mpr
  change Fintype.card ↥(shifted a w z n) ≤ finrank k (Contact.selected α a w z n)
  rw [Fintype.card_coe,card_shifted,←h.full α α]
  exact h.2.trans (high_lowerC α α z h.1)

theorem BalancedC.smaller (h : BalancedC a w z n) (hm : m ≤ n) (α β : k) :
    rangeAt α β a w z m = Contact.selected α a w z m := by
  apply le_antisymm (Contact.upper ..)
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨hx,hi⟩ := mem_sigma.mp j.property
  have hc := col_mem hx ((mem_range.mp hi).trans_le (loss_incC hm _ _ _)) α
  rw [←h.full α β] at hc
  obtain ⟨F,hF,he⟩ := hc
  exact ⟨F,hF,project_smaller hm he⟩

def liftColumnC (a w z : ℕ) (hm : m ≤ n) (j : ↥(shifted a w z m)) :
    ↥(shifted a w z n) :=
  ⟨⟨j.val.1,n-m+j.val.2⟩,by
    obtain ⟨hx,hi⟩ := mem_sigma.mp j.property
    refine mem_sigma.mpr ⟨hx,mem_range.mpr ?_⟩
    have hh := mem_range.mp hi
    change n-m+j.val.2 < loss w z n j.val.1
    unfold loss Tickets.fee at hh ⊢
    omega⟩

theorem column_injC (a w z : ℕ) (hm : m ≤ n) :
    Function.Injective (liftColumnC a w z hm) := by
  rintro ⟨⟨x,i⟩,hi⟩ ⟨⟨y,j⟩,hj⟩ he
  have hx : x=y := congrArg (fun j => j.val.1) he
  have hy : n-m+i=n-m+j := congrArg (fun j => j.val.2) he
  subst y
  obtain rfl := Nat.add_left_cancel hy
  rfl

theorem carry_eqC (α : k) (hm : m ≤ n) (j : ↥(shifted a w z m)) :
    columnListC α a w z n (liftColumnC a w z hm j) =
      project α n (lineX α^(n-m)*colForm α j.val.1 j.val.2) := by
  rw [←colForm_add]
  rfl

theorem lift_relationC (hm : m ≤ n) (c : ↥(shifted a w z m) → k)
    (hc : ∑ j, c j • columnListC α a w z m j = 0) :
    ∑ j, c j • columnListC α a w z n (liftColumnC a w z hm j) = 0 := by
  let u (j : ↥(shifted a w z m)) := colForm α j.val.1 j.val.2
  have h₀ := (project_rows α m c u).mp hc
  simp_rw [carry_eqC]
  apply (project_rows α n c (fun j => lineX α^(n-m)*u j)).mpr
  simp_rw [←mul_smul_comm,←mul_sum]
  have hh := mul_dvd_mul (dvd_rfl (a:=lineX α^(n-m))) h₀
  rw [←pow_add,Nat.sub_add_cancel hm] at hh
  exact hh

theorem BalancedC.independent (h : BalancedC a w z n) (hm : m ≤ n) (α : k) :
    LinearIndependent k (columnListC α a w z m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  exact Fintype.linearIndependent_iff.mp
    ((h.free α).comp _ (column_injC a w z hm)) c (lift_relationC hm c hc)

theorem BalancedC.rank (h : BalancedC a w z n) (hm : m ≤ n) (α β : k) :
    finrank k (rangeAt α β a w z m) = cost a w z m := by
  rw [h.smaller hm]
  have he := finrank_span_eq_card (h.independent hm α)
  rw [Fintype.card_coe,card_shifted] at he
  exact he

end Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def shadowC (H : Form k) (α β : k) (a w z m : ℕ) : Submodule k (Image α m) :=
  (box k a w z).map ((channel α β m).comp (LinearMap.mulLeft k H))

def modTestC (H : Form k) (α β : k) (a w z m : ℕ) :=
  (shadowC H α β a w z m).mkQ.comp (channel α β m)

theorem shadow_leC (hb : H ∈ box k b u 2) (ha : b ≤ a) (hw : u ≤ w) (hz : 2 ≤ z) :
    shadowC H α β (a-b) (w-u) (z-2) m ≤ rangeAt α β a w z m := by
  rintro _ ⟨F,hF,rfl⟩
  refine ⟨H*F,?_,rfl⟩
  have hg := product hb hF
  rwa [Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,Nat.add_sub_of_le hz] at hg

theorem modTest_zeroC : modTestC H α β a w z m F = 0 ↔
    ∃ G ∈ box k a w z,lineX α^m ∣ tube α β (F-H*G) := by
  rw [modTestC,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨G,hG,he⟩
    refine ⟨G,hG,?_⟩
    rw [←channel_zero,map_sub,sub_eq_zero]
    exact he.symm
  rintro ⟨G,hG,he⟩
  rw [←channel_zero,map_sub,sub_eq_zero] at he
  exact ⟨G,hG,he.symm⟩

theorem shadow_dimC (hp : Precision α β H j) (a w z m : ℕ) :
    finrank k (shadowC H α β a w z m) = finrank k (rangeAt α β a w z (m-j)) := by
  apply same_rank
  intro F
  change channel α β m (H*F) = 0 ↔ channel α β (m-j) F = 0
  rw [channel_zero,channel_zero,hp.cancel]

theorem modTest_boundC [CharP k 2130706433] (hb : H ∈ box k b u 2) (ha : b ≤ a)
    (hw : u ≤ w) (hz : 2 ≤ z) (hp : Precision α β H j) (hB : BalancedC (a-b) (w-u) (z-2) n) (hm : m-j ≤ n)
    (P : Submodule k (Form k)) (hP : P ≤ box k a w z) :
    finrank k (P.map (modTestC H α β (a-b) (w-u) (z-2) m)) + cost (a-b) (w-u) (z-2) (m-j)
      ≤ cost a w z m := by
  let f := channel α β m
  let V := shadowC H α β (a-b) (w-u) (z-2) m
  have hl : V ≤ (box k a w z).map f := shadow_leC hb ha hw hz
  have h₁ : Module.Finite k ((box k a w z).map f) := finite_rangeAt
  have hg := cut_domain _ f _ hl
  rw [show finrank k V = cost (a-b) (w-u) (z-2) (m-j) from
    (shadow_dimC hp _ _ _ m).trans (hB.rank hm α β)] at hg
  have h₂ : Module.Finite k ((box k a w z).map (V.mkQ.comp f)) := by
    rw [Submodule.map_comp]
    infer_instance
  change finrank k (P.map (V.mkQ.comp f)) + _ ≤ _
  refine (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
  exact hg.le.trans (upper_dim ..)

end Aster71.Clipped
end
end

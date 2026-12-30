import ProximityPrize.SubmissionLower.CroppedDifference
import ProximityPrize.SubmissionLower.CroppedRank
set_option Elab.async false
set_option linter.all false

section
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)
def tag (i : Coord) : ℕ := if i=2 ∨ i=3 then 1 else 0

theorem tag_eq (x : Shape) : Finsupp.weight tag x = x 2+x 3 := by
  rw [Finsupp.weight_eq_sum]
  simp [smul_eq_mul,tag,Fin.sum_univ_succ]

def cell (k : Type) [Field k] (a w z q₀ : ℕ) : Submodule k (Form k) :=
  (restrictSupport (Polynomial k) (↑(Hinge.pool a w z q₀) : Set Shape)).restrictScalars k

theorem member : F ∈ cell k a w z q₀ ↔ ∀ x ∈ F.support,x ∈ Hinge.pool a w z q₀ :=
  mem_restrictSupport_iff (Polynomial k)

theorem caps : F ∈ cell k a w z q₀ ↔ F ∈ box k a w z ∧ WeightCap tag q₀ F := by
  constructor
  · intro hf
    constructor
    · exact mem_box.mpr fun x hx => (Finset.mem_filter.mp (member.mp hf x hx)).1
    intro x hx
    rw [tag_eq]
    exact (Finset.mem_filter.mp (member.mp hf x hx)).2
  · rintro ⟨hf,hg⟩
    exact member.mpr fun x hx => Finset.mem_filter.mpr ⟨mem_box.mp hf x hx,
      by rw [←tag_eq];exact hg x hx⟩

theorem stable_cap {g : Form k →ₐ[Polynomial k] Form k}
    (hg : Contact.Stable g) (hF : F ∈ cell k a w z q₀) : g F ∈ cell k a w z q₀ := by
  rw [caps] at hF ⊢
  refine ⟨Clipped.stable_cap hg hF.1,hF.2.substitute g.toRingHom (fun c => ?_) (fun i => ?_)⟩
  · exact (show g (cc c) = cc c from algHom_C ..).symm ▸ WeightCap.const c
  · intro x hx
    obtain ⟨hd,hw,_⟩ := entry.mp (mem_box.mp (hg i) x hx)
    rw [tag_eq]
    rw [ord_eq] at hw
    rw [deg_eq] at hd
    by_cases hi : i=2 ∨ i=3
    · rw [tag, if_pos hi];omega
    have hi' : i.val ≤ 1 := (by decide : ∀ j : Fin 4, ¬(j=2 ∨ j=3) → j.val≤1) i hi
    rw [tag, if_neg hi];omega

theorem product (hF : F ∈ cell k a w z q₀) (hG : G ∈ cell k b u l r₀) :
    F*G ∈ cell k (a+b) (w+u) (z+l) (q₀+r₀) := by
  rw [caps] at hF hG ⊢
  exact ⟨Clipped.product hF.1 hG.1,hF.2.mul hG.2⟩

theorem series_cap {g : Shape → ℕ} (hf : F ∈ seriesSpace k (Hinge.pool a w z q₀) g) :
    F ∈ cell k a w z q₀ :=
  member.mpr fun x hx => (series_mem.mp hf x hx).1

theorem relax {g : Shape → ℕ} (hf : F ∈ seriesSpace k (Hinge.pool a w z q₀) g) :
    F ∈ seriesSpace k (Contact.entries a w w) g :=
  Clipped.relax (series_mem.mpr fun x hx =>
    ⟨mem_box.mp (caps.mp (series_cap hf)).1 _ hx,(series_mem.mp hf _ hx).2⟩)

theorem normal_cap (α β : k) (s₀ : Scales k) (hF : F ∈ cell k a w z q₀) :
    normalized α β s₀ F ∈ cell k a w z q₀ :=
  stable_cap (g:=dilation α 0) (dilation_stable α 0)
    (stable_cap (g:=recover β s₀.A s₀.B) (recover_stable β s₀.A s₀.B) hF)


end Aster71.DoubleCut
end
end
end

section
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



/-- The weight of X₀ is one. The other three coordinates each have weight two.
Within degree n the new inequality forces a common factor in the translated forms. -/
def slope (i : Coord) : ℕ := if i = 0 then 1 else 2

theorem slope_eq (x : Shape) : Finsupp.weight slope x = x.degree+(x 1+x 2+x 3) := by
  rw [Finsupp.weight_eq_sum,deg_eq]
  simp [smul_eq_mul,slope,Fin.sum_univ_succ]
  ring

def offset (L n : ℕ) := 2*n-L
def tiles (a w l q₀ L : ℕ) := (Hinge.pool a w l q₀).filter fun x => Finsupp.weight slope x ≤ L

theorem tile : x ∈ tiles n w l q₀ L ↔ x.degree ≤ n ∧ ord x ≤ w ∧ x 3 ≤ l ∧
    x 2+x 3 ≤ q₀ ∧ x.degree+(x 1+x 2+x 3) ≤ L := by
  rw [tiles,mem_filter,Hinge.inside,slope_eq]
  tauto

def charge (w l q₀ L m : ℕ) (x : Shape) :=
  let i := offset L x.degree
  Tickets.Joint.fee w l q₀ (m-i) (x 0-i) (x 1) (x 2) (x 3)

def bill (n w l q₀ L m : ℕ) := ∑ x ∈ tiles n w l q₀ L,charge w l q₀ L m x
def keys (n w l q₀ L m : ℕ) := (tiles n w l q₀ L).sigma (fun x => range (charge w l q₀ L m x))
theorem keys_card (m : ℕ) : (keys n w l q₀ L m).card = bill n w l q₀ L m := by
  simp [keys,card_sigma,bill]

def targets (α : k) (n w l q₀ L m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(keys n w l q₀ L m) => col α m j.val.1 j.val.2)

instance finite_targets : Module.Finite k (targets α n w l q₀ L m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem targets_bound (α : k) (m : ℕ) :
    finrank k (targets α n w l q₀ L m) ≤ bill n w l q₀ L m := by
  rw [targets,←keys_card,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem key_mem (hx : x ∈ tiles n w l q₀ L) (hi : i < charge w l q₀ L m x) (α : k) :
    col α m x i ∈ targets α n w l q₀ L m :=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) (hc : c+d ≤ q₀) (htop : a+b+c+d+(b+c+d) ≤ L) : project α m ((unitJet α).raw h a b c d) ∈ targets α n w l q₀ L m := by

  let q := a+b+c+d
  let i := offset L q
  have hi : i ≤ a := by
    unfold i offset q
    omega
  let J := unitJet α
  let U := (targets α n w l q₀ L m).comap (project α m)
  let V := U.comap ((homogeneousComponent q).restrictScalars k)
  let coveredSubspace := V.comap (LinearMap.mulLeft k (J.u^i))
  have raw (h a b c d : ℕ) : J.u^i * J.raw h a b c d = J.raw h (i+a) b c d := by
    simp only [Jet.raw,pow_add]
    ring
  have hz : ∀ v, J.t^(m-i) ∣ v → v ∈ coveredSubspace := by
    intro v hv
    change project α m (homogeneousComponent q (J.u^i * v)) ∈ targets α n w l q₀ L m
    have hh : project α m (homogeneousComponent q (J.u^i * v)) = 0 := by
      rw [project_zero]
      have hh : J.t^m ∣ J.u^i * v := by
        refine (pow_dvd_pow _ (show m ≤ i+(m-i) by omega)).trans ?_
        rw [pow_add]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd (contact α).first _) hv
      change lineX α^m ∣ _ at hh
      rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
      intro x
      rw [coeff_homogeneousComponent]
      split
      · exact hh x
      exact dvd_zero _
    rw [hh]
    exact Submodule.zero_mem _
  have hs : ∀ h a b c d,b+2*c+3*d ≤ w → d ≤ l → c+d ≤ q₀ →
      h < Tickets.Joint.fee w l q₀ (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hc hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α n w l q₀ L m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : i+a+b+c+d+(b+c+d) ≤ L := by
          have hi' : i = 2*q-L := rfl
          omega
        have hq : q ≤ n := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ n by omega,hw,hd,hc,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.Joint.fee w l q₀ (m-offset L (i+a+b+c+d)) (i+a-offset L (i+a+b+c+d)) b c d
      rw [heq,show offset L q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.Joint.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α n w l q₀ L m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) (hc : c+d ≤ q₀) (htop : a+b+c+d+(b+c+d) ≤ L) (P : Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d) ∈ targets α n w l q₀ L m := by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←inner_smul,map_smul]
    exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hd hc htop)
  | add P Q ih ih' =>
    rw [map_add,add_mul,map_add]
    exact Submodule.add_mem _ (ih h) (ih' h)
  | monomial i x ih =>
    rw [pow_succ,←mul_assoc,map_mul cc]
    have he (Q : Form k) : Q*cc Polynomial.X*(unitJet α).raw h a b c d =
        Q*(unitJet α).raw (h+1) a b c d + α • (Q*(unitJet α).raw h a b c d) := by
      rw [raw_succ,inner_smul,lineX,localX,map_sub]
      ring
    rw [he,map_add,map_smul]
    exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) (hc : c+d ≤ q₀) (htop : a+b+c+d+(b+c+d) ≤ L) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α n w l q₀ L m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times (L:=L) α 0 m (a:=i) (by omega : i+b+c+d ≤ n) hw hd hc
    (by omega)
    (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at ht
  convert ht using 2
  ring

theorem mono_tile (α β : k) (m : ℕ) (hx : x ∈ tiles n w l q₀ L) (P : Polynomial k) :
    channel α β m (monomial x P) ∈ targets α n w l q₀ L m := by
  obtain ⟨ha,hw,hl,hc,htop⟩ := tile.mp hx
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  rw [deg_eq] at htop
  change project α m (tube α β (monomial x P)) ∈ _
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
  have ht := shifted_times α β m ha hw hl hc htop (P*2^(x 2)*6^(x 3))
  rw [map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
  change project α m (cc P * (cc (Polynomial.C β)+lead α)^(x 0) * xx 0^(x 1) *
    (-2*xx 1)^(x 2)*(6*xx 2)^(x 3)) ∈ _
  rw [show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
  convert ht using 2
  ring


def frame (k : Type) [Field k] (a w z q₀ L : ℕ) : Submodule k (Form k) :=
  (restrictSupport (Polynomial k) (↑(tiles a w z q₀ L) : Set Shape)).restrictScalars k

theorem member : F ∈ frame k a w z q₀ L ↔ ∀ x ∈ F.support,x ∈ tiles a w z q₀ L :=
  mem_restrictSupport_iff (Polynomial k)

theorem caps : F ∈ frame k a w z q₀ L ↔ F ∈ DoubleCut.cell k a w z q₀ ∧ WeightCap slope L F := by
  constructor
  · intro hf
    exact ⟨DoubleCut.member.mpr fun x hx => (mem_filter.mp (member.mp hf x hx)).1,
      fun x hx => (mem_filter.mp (member.mp hf x hx)).2⟩
  · rintro ⟨hf,hg⟩
    exact member.mpr fun x hx => mem_filter.mpr ⟨DoubleCut.member.mp hf x hx,hg x hx⟩

theorem stable_cap {g : Form k →ₐ[Polynomial k] Form k}
    (hg : Contact.Stable g) (hF : F ∈ frame k a w z q₀ L) : g F ∈ frame k a w z q₀ L := by
  rw [caps] at hF ⊢
  refine ⟨DoubleCut.stable_cap hg hF.1,hF.2.substitute g.toRingHom (fun c => ?_) (fun i => ?_)⟩
  · exact (show g (cc c) = cc c from algHom_C ..).symm ▸ WeightCap.const c
  · intro x hx
    obtain ⟨hd,hw,_⟩ := entry.mp (mem_box.mp (hg i) x hx)
    rw [slope_eq,deg_eq,slope]
    rw [ord_eq] at hw
    rw [deg_eq] at hd
    split
    · subst i
      change _ ≤ 0 at hw
      omega
    omega

theorem product (hF : F ∈ frame k a w z q₀ L) (hG : G ∈ frame k b u l r₀ s) :
    F*G ∈ frame k (a+b) (w+u) (z+l) (q₀+r₀) (L+s) := by
  rw [caps] at hF hG ⊢
  exact ⟨DoubleCut.product hF.1 hG.1,hF.2.mul hG.2⟩

def area (α β : k) (a w l q₀ L m : ℕ) : Submodule k (Image α m) :=
  (frame k a w l q₀ L).map (channel α β m)

theorem area_le (α β : k) (a w l q₀ L m : ℕ) :
    area α β a w l q₀ L m ≤ targets α a w l q₀ L m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => mono_tile α β m (member.mp hF x hx) _

instance area_finite : Module.Finite k (area α β a w l q₀ L m) :=
  Module.Finite.of_injective (Submodule.inclusion (area_le ..))
    (Submodule.inclusion_injective _)

theorem area_bound (α β : k) (a w l q₀ L m : ℕ) :
    finrank k (area α β a w l q₀ L m) ≤ bill a w l q₀ L m :=
  (Submodule.finrank_mono (area_le ..)).trans (targets_bound ..)


end Aster71.Bevel
end
end
end

section
set_option autoImplicit false

section DoubleUpper
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)
def marks (a w l q₀ m : ℕ) :=
  (Hinge.pool a w l q₀).sigma (fun x => range (Hinge.charge w l q₀ m x))

def amount (a w l q₀ m : ℕ) :=
  ∑ x ∈ Hinge.pool a w l q₀,Hinge.charge w l q₀ m x

theorem mark_count (a w l q₀ m : ℕ) : (marks a w l q₀ m).card = amount a w l q₀ m := by
  simp [marks,card_sigma,amount]

def targets (α : k) (a w l q₀ m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(marks a w l q₀ m) => col α m j.val.1 j.val.2)

instance target_finite : Module.Finite k (targets α a w l q₀ m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem target_bound (α : k) (a w l q₀ m : ℕ) :
    finrank k (targets α a w l q₀ m) ≤ amount a w l q₀ m := by
  rw [targets,←mark_count,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem mark_mem (hx : x ∈ Hinge.pool a w l q₀) (hi : i < Hinge.charge w l q₀ m x) (α : k) :
    col α m x i ∈ targets α a w l q₀ m :=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)

theorem raw_in (α : k) (h m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) (hc : c+d≤q₀) : project α m ((unitJet α).raw h a b c d) ∈ targets α n w l q₀ m := by
  let q := a+b+c+d
  let U := (targets α n w l q₀ m).comap (project α m)
  let V := U.comap ((homogeneousComponent q).restrictScalars k)
  have hz : ∀ v, (unitJet α).t^m ∣ v → v ∈ V := by
    intro v hv
    change project α m (homogeneousComponent q v) ∈ targets α n w l q₀ m
    have hh : project α m (homogeneousComponent q v) = 0 := by
      rw [project_zero]
      change lineX α^m ∣ v at hv
      rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hv ⊢
      intro i
      rw [coeff_homogeneousComponent]
      split
      · exact hv i
      exact dvd_zero _
    rw [hh]
    exact Submodule.zero_mem _
  have hs : ∀ h a b c d,b+2*c+3*d ≤ w → d ≤ l → c+d≤q₀ → h < Tickets.Joint.fee w l q₀ m a b c d →
      (unitJet α).raw h a b c d ∈ V := by
    intro h a b c d hw hd hc hh
    change project α m (homogeneousComponent q ((unitJet α).raw h a b c d)) ∈ targets α n w l q₀ m
    rw [homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      exact mark_mem (x:=vec a b c d) (Hinge.inside.mpr
        ⟨by rw [deg_eq];exact he ▸ ha,by rw [ord_eq];exact hw,hd,hc⟩) hh α
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.Joint.reduce (h:=h) (a:=a) (contact α) hz hs hw hd hc
  change project α m (homogeneousComponent q ((unitJet α).raw h a b c d)) ∈ targets α n w l q₀ m at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) (hc : c+d≤q₀) (P : Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d) ∈ targets α n w l q₀ m := by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←inner_smul,map_smul]
    exact Submodule.smul_mem _ _ (raw_in α h m ha hw hd hc)
  | add P Q ih ih' =>
    rw [map_add,add_mul,map_add]
    exact Submodule.add_mem _ (ih h) (ih' h)
  | monomial i x ih =>
    rw [pow_succ,←mul_assoc,map_mul cc]
    have he (Q : Form k) : Q*cc Polynomial.X*(unitJet α).raw h a b c d =
        Q*(unitJet α).raw (h+1) a b c d + α • (Q*(unitJet α).raw h a b c d) := by
      rw [raw_succ,inner_smul,lineX,localX,map_sub]
      ring
    rw [he,map_add,map_smul]
    exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))

theorem times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) (hc : c+d≤q₀) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α n w l q₀ m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ n) hw hd hc
    (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at ht
  convert ht using 2
  ring

theorem term_in (α β : k) (m : ℕ) (hx : x ∈ Hinge.pool a w l q₀) (P : Polynomial k) :
    channel α β m (monomial x P) ∈ targets α a w l q₀ m := by
  obtain ⟨ha,hw,hl,hc⟩ := Hinge.inside.mp hx
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  change project α m (tube α β (monomial x P)) ∈ _
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val,
    Matrix.head_cons,Matrix.tail_cons]
  have ht := times α β m ha hw hl hc (P*2^(x 2)*6^(x 3))
  rw [map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
  change project α m (cc P * (cc (Polynomial.C β)+lead α)^(x 0) * xx 0^(x 1) *
    (-2*xx 1)^(x 2)*(6*xx 2)^(x 3)) ∈ _
  rw [show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
  convert ht using 2
  ring

def area (α β : k) (a w l q₀ m : ℕ) : Submodule k (Image α m) :=
  (cell k a w l q₀).map (channel α β m)

theorem area_le (α β : k) (a w l q₀ m : ℕ) :
    area α β a w l q₀ m ≤ targets α a w l q₀ m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => term_in α β m (member.mp hF x hx) _

instance area_finite : Module.Finite k (area α β a w l q₀ m) :=
  Module.Finite.of_injective (Submodule.inclusion (area_le ..))
    (Submodule.inclusion_injective _)

theorem area_bound (α β : k) (a w l q₀ m : ℕ) :
    finrank k (area α β a w l q₀ m) ≤ amount a w l q₀ m :=
  (Submodule.finrank_mono (area_le ..)).trans (target_bound ..)


end Aster71.DoubleCut
end
end
end DoubleUpper

section DoubleRank
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)
abbrev PairedC (k : Type) [Field k] (a w z q₀ m : ℕ) :=
  seriesSpace k (Hinge.pool a w z q₀) ord × seriesSpace k (Hinge.pool a w z q₀) (rest m)

def registerC (α β : k) (s₀ : Scales k) (a w z q₀ m : ℕ) :
    PairedC k a w z q₀ m →ₗ[k] Form k where
  toFun v := v.1.val+normalized α β s₀ v.2.val
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,add_add_add_comm]
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,inner_smul,
      map_mul,algHom_C,algebraMap_eq,RingHom.id_apply,mul_add]

theorem register_applyC (α β : k) (s₀ : Scales k) (v : PairedC k a w z q₀ m) :
    registerC α β s₀ a w z q₀ m v = v.1.val+normalized α β s₀ v.2.val := rfl

theorem paired_dimC (k : Type) [Field k] (z q₀ : ℕ) (hm : a+2*w ≤ m) :
    finrank k (PairedC k a w z q₀ m) = Hinge.space a w z q₀ 1 m := by
  letI : Module.Free k (seriesSpace k (Hinge.pool a w z q₀) ord) := Module.Free.of_divisionRing k (seriesSpace k (Hinge.pool a w z q₀) ord)
  letI : Module.Free k (seriesSpace k (Hinge.pool a w z q₀) (rest m)) := Module.Free.of_divisionRing k (seriesSpace k (Hinge.pool a w z q₀) (rest m))
  unfold PairedC
  rw [Module.finrank_prod,series_dim,series_dim,←sum_add_distrib,Hinge.space]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hd,hi,_⟩ := Hinge.inside.mp hx
  rw [rest,one_mul]
  omega

theorem high_lowerC [CharP k 2130706433] (α β : k) (z q₀ : ℕ) (hm : a+2*w ≤ m) :
    Hinge.space a w z q₀ 1 m ≤ finrank k (area α β a w z q₀ m) := by
  obtain ⟨s₀⟩ := scales_exist k
  let f := (channel α β m).comp (registerC α β s₀ a w z q₀ m)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v h
    have h₁ : registerC α β s₀ a w z q₀ m v ∈ LinearMap.ker (channel α β m) :=
      LinearMap.mem_ker.mpr h
    obtain ⟨he,hg⟩ := pair_unique s₀ hm (relax v.1.property) (relax v.2.property) (channel_ker.mp h₁)
    exact Prod.ext (Subtype.ext he) (Subtype.ext hg)
  have hs : LinearMap.range f ≤ area α β a w z q₀ m := by
    rintro _ ⟨v,rfl⟩
    exact ⟨registerC α β s₀ a w z q₀ m v,Submodule.add_mem _ (series_cap v.1.property)
      (normal_cap _ _ _ (series_cap v.2.property)),rfl⟩
  have h := Submodule.finrank_mono hs
  rw [LinearMap.finrank_range_of_inj hf,paired_dimC k z q₀ hm] at h
  exact h

def BalancedC (a w z q₀ n : ℕ) :=
  a+2*w ≤ n ∧ amount a w z q₀ n ≤ Hinge.space a w z q₀ 1 n

def columnListC (α : k) (a w z q₀ m : ℕ) (j : ↥(marks a w z q₀ m)) :=
  col α m j.val.1 j.val.2

theorem loss_incC (hm : m ≤ n) (w z q₀ : ℕ) (x : Shape) : Hinge.charge w z q₀ m x ≤ Hinge.charge w z q₀ n x :=
  Nat.sub_le_sub_right hm _

variable [CharP k 2130706433]

theorem BalancedC.full (h : BalancedC a w z q₀ n) (α β : k) :
    area α β a w z q₀ n = targets α a w z q₀ n :=
  Submodule.eq_of_le_of_finrank_le (area_le ..)
    ((target_bound ..).trans (h.2.trans (high_lowerC α β z q₀ h.1)))

theorem BalancedC.free (h : BalancedC a w z q₀ n) (α : k) :
    LinearIndependent k (columnListC α a w z q₀ n) := by
  apply linearIndependent_iff_card_le_finrank_span.mpr
  change Fintype.card ↥(marks a w z q₀ n) ≤ finrank k (targets α a w z q₀ n)
  rw [Fintype.card_coe,mark_count,←h.full α α]
  exact h.2.trans (high_lowerC α α z q₀ h.1)

theorem BalancedC.smaller (h : BalancedC a w z q₀ n) (hm : m ≤ n) (α β : k) :
    area α β a w z q₀ m = targets α a w z q₀ m := by
  apply le_antisymm (area_le ..)
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨hx,hi⟩ := mem_sigma.mp j.property
  have hc := mark_mem hx ((mem_range.mp hi).trans_le (loss_incC hm _ _ _ _)) α
  rw [←h.full α β] at hc
  obtain ⟨F,hF,he⟩ := hc
  exact ⟨F,hF,project_smaller hm he⟩

def liftColumnC (a w z q₀ : ℕ) (hm : m ≤ n) (j : ↥(marks a w z q₀ m)) :
    ↥(marks a w z q₀ n) :=
  ⟨⟨j.val.1,n-m+j.val.2⟩,by
    obtain ⟨hx,hi⟩ := mem_sigma.mp j.property
    refine mem_sigma.mpr ⟨hx,mem_range.mpr ?_⟩
    have hh := mem_range.mp hi
    change n-m+j.val.2 < Hinge.charge w z q₀ n j.val.1
    unfold Hinge.charge Tickets.Joint.fee at hh ⊢
    omega⟩

theorem column_injC (a w z q₀ : ℕ) (hm : m ≤ n) :
    Function.Injective (liftColumnC a w z q₀ hm) := by
  rintro ⟨⟨x,i⟩,hi⟩ ⟨⟨y,j⟩,hj⟩ he
  have hx : x=y := congrArg (fun j => j.val.1) he
  have hy : n-m+i=n-m+j := congrArg (fun j => j.val.2) he
  subst y
  obtain rfl := Nat.add_left_cancel hy
  rfl

theorem carry_eqC (α : k) (hm : m ≤ n) (j : ↥(marks a w z q₀ m)) :
    columnListC α a w z q₀ n (liftColumnC a w z q₀ hm j) =
      project α n (lineX α^(n-m)*colForm α j.val.1 j.val.2) := by
  rw [←colForm_add]
  rfl

theorem lift_relationC (hm : m ≤ n) (c : ↥(marks a w z q₀ m) → k)
    (hc : ∑ j, c j • columnListC α a w z q₀ m j = 0) :
    ∑ j, c j • columnListC α a w z q₀ n (liftColumnC a w z q₀ hm j) = 0 := by
  let u (j : ↥(marks a w z q₀ m)) := colForm α j.val.1 j.val.2
  have h₀ := (project_rows α m c u).mp hc
  simp_rw [carry_eqC]
  apply (project_rows α n c (fun j => lineX α^(n-m)*u j)).mpr
  simp_rw [←mul_smul_comm,←mul_sum]
  have hh := mul_dvd_mul (dvd_rfl (a:=lineX α^(n-m))) h₀
  rw [←pow_add,Nat.sub_add_cancel hm] at hh
  exact hh

theorem BalancedC.independent (h : BalancedC a w z q₀ n) (hm : m ≤ n) (α : k) :
    LinearIndependent k (columnListC α a w z q₀ m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  exact Fintype.linearIndependent_iff.mp
    ((h.free α).comp _ (column_injC a w z q₀ hm)) c (lift_relationC hm c hc)

theorem BalancedC.rank (h : BalancedC a w z q₀ n) (hm : m ≤ n) (α β : k) :
    finrank k (area α β a w z q₀ m) = amount a w z q₀ m := by
  rw [h.smaller hm]
  have he := finrank_span_eq_card (h.independent hm α)
  rw [Fintype.card_coe,mark_count] at he
  exact he


end Aster71.DoubleCut
end
end
end DoubleRank
end

section
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)
def shadowC (H : Form k) (α β : k) (a w z q₀ m : ℕ) : Submodule k (Image α m) :=
  (cell k a w z q₀).map ((channel α β m).comp (LinearMap.mulLeft k H))

def modTestC (H : Form k) (α β : k) (a w z q₀ m : ℕ) :=
  (shadowC H α β a w z q₀ m).mkQ.comp (channel α β m)

theorem shadow_leC (hb : H ∈ cell k b u 2 r₀) (ha : b ≤ a) (hw : u ≤ w) (hz : 2 ≤ z) (hr : r₀≤q₀) :
    shadowC H α β (a-b) (w-u) (z-2) (q₀-r₀) m ≤ area α β a w z q₀ m := by
  rintro _ ⟨F,hF,rfl⟩
  refine ⟨H*F,?_,rfl⟩
  have hg := product hb hF
  rwa [Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr] at hg

theorem modTest_zeroC : modTestC H α β a w z q₀ m F = 0 ↔
    ∃ G ∈ cell k a w z q₀,lineX α^m ∣ tube α β (F-H*G) := by
  rw [modTestC,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨G,hG,he⟩
    refine ⟨G,hG,?_⟩
    rw [←channel_zero,map_sub,sub_eq_zero]
    exact he.symm
  rintro ⟨G,hG,he⟩
  rw [←channel_zero,map_sub,sub_eq_zero] at he
  exact ⟨G,hG,he.symm⟩

theorem shadow_dimC (hp : Precision α β H j) (a w z q₀ m : ℕ) :
    finrank k (shadowC H α β a w z q₀ m) = finrank k (area α β a w z q₀ (m-j)) := by
  apply same_rank
  intro F
  change channel α β m (H*F) = 0 ↔ channel α β (m-j) F = 0
  rw [channel_zero,channel_zero,hp.cancel]

theorem modTest_boundC [CharP k 2130706433] (hb : H ∈ cell k b u 2 r₀) (ha : b ≤ a)
    (hw : u ≤ w) (hz : 2 ≤ z) (hr : r₀≤q₀) (hp : Precision α β H j) (hB : BalancedC (a-b) (w-u) (z-2) (q₀-r₀) n) (hm : m-j ≤ n)
    (P : Submodule k (Form k)) (hP : P ≤ cell k a w z q₀) :
    finrank k (P.map (modTestC H α β (a-b) (w-u) (z-2) (q₀-r₀) m)) + amount (a-b) (w-u) (z-2) (q₀-r₀) (m-j)
      ≤ amount a w z q₀ m := by
  let f := channel α β m
  let V := shadowC H α β (a-b) (w-u) (z-2) (q₀-r₀) m
  have hl : V ≤ (cell k a w z q₀).map f := shadow_leC hb ha hw hz hr
  have h₁ : Module.Finite k ((cell k a w z q₀).map f) := area_finite
  have hg := cut_domain _ f _ hl
  rw [show finrank k V = amount (a-b) (w-u) (z-2) (q₀-r₀) (m-j) from
    (shadow_dimC hp _ _ _ _ m).trans (hB.rank hm α β)] at hg
  have h₂ : Module.Finite k ((cell k a w z q₀).map (V.mkQ.comp f)) := by
    rw [Submodule.map_comp]
    infer_instance
  change finrank k (P.map (V.mkQ.comp f)) + _ ≤ _
  refine (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
  exact hg.le.trans (area_bound ..)


end Aster71.DoubleCut
end
end
end

section
section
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
end

section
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


def bulk (a w z p m : ℕ) := ∑ x ∈ Hinge.pool a w z p,Hinge.charge w z p m x

theorem wide_pool (hp : w≤2*p+1) (a z : ℕ) : Hinge.pool a w z p = Contact.entries a w z := by
  ext x
  rw [Hinge.inside,entry,ord_eq]
  omega

theorem wide_bulk (hp : w≤2*p+1) (a z m : ℕ) : bulk a w z p m = cost a w z m := by
  rw [bulk,wide_pool hp,cost]
  refine sum_congr rfl fun x hx => ?_
  have hw := (entry.mp hx).2.1
  rw [ord_eq] at hw
  unfold Hinge.charge Tickets.Joint.fee Tickets.Joint.saved Contact.loss Tickets.fee Tickets.saved
  rw [Hinge.saturation (by omega : w-(x 1+2*x 2+3*x 3)+x 1≤2*(p-(x 2+x 3))+1)]

theorem wide_entries (hz : w≤z) (a : ℕ) : Contact.entries a w z = Contact.entries a w w := by
  ext x
  rw [entry,entry,ord_eq]
  omega

theorem saved_wide (hz : w≤z) (hw : b+2*c+3*d≤w) (a : ℕ) :
    Tickets.saved w z a b c d = Tickets.saved w w a b c d := by
  apply le_antisymm
  · rw [Tickets.unbounded hw,Tickets.saved]
    apply Nat.add_le_add_left
    exact le_min (le_trans (min_le_left ..) (min_le_left ..))
      (le_min (le_trans (min_le_right ..) (le_trans (min_le_left ..) (le_trans (min_le_left ..) (min_le_left ..))))
        (le_min (le_trans (min_le_right ..) (le_trans (min_le_left ..)
          (le_trans (min_le_right ..) (min_le_left ..))))
          (le_trans (min_le_right ..) (le_trans (min_le_right ..) (min_le_left ..)))))
  · unfold Tickets.saved Tickets.gain Tickets.limit
    gcongr

theorem full_bulk (hp : w≤2*p+1) (hz : w≤z) (a m : ℕ) :
    bulk a w z p m = cost a w w m := by
  rw [wide_bulk hp,cost,wide_entries hz,cost]
  refine sum_congr rfl fun x hx => ?_
  have hw := (entry.mp hx).2.1
  rw [ord_eq] at hw
  unfold Contact.loss Tickets.fee
  rw [saved_wide hz hw]

theorem crop_balance (hp : w≤2*p+1) (h : Clipped.BalancedC a w z n) :
    DoubleCut.BalancedC a w z p n := by
  refine ⟨h.1,?_⟩
  change bulk a w z p n ≤ _
  rw [wide_bulk hp,Hinge.space,wide_pool hp]
  exact h.2

theorem full_balance (hp : w≤2*p+1) (hz : w≤z) (h : Balanced a w n) :
    DoubleCut.BalancedC a w z p n := by
  refine ⟨h.1,?_⟩
  change bulk a w z p n ≤ _
  rw [full_bulk hp hz,Hinge.space,wide_pool hp,wide_entries hz]
  exact h.2

end Aster71.Bevel
end
end
end
end

section
section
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




variable {Y₀ A : ℕ}

structure Fit (a w z p Y₀ : ℕ) : Prop where
  tall : 2*w ≤ a
  narrow : 2*Y₀ ≤ w
  third : Y₀ ≤ 2*z
  pair : Y₀ ≤ p

structure Fits (a w z p Y₀ m : ℕ) : Prop extends Fit a w z p Y₀ where
  first : m+Y₀ ≤ a
  second : m+w+3*Y₀ ≤ a+4*p
  last : m+w+Y₀ ≤ a+2*(z+p)

abbrev Quad := Σ _i : ℕ, Σ _j : ℕ, Σ _d : ℕ, ℕ

/-- Consecutive shelves near the top, indexed by degree gap, excess derivative
index, final exponent and spare derivative index. -/
@[irreducible] def board (w Y₀ : ℕ) : Finset Quad :=
  (range Y₀).sigma fun i => (range (Y₀-i)).sigma fun j =>
    (range (j/2+1)).sigma fun d => range (w+d-2*j+1)

def point (a w i j d s : ℕ) : Shape :=
  vec (a-w-i+s+j) (w+d-2*j-s) (j-2*d) d
def display (a w : ℕ) (v : Quad) := point a w v.1 v.2.1 v.2.2.1 v.2.2.2
def readOff (a w : ℕ) (x : Shape) : Quad :=
  ⟨a-x.degree,x 2+2*x 3,x 3,w-ord x⟩

theorem board_iff : ⟨i,j,d,s⟩ ∈ board w Y₀ ↔
    i < Y₀ ∧ j < Y₀-i ∧ d < j/2+1 ∧ s < w+d-2*j+1 := by
  unfold board
  simp only [mem_sigma,mem_range]

theorem info (h : Fit a w z p Y₀) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1) :
    (point a w i j d s).degree = a-i ∧ ord (point a w i j d s)=w-s ∧
    point a w i j d s 1+point a w i j d s 2+point a w i j d s 3=w-s-j := by
  have ha := h.tall
  have hw := h.narrow
  rw [deg_eq,ord_eq]
  change a-w-i+s+j+(w+d-2*j-s)+(j-2*d)+d=a-i ∧
    w+d-2*j-s+2*(j-2*d)+3*d=w-s ∧ w+d-2*j-s+(j-2*d)+d=w-s-j
  omega

theorem read_display (h : Fit a w z p Y₀) {v : Quad} (hv : v ∈ board w Y₀) :
    readOff a w (display a w v) = v := by
  rcases v with ⟨i,j,d,s⟩
  obtain ⟨hi,hj,hd,hs⟩ := board_iff.mp hv
  obtain ⟨ha,hw,_⟩ := info h hi hj hd hs
  have h₁ := h.tall
  have h₂ := h.narrow
  change readOff a w (point a w i j d s) = _
  rw [readOff,ha,hw]
  change (⟨a-(a-i),j-2*d+2*d,d,w-(w-s)⟩ : Quad) = _
  rw [show a-(a-i)=i by omega,show j-2*d+2*d=j by omega,show w-(w-s)=s by omega]

theorem display_inj (h : Fit a w z p Y₀) : Set.InjOn (display a w) (↑(board w Y₀)) := by
  intro i hi j hj he
  exact (read_display h hi).symm.trans ((congrArg _ he).trans (read_display h hj))

theorem board_inside (h : Fit a w z p Y₀) :
    (board w Y₀).image (display a w) ⊆ Hinge.pool a w z p := by
  intro x hx
  obtain ⟨⟨i,j,d,s⟩,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨hi,hj,hd,hs⟩ := board_iff.mp hv
  obtain ⟨ha,hw,_⟩ := info h hi hj hd hs
  refine Hinge.inside.mpr ⟨ha.trans_le (Nat.sub_le ..),hw.trans_le (Nat.sub_le ..),?_,?_⟩
  · change d ≤ z
    have := h.third
    omega
  · change j-2*d+d ≤ p
    have := h.pair
    omega

theorem covered (h : Fit a w z p Y₀) (hx : x ∈ Hinge.pool a w z p)
    (hh : a-x.degree+(x 2+2*x 3)<Y₀) : x ∈ (board w Y₀).image (display a w) := by
  obtain ⟨ha,hw,_⟩ := Hinge.inside.mp hx
  have h₁ := h.tall
  have h₂ := h.narrow
  rw [ord_eq] at hw
  refine mem_image.mpr ⟨readOff a w x,?_,?_⟩
  · rw [readOff,board_iff,ord_eq]
    omega
  simp only [readOff,display,point]
  rw [deg_eq,ord_eq]
  rw [deg_eq] at ha hh
  have he : vec (x 0) (x 1) (x 2) (x 3) = x := by
    ext t
    fin_cases t <;> rfl
  refine Eq.trans ?_ he
  congr 1 <;> omega

theorem kept_iff (h : Fit a w z p Y₀) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1) :
    point a w i j d s ∈ tiles a w z p (a+w-Y₀) ↔ Y₀-i-j ≤ s := by
  have hv : point a w i j d s ∈ Hinge.pool a w z p :=
    board_inside h (mem_image.mpr ⟨⟨i,j,d,s⟩,board_iff.mpr ⟨hi,hj,hd,hs⟩,rfl⟩)
  obtain ⟨h₁,h₂,h₃⟩ := info h hi hj hd hs
  rw [tiles,mem_filter,and_iff_right hv,slope_eq,h₁,h₃]
  have := h.tall
  have := h.narrow
  omega

end Aster71.Bevel
end
end
end

section
set_option autoImplicit false

section BevelRow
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




/-- On the upper corner, either the third derivative capacity or the remaining
ordinary degree determines the last usable row. -/
def edge (s e : ℕ) := min (3*s) (2*s+e)

theorem edge_bound {A B C D T U P W Z₀ J : ℕ}
    (hJ : J=C+2*D) (hS : B+2*C+3*D+s=W)
    (hA : T ≤ A) (hT : T ≤ s)
    (hw : U+s+2*J ≤ W)
    (hp : U+s+4*J ≤ 4*P)
    (hz : U+s+2*J ≤ 2*(Z₀+P))
    (h₁ : U ≤ 3*T) (h₂ : U ≤ 2*T+(Z₀-D)) :
    U ≤ Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)) := by
  have he : U ≤ 2*T+(P-(C+D)) := by omega
  have hf : 2*(U-T) ≤ U+s := by omega
  have h₃ : U ≤ T+(P-(C+D))+min (Z₀-D) (P-(C+D)) := by omega
  have h₄ : U ≤ s+B := by omega
  have h₅ : 4*U ≤ 6*s+3*B := by omega
  have h₆ : 3*U ≤ 4*s+2*B := by omega
  unfold Tickets.pairedGain Tickets.gain Tickets.limit
  dsimp only
  repeat' first | apply le_min | rw [Nat.le_div_iff_mul_le (by decide)]
  all_goals omega

theorem edge_exact {A B C D T P W Z₀ J : ℕ}
    (hJ : J=C+2*D) (hS : B+2*C+3*D+s=W)
    (hA : T = min A s)
    (hw : m ≤ W ∧ (0 < m → m+s+2*J ≤ W))
    (hp : 0 < m → m+s+4*J ≤ 4*P)
    (hz : 0 < m → m+s+2*J ≤ 2*(Z₀+P)) :
    m-Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)) = m-edge T (Z₀-D) := by
  rcases Nat.eq_zero_or_pos m with he|he
  · simp [he]
  let U := min m (edge T (Z₀-D))
  have h₁ : U ≤ m := min_le_left ..
  have h₂ : U ≤ 3*T := (min_le_right ..).trans (min_le_left ..)
  have h₃ : U ≤ 2*T+(Z₀-D) := (min_le_right ..).trans (min_le_right ..)
  have h₄ := edge_bound (U:=U) (A:=A) (P:=P) (Z₀:=Z₀) hJ hS
    (le_trans hA.le (min_le_left ..)) (le_trans hA.le (min_le_right ..))
    (by have := hw.2 he;omega) (by have := hp he;omega) (by have := hz he;omega) h₂ h₃
  have h₅ : Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)) ≤ edge T (Z₀-D) := by
    let e := min (Z₀-D) (P-(C+D))
    have he : Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)) ≤ Tickets.gain A B C s e := min_le_left ..
    have ht : Tickets.gain A B C s e ≤ edge T e := by
      rw [hA]
      rcases le_total A s with h|h
      · rw [min_eq_left h]
        exact min_le_left ..
      rw [min_eq_right h]
      exact (min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..))
    refine (he.trans ht).trans ?_
    exact min_le_min le_rfl (Nat.add_le_add_left (min_le_left ..) _)
  unfold U at h₄
  omega

end Aster71.Bevel
end
end
end BevelRow

section BevelPoint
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





variable {Y₀ : ℕ}

def paid (a w z p Y₀ m : ℕ) (x : Shape) :=
  if x ∈ tiles a w z p (a+w-Y₀) then charge w z p (a+w-Y₀) m x else 0

theorem gain_tall (ha : s ≤ a) :
    Tickets.pairedGain a b c s e f = Tickets.pairedGain s b c s e f := by
  unfold Tickets.pairedGain Tickets.gain
  dsimp only
  have he : Tickets.limit b c s (min e f) ≤ min (3*s) (2*s+min e f) :=
    le_trans (min_le_left ..) (min_le_left ..)
  generalize Tickets.limit b c s (min e f) = t at *
  rw [min_eq_right (show t ≤ min (3*a) (2*a+min e f) by omega),min_eq_right he,
    min_eq_right (show s+f+min e f ≤ a+f+min e f by omega),min_self]

theorem off_board (h : Fit a w z p Y₀) (hx : x ∈ Hinge.pool a w z p)
    (hn : x ∉ (board w Y₀).image (display a w)) :
    Hinge.charge w z p m x = paid a w z p Y₀ m x := by
  have he : Y₀ ≤ a-x.degree+(x 2+2*x 3) := le_of_not_gt (fun hh => hn (covered h hx hh))
  obtain ⟨ha,hw,_⟩ := Hinge.inside.mp hx
  have h₁ := h.tall
  have h₂ := h.narrow
  have hh := deg_eq x
  rw [ord_eq] at hw
  have ht : x ∈ tiles a w z p (a+w-Y₀) := by
    rw [tiles,mem_filter,slope_eq]
    exact ⟨hx,by omega⟩
  by_cases ho : offset (a+w-Y₀) x.degree = 0
  · simp only [paid,if_pos ht,charge,Hinge.charge,ho,Nat.sub_zero]
  unfold offset at ho
  let t := offset (a+w-Y₀) x.degree
  let v := w-(x 1+2*x 2+3*x 3)
  have hv : v ≤ x 0-t := by unfold v t offset;omega
  rw [paid,if_pos ht,Hinge.charge,charge]
  dsimp only [Tickets.Joint.fee,Tickets.Joint.saved]
  rw [gain_tall (show v ≤ x 0 by omega),gain_tall hv]
  generalize Tickets.pairedGain v (x 1) (x 2) v (z-x 3) (p-(x 2+x 3)) = g
  have ha' : t ≤ x 0 := by unfold t offset;omega
  change m-(x 0+_) = m-t-(x 0-t+_)
  omega

def ridge (e s : ℕ) := s+edge s e
def height (a w i j m : ℕ) := m+w+i-(a+j)

theorem on_row (h : Fits a w z p Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1)
    (ht : t ≤ a-w-i+s+j)
    (ht' : min (a-w-i+s+j-t) s = q) :
    Tickets.Joint.fee w z p (m-t) (a-w-i+s+j-t) (w+d-2*j-s) (j-2*d) d =
      height a w i j m - (s+edge q (z-d)) := by
  have ha := h.tall
  have hw := h.narrow
  have h₀ := h.first
  have h₁ := h.second
  have h₂ := h.last
  have hm : w+d-2*j-s+2*(j-2*d)+3*d+s=w := by omega
  have hs' : w-(w+d-2*j-s+2*(j-2*d)+3*d)=s := by omega
  rw [Tickets.Joint.fee,Tickets.Joint.saved,hs',←Nat.sub_sub]
  rw [edge_exact (W:=w) (P:=p) (Z₀:=z) (J:=j) (by omega) hm ht'.symm
    (by omega) (by omega) (by omega)]
  unfold height
  omega

theorem release_eq (h : Fits a w z p Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1) :
    Hinge.charge w z p m (point a w i j d s) = height a w i j m - ridge (z-d) s := by
  have hh := on_row h hi hj hd hs (t:=0) (q:=s) (by omega) (by omega)
  simp only [Nat.sub_zero] at hh
  exact hh

theorem take_eq (h : Fits a w z p Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1) :
    paid a w z p Y₀ m (point a w i j d s) =
      if Y₀-i-j ≤ s then height a w i j m - ((Y₀-i-j)+ridge (z-d) (s-(Y₀-i-j))) else 0 := by
  have ha := h.tall
  have hw := h.narrow
  simp only [paid,kept_iff h.toFit hi hj hd hs]
  split
  next hv =>
    have hdg := (info h.toFit hi hj hd hs).1
    let r := offset (a+w-Y₀) (a-i)
    have hr : a-w-i+s+j-r=s-(Y₀-i-j) := by unfold r offset;omega
    rw [charge,hdg]
    have hh := on_row h hi hj hd hs (t:=r) (q:=s-(Y₀-i-j)) (by unfold r offset;omega)
      (by omega)
    unfold ridge
    rw [←add_assoc,Nat.add_sub_of_le hv]
    exact hh
  rfl

end Aster71.Bevel
end
end
end BevelPoint
end

section
set_option autoImplicit false

section BevelCount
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





def ceil4 (x : ℕ) := (x+3)/4
def delta34 (x : ℕ) := (x+2)/3-(x+3)/4
def level (e s : ℕ) := s+min (3*s) (2*s+e)
def rowGain (e h q : ℕ) :=
  ∑ r ∈ range q,(ceil4 (h-r)+delta34 (h-r-4*e))

theorem less_level (e s h : ℕ) :
    level e s < h ↔ s < ceil4 h + delta34 (h-4*e) := by
  unfold level ceil4 delta34
  omega

theorem below_count (hn : h ≤ n) (e : ℕ) :
    (∑ s ∈ range n, if level e s < h then 1 else 0) =
      ceil4 h + delta34 (h-4*e) := by
  have he : (range n).filter (fun s => level e s < h) =
      range (ceil4 h + delta34 (h-4*e)) := by
    ext s
    rw [mem_filter,mem_range,mem_range,←less_level]
    unfold level
    omega
  rw [←sum_filter,he,sum_const,card_range,smul_eq_mul,mul_one]

def spent (e q h s : ℕ) := if q ≤ s then h-(q+level e (s-q)) else 0

theorem shifted (hn : h ≤ n) (hq : q ≤ n) (e : ℕ) :
    (∑ s ∈ range n,spent e q h s) = ∑ s ∈ range n,(h-q-level e s) := by
  conv_lhs => rw [show n=q+(n-q) by omega,sum_range_add]
  have hz : (∑ s ∈ range q,spent e q h s)=0 := by
    refine sum_eq_zero fun s hs => ?_
    rw [spent,if_neg (not_le.mpr (mem_range.mp hs))]
  rw [hz,zero_add]
  trans ∑ s ∈ range (n-q),(h-q-level e s)
  · refine sum_congr rfl fun s _ => ?_
    rw [spent,if_pos (by omega),show q+s-q=s by omega,Nat.sub_sub]
  refine sum_subset (range_mono (Nat.sub_le n q)) fun s hs ht => ?_
  rw [mem_range] at ht
  unfold level
  omega

theorem row_split (hn : h ≤ n) (hq : q ≤ n) (e : ℕ) :
    (∑ s ∈ range n,(h-level e s)) =
      (∑ s ∈ range n,spent e q h s) + rowGain e h q := by
  have hh (s : ℕ) : h-level e s = h-q-level e s +
      ∑ r ∈ range q,if level e s < h-r then 1 else 0 := by
    have he : (range q).filter (fun r => level e s < h-r) = range (min q (h-level e s)) := by
      ext r
      rw [mem_filter,mem_range,mem_range]
      omega
    rw [←sum_filter,he,sum_const,card_range,smul_eq_mul,mul_one]
    omega
  rw [shifted hn hq]
  refine (sum_congr rfl (fun s _ => hh s)).trans ?_
  rw [sum_add_distrib,sum_comm (s:=range n) (t:=range q)]
  congr 1
  refine sum_congr rfl fun r _ => below_count (by omega) e

end Aster71.Bevel
end
end
end BevelCount

section BevelDrop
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





variable {Y₀ : ℕ}

def savings (a w z Y₀ m : ℕ) :=
  ∑ i ∈ range Y₀, ∑ j ∈ range (Y₀-i), ∑ d ∈ range (j/2+1),
    rowGain (z-d) (height a w i j m) (Y₀-i-j)

theorem point_sum (h : Fits a w z p Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) :
    (∑ s ∈ range (w+d-2*j+1), Hinge.charge w z p m (point a w i j d s)) =
      (∑ s ∈ range (w+d-2*j+1), paid a w z p Y₀ m (point a w i j d s)) +
        rowGain (z-d) (height a w i j m) (Y₀-i-j) := by
  have hh := h.first
  have hw := h.narrow
  have he := row_split (n:=w+d-2*j+1) (h:=height a w i j m) (q:=Y₀-i-j)
    (by unfold height;omega) (by omega) (z-d)
  refine (sum_congr rfl fun s hs => release_eq h hi hj hd (mem_range.mp hs)).trans
    (he.trans (congrArg (fun n => n+rowGain (z-d) (height a w i j m) (Y₀-i-j)) ?_))
  exact sum_congr rfl fun s hs => (take_eq h hi hj hd (mem_range.mp hs)).symm

theorem displayed (h : Fits a w z p Y₀ m) :
    (∑ x ∈ (board w Y₀).image (display a w), Hinge.charge w z p m x) =
      (∑ x ∈ (board w Y₀).image (display a w), paid a w z p Y₀ m x) +
      savings a w z Y₀ m := by
  rw [sum_image (display_inj h.toFit),sum_image (display_inj h.toFit)]
  unfold board savings
  simp only [sum_sigma,display]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [←sum_add_distrib]
  exact sum_congr rfl fun d hd => point_sum h (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd)

/-- Identity for the full top-degree correction. The two sides use the same
basis outside the listed rows. -/
theorem charge_sum (h : Fits a w z p Y₀ m) :
    (∑ x ∈ Hinge.pool a w z p,Hinge.charge w z p m x) =
      bill a w z p (a+w-Y₀) m + savings a w z Y₀ m := by
  have hs : tiles a w z p (a+w-Y₀) ⊆ Hinge.pool a w z p := by
    rw [tiles];exact filter_subset _ _
  have hp : ∑ x ∈ Hinge.pool a w z p,paid a w z p Y₀ m x = bill a w z p (a+w-Y₀) m := by
    rw [←sum_subset hs (f:=paid a w z p Y₀ m) (fun x _ hx => by rw [paid,if_neg hx])]
    exact sum_congr rfl fun x hx => by rw [paid,if_pos hx]
  have hv := board_inside h.toFit
  rw [←hp,←sum_sdiff hv,←sum_sdiff hv (f:=paid a w z p Y₀ m),displayed h,add_assoc]
  exact congrArg (fun n => n+_) (sum_congr rfl fun x hx => off_board h.toFit
    (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)

end Aster71.Bevel
end
end
end BevelDrop
end

section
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





variable {Y₀ Y₁ X₀ X₁ : ℕ}

def baseLine (a w Y₀ m : ℕ) := ∑ i ∈ range Y₀, ∑ j ∈ range (Y₀-i),
  (j/2+1) * ∑ r ∈ range (Y₀-i-j), ceil4 (height a w i j m-r)

def pocket (Y₀ : ℕ) : Finset Quad := (range Y₀).sigma fun i =>
  (range (Y₀-i)).sigma fun j => (range (j/2+1)).sigma fun _ => range (Y₀-i-j)
def corner (a w z m : ℕ) (v : Quad) :=
  height a w v.1 v.2.1 m - v.2.2.2 - 4*(z-v.2.2.1)
def surplus (a w z Y₀ m : ℕ) :=
  ∑ v ∈ pocket Y₀,delta34 (corner a w z m v)

theorem split_gain (a w z Y₀ m : ℕ) :
    savings a w z Y₀ m = baseLine a w Y₀ m + surplus a w z Y₀ m := by
  unfold savings baseLine surplus rowGain pocket
  simp only [sum_sigma,corner,sum_add_distrib,sum_const,card_range,smul_eq_mul]

theorem mem_pocket : ⟨i,j,d,r⟩ ∈ pocket Y₀ ↔
    i < Y₀ ∧ j < Y₀-i ∧ d < j/2+1 ∧ r < Y₀-i-j := by
  simp only [pocket,mem_sigma,mem_range]

theorem pocket_mono (h : Y₀ ≤ Y₁) : pocket Y₀ ⊆ pocket Y₁ := by
  rintro ⟨i,j,d,r⟩ hv
  rw [mem_pocket] at hv ⊢
  omega

def triangle (n : ℕ) := (range n).sigma fun i => range (n-i)
theorem triangle_card (n : ℕ) : (triangle n).card = n*(n+1)/2 := by
  have he (n : ℕ) : 2*(∑ i ∈ range n,(n-i)) = n*(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh : ∑ i ∈ range n,(n+1-i) = ∑ i ∈ range n,(n-i+1) :=
        sum_congr rfl fun i hi => by have := mem_range.mp hi;omega
      rw [sum_range_succ,hh,sum_add_distrib,sum_const,card_range,smul_eq_mul]
      rw [show n+1-n=1 by omega]
      linarith only [ih]
  simp only [triangle,card_sigma,card_range]
  have := he n
  omega

def activeCorner (a w z Y₀ m : ℕ) :=
  (pocket Y₀).filter fun v => 0 < corner a w z m v

def stamp (Y₀ : ℕ) (v : Quad) : (Σ _ : ℕ, ℕ) × ℕ × ℕ :=
  (⟨v.2.1-2*v.2.2.1,v.2.2.2⟩,Y₀-v.1-v.2.1,v.2.2.1)

theorem stamp_inj (Y₀ : ℕ) : Set.InjOn (stamp Y₀) (↑(pocket Y₀)) := by
  rintro ⟨i,j,d,r⟩ h₁ ⟨i',j',d',r'⟩ h₂ he
  have hs := mem_pocket.mp h₁
  have ht := mem_pocket.mp h₂
  have hd := congrArg (fun z => z.2.2) he
  have hj := congrArg (fun z => z.1.1) he
  have hi := congrArg (fun z => z.2.1) he
  have hr := congrArg (fun z => z.1.2) he
  simp only [stamp] at hd hj hi hr
  rw [show i=i' by omega,show j=j' by omega,show d=d' by omega,show r=r' by omega]

theorem active_bound (hZ : m+w+Y₀ ≤ a+4*z+X₀) :
    (activeCorner a w z Y₀ m).card ≤
      ((X₀/2+1)*(X₀/2+2)/2)*((X₀+1)*(Y₀/2+1)) := by
  have hh : (activeCorner a w z Y₀ m).image (stamp Y₀) ⊆
      triangle (X₀/2+1) ×ˢ (range (X₀+1) ×ˢ range (Y₀/2+1)) := by
    intro x hx
    obtain ⟨⟨i,j,d,r⟩,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨hg,he⟩ := mem_filter.mp hv
    have ht := mem_pocket.mp hg
    simp only [corner,height] at he
    simp only [stamp,mem_product,triangle,mem_sigma,mem_range]
    omega
  have h₁ := card_le_card hh
  rw [card_image_of_injOn ((stamp_inj Y₀).mono (show (↑(activeCorner a w z Y₀ m) : Set Quad)
    ⊆ ↑(pocket Y₀) from fun v hv => (mem_filter.mp hv).1)),card_product,card_product,
    card_range,card_range,triangle_card] at h₁
  exact h₁

end Aster71.Bevel
end
end
end

section
set_option autoImplicit false

section BevelLine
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





variable {Y₀ Y₁ X₀ X₁ : ℕ}


def weightRow (n : ℕ) := (n/2+1)*((n+1)/2+1)
def pen (n : ℕ) := (n/4+1)*(n-2*(n/4))

theorem sum_weightRow (n : ℕ) : ∑ j ∈ range (n+1),(j/2+1) = weightRow n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_range_succ,ih,weightRow,weightRow]
    rw [show (n+1+1)/2=n/2+1 by omega]
    ring

theorem pen_next (n : ℕ) : pen (n+1) = pen n + ceil4 (n+1) := by
  unfold pen ceil4
  rw [show (n+1+3)/4=n/4+1 by omega]
  by_cases he : (n+1)/4 = n/4
  · rw [he,show n+1-2*(n/4)=n-2*(n/4)+1 by omega]
    ring
  rw [show (n+1)/4=n/4+1 by omega,show n+1-2*(n/4+1)=2*(n/4)+2 by omega,
    show n-2*(n/4)=2*(n/4)+3 by omega]
  ring

theorem add_pen (m a n : ℕ) :
    (∑ i ∈ range n,ceil4 (m+i-a)) + pen (m-(a+1)) = pen (m+n-(a+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_right_comm,ih]
    by_cases h : m+n≤a
    · rw [show m+n-(a+1)=0 by omega,show m+n-a=0 by omega,show m+(n+1)-(a+1)=0 by omega]
      decide
    rw [show m+(n+1)-(a+1)=(m+n-(a+1))+1 by omega,pen_next,
      show m+n-(a+1)+1=m+n-a by omega]

theorem collapse (f : ℕ → ℕ) (n : ℕ) :
    (∑ j ∈ range n,(j/2+1)*∑ r ∈ range (n-j),f (j+r)) =
      ∑ k ∈ range n,weightRow k*f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he (j : ℕ) (hj : j ∈ range n) :
        (j/2+1)*∑ r ∈ range (n+1-j),f (j+r) =
        (j/2+1)*∑ r ∈ range (n-j),f (j+r) + (j/2+1)*f n := by
      have := mem_range.mp hj
      rw [show n+1-j=n-j+1 by omega,sum_range_succ,show j+(n-j)=n by omega,mul_add]
    rw [sum_range_succ,sum_range_succ,sum_congr rfl he,sum_add_distrib,ih,
      ←sum_mul,show n+1-n=1 by omega,sum_range_one,add_zero,add_assoc,
      ←add_mul,←sum_range_succ (f:=fun j => j/2+1),sum_weightRow]

theorem swap_tri (f : ℕ → ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range n,∑ j ∈ range (n-i),f i j) =
      ∑ j ∈ range n,∑ i ∈ range (n-j),f i j := by
  have he (i : ℕ) : (range n).filter (fun j => i+j<n) = range (n-i) := by
    ext j
    rw [mem_filter,mem_range,mem_range]
    omega
  trans ∑ i ∈ range n,∑ j ∈ range n,if i+j<n then f i j else 0
  · refine sum_congr rfl fun i _ => ?_
    rw [←sum_filter,he]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [add_comm _ j]
  rw [←sum_filter,he]

def spanCharge (Y₀ v x : ℕ) := ∑ j ∈ range Y₀,weightRow j*pen (x-v*j)

theorem line_eq (a w Y₀ m : ℕ) :
    baseLine a w Y₀ m + spanCharge Y₀ 1 (m+w-(a+1)) =
      spanCharge Y₀ 2 (m+w+Y₀-(a+1)) := by
  let f := fun i k => ceil4 (m+w+i-(a+k))
  have hx (i : ℕ) : (∑ j ∈ range (Y₀-i),(j/2+1)*
      ∑ r ∈ range (Y₀-i-j),ceil4 (height a w i j m-r)) =
      ∑ k ∈ range (Y₀-i),weightRow k*f i k := by
    rw [←collapse]
    refine sum_congr rfl fun j _ => congrArg ((j/2+1)*·) (sum_congr rfl fun r _ => ?_)
    unfold f height
    rw [Nat.sub_sub,add_assoc a]
  unfold baseLine spanCharge
  rw [sum_congr rfl (fun i _ => hx i),swap_tri (fun i k => weightRow k*f i k),←sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have he := mem_range.mp hk
  rw [←mul_sum,←mul_add]
  refine congrArg (weightRow k*·) ?_
  dsimp only [f]
  rw [show m+w-(a+1)-1*k=m+w-(a+k+1) by omega, add_pen,
    show m+w+(Y₀-k)-(a+k+1)=m+w+Y₀-(a+1)-2*k by omega]

end Aster71.Bevel
end
end
end BevelLine

section BevelLoss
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


variable {Y₀ : ℕ}
def sumRows (a w Y₀ : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∑ k ∈ range Y₀, weightRow k * ∑ i ∈ range (Y₀-k), f (a-i) (w-k)

def missed (f : ℕ → ℕ → ℕ) (a w z p Y₀ : ℕ) (x : Shape) :=
  if x ∈ tiles a w z p (a+w-Y₀) then 0 else f x.degree (x 1+x 2+x 3)

theorem missed_sum (h : Fit a w z p Y₀) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (f : ℕ → ℕ → ℕ) :
    (∑ s ∈ range (w+d-2*j+1), missed f a w z p Y₀ (point a w i j d s)) =
      ∑ s ∈ range (Y₀-i-j),f (a-i) (w-(j+s)) := by
  have := h.narrow
  rw [← sum_subset (range_mono (show Y₀-i-j ≤ w+d-2*j+1 by omega))
    (f:=fun s => missed f a w z p Y₀ (point a w i j d s)) (by
      intro s hs hn
      rw [mem_range] at hn hs
      rw [missed,if_pos ((kept_iff h hi hj hd hs).mpr (by omega))])]
  refine sum_congr rfl fun s hs => ?_
  rw [mem_range] at hs
  have hx : s < w+d-2*j+1 := by omega
  obtain ⟨hn,_,hg⟩ := info h hi hj hd hx
  rw [missed,if_neg (mt (kept_iff h hi hj hd hx).mp (not_le.mpr hs)),hn,hg,
    show w-s-j=w-(j+s) by omega]

theorem missed_board (h : Fit a w z p Y₀) (f : ℕ → ℕ → ℕ) :
    (∑ x ∈ (board w Y₀).image (display a w), missed f a w z p Y₀ x) =
      sumRows a w Y₀ f := by
  rw [sum_image (display_inj h)]
  unfold board sumRows
  simp only [sum_sigma,display,mul_sum]
  rw [swap_tri (fun k i => weightRow k*f (a-i) (w-k))]
  refine sum_congr rfl fun i hi => ?_
  rw [←collapse (fun k => f (a-i) (w-k))]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_congr rfl (fun d hd => missed_sum h (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) f)]
  simp [sum_const]

theorem loss_eq (h : Fit a w z p Y₀) (f : ℕ → ℕ → ℕ) :
    (∑ x ∈ Hinge.pool a w z p,f x.degree (x 1+x 2+x 3)) =
      (∑ x ∈ tiles a w z p (a+w-Y₀),f x.degree (x 1+x 2+x 3)) + sumRows a w Y₀ f := by
  have hs : tiles a w z p (a+w-Y₀) ⊆ Hinge.pool a w z p := filter_subset _ _
  have hm : ∑ x ∈ Hinge.pool a w z p,missed f a w z p Y₀ x =
      ∑ x ∈ Hinge.pool a w z p \ tiles a w z p (a+w-Y₀),f x.degree (x 1+x 2+x 3) := by
    rw [←sum_sdiff hs (f:=missed f a w z p Y₀),sum_eq_zero (s:=tiles a w z p (a+w-Y₀))
      (f:=missed f a w z p Y₀) (fun x hx => by rw [missed,if_pos hx]),add_zero]
    exact sum_congr rfl fun x hx => by rw [missed,if_neg (mem_sdiff.mp hx).2]
  rw [←sum_sdiff hs,←hm,add_comm,←missed_board h]
  congr 1
  symm
  apply sum_subset (board_inside h)
  intro x hx hn
  have he : Y₀ ≤ a-x.degree+(x 2+2*x 3) := le_of_not_gt (fun hh => hn (covered h hx hh))
  obtain ⟨ha,hw,_⟩ := Hinge.inside.mp hx
  have h₁ := h.tall
  have h₂ := h.narrow
  have hh := deg_eq x
  rw [ord_eq] at hw
  rw [missed,if_pos (show x ∈ tiles a w z p (a+w-Y₀) from by
    rw [tiles,mem_filter,slope_eq];exact ⟨hx,by omega⟩)]

end Aster71.Bevel
end
end
end BevelLoss
end
end

section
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





theorem twos (f : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ range n,f k) =
      (∑ k ∈ range ((n+1)/2),f (2*k)) + ∑ k ∈ range (n/2),f (2*k+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    rcases Nat.even_or_odd n with h|h
    · obtain ⟨j,h⟩ := h
      rw [show (n+1)/2=j by omega,show n/2=j by omega,show (n+1+1)/2=j+1 by omega,
        sum_range_succ,show 2*j=n by omega,add_right_comm]
    obtain ⟨j,h⟩ := h
    rw [show (n+1)/2=j+1 by omega,show n/2=j by omega,show (n+1+1)/2=j+1 by omega,
      sum_range_succ (f:=fun k => f (2*k+1)),show 2*j+1=n by omega,add_assoc]

def chunk (f : ℕ → ℕ) (n r : ℕ) :=
  ∑ k ∈ range ((n+3-r)/4),f (4*k+r)

theorem fours (f : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ range n,f k) =
      (chunk f n 0 + chunk f n 2) + (chunk f n 1 + chunk f n 3) := by
  rw [twos f n,twos (fun k => f (2*k)),twos (fun k => f (2*k+1))]
  simp only [chunk,show ((n+1)/2+1)/2=(n+3-0)/4 by omega,
    show ((n+1)/2)/2=(n+3-2)/4 by omega,show (n/2+1)/2=(n+3-1)/4 by omega,
    show n/2/2=(n+3-3)/4 by omega]
  simp only [show ∀ j : ℕ,2*(2*j)=4*j by intro j;omega,
    show ∀ j : ℕ,2*(2*j+1)=4*j+2 by intro j;omega,add_zero,add_assoc]

/-- Sum a quadratic times a quadratic, clearing power sum denominators. -/
def quadraticSum (a b c d e f n : ℤ) :=
  60*n*a*d + 30*n*(n-1)*(a*e+b*d) +
  10*n*(n-1)*(2*n-1)*(a*f+b*e+c*d) +
  15*n^2*(n-1)^2*(b*f+c*e) +
  2*n*(n-1)*(2*n-1)*(3*n^2-3*n-1)*c*f

theorem quadratic_sum (a b c d e f : ℤ) (n : ℕ) :
    60*(∑ k ∈ range n,(a+b*(k:ℤ)+c*(k:ℤ)^2)*(d+e*(k:ℤ)+f*(k:ℤ)^2)) =
      quadraticSum a b c d e f n := by
  induction n with
  | zero => simp [quadraticSum]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    unfold quadraticSum
    ring

end Aster71.Bevel
end
end
end

section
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


theorem chunk_zero {f : ℕ → ℕ} (n l : ℕ) (he : ∀ k, l ≤ k → f k = 0) :
    (∑ k ∈ range n,f k) = ∑ k ∈ range (min n l), f k := by
  symm
  apply sum_subset (range_mono (min_le_left ..))
  intro i hi h
  rw [mem_range] at hi h
  exact he i (by omega)

theorem pen_poly {k₀ : ℕ} (h : v*k₀ ≤ t/4) :
    (pen (t-4*(v*k₀)):ℤ) = ((t/4:ℕ)+1 : ℤ)*↑(t-2*(t/4)) +
      (-↑v*(↑(t-2*(t/4))+2*((t/4:ℕ)+1 : ℤ)))*(k₀:ℤ) + (2*(v:ℤ)^2)*(k₀:ℤ)^2 := by
  unfold pen
  rw [show (t-4*(v*k₀))/4=t/4-v*k₀ by omega]
  have hq : 2*(v*k₀) ≤ t-2*(t/4) := by omega
  rw [show t-4*(v*k₀)-2*(t/4-v*k₀)=t-2*(t/4)-2*(v*k₀) by omega,
    Nat.cast_mul,Nat.cast_add,Nat.cast_sub h,Nat.cast_sub hq]
  simp only [Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem weight_poly (r k₀ : ℕ) :
    (weightRow (4*k₀+r):ℤ) =
      ↑(r/2+1)*↑((r+1)/2+1) + (2*(↑(r/2+1)+↑((r+1)/2+1)))*(k₀:ℤ) + 4*(k₀:ℤ)^2 := by
  unfold weightRow
  rw [show (4*k₀+r)/2=2*k₀+r/2 by omega,show (4*k₀+r+1)/2=2*k₀+(r+1)/2 by omega]
  push_cast
  ring

def polyRow (n v x r : ℕ) :=
  let t := x-v*r
  let q : ℤ := ↑(t/4)
  let a : ℤ := ↑(r/2+1)
  let b : ℤ := ↑((r+1)/2+1)
  let d : ℤ := ↑(t-2*(t/4))
  quadraticSum (a*b) (2*(a+b)) 4 ((q+1)*d) (-↑v*(d+2*(q+1))) (2*(v:ℤ)^2)
    (↑(min ((n+3-r)/4) (t/4/v+1)))

theorem chunk_exact (hv : 0<v) (n x r : ℕ) :
    60*(chunk (fun j => weightRow j*pen (x-v*j)) n r:ℤ) = polyRow n v x r := by
  let t := x-v*r
  have step (i : ℕ) : x-v*(4*i+r)=t-4*(v*i) := by
    unfold t
    rw [Nat.sub_sub,show v*r+4*(v*i)=v*(4*i+r) by ring]
  unfold chunk
  rw [chunk_zero _ (t/4/v+1)]
  · unfold polyRow
    dsimp only
    rw [←quadratic_sum,Nat.cast_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have ht : i*v ≤ t/4 := (Nat.le_div_iff_mul_le hv).mp (Nat.le_of_lt_succ (lt_min_iff.mp hi).2)
    rw [mul_comm] at ht
    rw [Nat.cast_mul,weight_poly,step,pen_poly ht]
  · intro i hi
    have ht : t/4 < i*v := (Nat.div_lt_iff_lt_mul hv).mp (by omega)
    rw [mul_comm] at ht
    dsimp only
    rw [step,show t-4*(v*i)=0 by omega]
    simp [pen]

/-- In this row only the linear coefficient of the second quadratic is negative.
Separate its contribution so all operations inside a ticket reduce on natural numbers. -/
def rowNumerator (a b c d e f n : ℕ) : ℕ :=
  let s := n*(n-1)
  let p := s*(2*n-1)
  let g := 15*s*s
  60*n*a*d + 30*s*b*d + 10*p*(a*f+c*d) + g*b*f + 2*p*(3*s-1)*c*f
    - e*(30*s*a + 10*p*b + g*c)

theorem rowNumerator_eq (a b c d e f n : ℕ) :
    rowNumerator a b c d e f n =
    (quadraticSum a b c d (-(e:ℤ)) f n).toNat := by
  have sub (x y : ℕ) : x-y=((x:ℤ)-y).toNat := by omega
  unfold rowNumerator
  dsimp only
  rw [sub]
  congr 1
  unfold quadraticSum
  match n with
  | 0 => simp
  | 1 => push_cast; ring
  | n+2 =>
    have hp : 1≤3*((n+2)*(n+2-1)) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hp,Nat.cast_sub (show 1≤2*(n+2) by omega),
      Nat.cast_sub (show 1≤n+2 by omega)]
    push_cast
    ring

def ticketRow (n v x r : ℕ) :=
  let t := x-v*r
  let q := t/4
  let a := r/2+1
  let b := (r+1)/2+1
  let d := t-2*q
  rowNumerator (a*b) (2*(a+b)) 4 ((q+1)*d) (v*(d+2*(q+1))) (2*v^2)
    (min ((n+3-r)/4) (q/v+1))

theorem ticketRow_eq (n v x r : ℕ) : ticketRow n v x r = (polyRow n v x r).toNat := by
  unfold ticketRow polyRow
  dsimp only
  rw [rowNumerator_eq]
  push_cast
  rw [neg_mul]

def fastSpan (n v x : ℕ) :=
  ((ticketRow n v x 0 + ticketRow n v x 2) + (ticketRow n v x 1 + ticketRow n v x 3)) / 60

theorem fastSpan_eq (hv : 0<v) (n x : ℕ) : fastSpan n v x = spanCharge n v x := by
  unfold fastSpan spanCharge
  simp only [ticketRow_eq,←chunk_exact hv]
  rw [fours]
  omega

-- [ag1 esp_fastline_nat: fastLine]
private theorem fl_add (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem fl_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem fl_sub (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem fl_div (a b : ℕ) : Nat.div a b = a / b := rfl

private def flRowNum (a b c d e f n : ℕ) : ℕ :=
  let s := Nat.mul n (Nat.sub n 1)
  let p := Nat.mul s (Nat.sub (Nat.mul 2 n) 1)
  let g := Nat.mul (Nat.mul 15 s) s
  let t1 := Nat.mul (Nat.mul (Nat.mul 60 n) a) d
  let t2 := Nat.mul (Nat.mul (Nat.mul 30 s) b) d
  let t3 := Nat.mul (Nat.mul 10 p) (Nat.add (Nat.mul a f) (Nat.mul c d))
  let t4 := Nat.mul (Nat.mul g b) f
  let t5 := Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 p) (Nat.sub (Nat.mul 3 s) 1)) c) f
  let pos := Nat.add (Nat.add (Nat.add (Nat.add t1 t2) t3) t4) t5
  let neg := Nat.mul e (Nat.add (Nat.add (Nat.mul (Nat.mul 30 s) a) (Nat.mul (Nat.mul 10 p) b)) (Nat.mul g c))
  Nat.sub pos neg

private theorem flRowNum_eq (a b c d e f n : ℕ) :
    flRowNum a b c d e f n = rowNumerator a b c d e f n := rfl

private def flTicketRow (n v f2 a b x r : ℕ) : ℕ :=
  let t := Nat.sub x (Nat.mul v r)
  let q := Nat.div t 4
  let d := Nat.sub t (Nat.mul 2 q)
  let q1 := Nat.add q 1
  let m1 := Nat.div (Nat.sub (Nat.add n 3) r) 4
  let m2 := Nat.add (Nat.div q v) 1
  let k := match Nat.ble m1 m2 with | true => m1 | false => m2
  flRowNum a b 4 (Nat.mul q1 d) (Nat.mul v (Nat.add d (Nat.mul 2 q1))) f2 k

private theorem flTicketRow_eq (n v x r : ℕ) :
    flTicketRow n v (2 * v ^ 2) ((r / 2 + 1) * ((r + 1) / 2 + 1)) (2 * (r / 2 + 1 + ((r + 1) / 2 + 1))) x r =
    ticketRow n v x r := by
  unfold flTicketRow ticketRow
  dsimp only
  rw [flRowNum_eq]
  simp only [fl_add, fl_mul, fl_sub, fl_div]
  congr 1
  cases hq : Nat.ble ((n + 3 - r) / 4) ((x - v * r) / 4 / v + 1)
  · have hlt : ¬ (n + 3 - r) / 4 ≤ (x - v * r) / 4 / v + 1 := fun h => by
      rw [Nat.ble_eq.mpr h] at hq; exact Bool.false_ne_true hq.symm
    exact (Nat.min_eq_right (Nat.le_of_not_ge hlt)).symm
  · exact (Nat.min_eq_left (Nat.ble_eq.mp hq)).symm

private def flSpan (n v f2 x : ℕ) : ℕ :=
  Nat.div
    (Nat.add
      (Nat.add (flTicketRow n v f2 1 4 x 0) (flTicketRow n v f2 4 8 x 2))
      (Nat.add (flTicketRow n v f2 2 6 x 1) (flTicketRow n v f2 6 10 x 3)))
    60

private theorem flSpan_eq2 (n x : ℕ) : flSpan n 2 8 x = fastSpan n 2 x := by
  unfold flSpan fastSpan
  simp only [fl_add, fl_div]
  rw [← flTicketRow_eq n 2 x 0, ← flTicketRow_eq n 2 x 1, ← flTicketRow_eq n 2 x 2, ← flTicketRow_eq n 2 x 3]
  rfl

private theorem flSpan_eq1 (n x : ℕ) : flSpan n 1 2 x = fastSpan n 1 x := by
  unfold flSpan fastSpan
  simp only [fl_add, fl_div]
  rw [← flTicketRow_eq n 1 x 0, ← flTicketRow_eq n 1 x 1, ← flTicketRow_eq n 1 x 2, ← flTicketRow_eq n 1 x 3]
  rfl

def fastLine (a w y m : ℕ) :=
  let base := Nat.add m w
  let a1 := Nat.add a 1
  Nat.sub (flSpan y 2 8 (Nat.sub (Nat.add base y) a1)) (flSpan y 1 2 (Nat.sub base a1))

theorem fastLine_eq (a w y m : ℕ) : fastLine a w y m = baseLine a w y m := by
  unfold fastLine
  dsimp only
  simp only [fl_add, fl_sub, flSpan_eq2, flSpan_eq1]
  rw [fastSpan_eq (by decide : 0<2), fastSpan_eq (by decide : 0<1), ← line_eq,
    Nat.add_sub_cancel]

end Aster71.Bevel
end
end
end

section
set_option autoImplicit false

section BevelMoment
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


/-- The four weights used for the coefficient budget, clearing a factor of six. -/
def item (c d h e n g : ℕ) := c+d*n+h*g+e*(n-g+1).choose 2

theorem pole_twice (n : ℕ) : 2*(((n+1).choose 2:ℕ):ℤ) = (n:ℤ)*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ (n+1) 1,Nat.choose_one_right,Nat.cast_add,mul_add,ih]
    push_cast;ring

def budgetPoly (a c d h e g x M : ℤ) :=
  6*c + 3*d*(2*a+1-M) + 6*h*g + e*(3*x^2+6*x+2-3*(x+1)*M+M^2)

theorem item_row {g : ℕ} (ha : g+n ≤ a) (c d h e : ℕ) :
    6*((∑ i ∈ range n,item c d h e (a-i) g : ℕ):ℤ) =
      (n:ℤ)*budgetPoly a c d h e g ((a:ℤ)-g) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_add,mul_add,ih (by omega)]
    have he := pole_twice (a-n-g)
    rw [Nat.cast_sub (by omega : g≤a-n),Nat.cast_sub (by omega : n≤a)] at he
    rw [item,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub (by omega : n≤a)]
    rw [Nat.cast_succ]
    unfold budgetPoly
    linear_combination (3*(e:ℤ))*he

def stepPoly (d h e x M : ℤ) := 6*d-12*h+e*(18*x+18-10*M)

theorem shift_poly (a c d h e g x M i : ℤ) :
    budgetPoly a c d h e (g-2*i) (x+2*i) (M-2*i) =
    budgetPoly a c d h e g x M + stepPoly d h e x M*i + 28*e*i^2 := by
  unfold budgetPoly stepPoly
  ring

def quinticSum (r M A B C n : ℤ) :=
  quadraticSum ((r+1)*M) ((r+2)*M-2*(r+1)) (M-2*(r+2)) A B C n -
    2*(15*n^2*(n-1)^2*A+2*n*(n-1)*(2*n-1)*(3*n^2-3*n-1)*B+
      5*n^2*(n-1)^2*(2*n^2-2*n-1)*C)

theorem quintic_sum (r M A B C : ℤ) (n : ℕ) :
    60*(∑ i ∈ range n,((i:ℤ)+1)*(i+1+r)*(M-2*i)*(A+B*i+C*(i:ℤ)^2)) =
      quinticSum r M A B C n := by
  induction n with
  | zero => simp [quinticSum,quadraticSum]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    unfold quinticSum quadraticSum
    ring

end Aster71.Bevel
end
end
end BevelMoment

section BevelTotals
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
local notation "xx" => MvPolynomial.x₀ (R:=Polynomial k) (σ:=Coord)


variable {Y₀ : ℕ}

def edgeMoment (a w Y₀ c d h e r : ℕ) :=
  let M : ℤ := (Y₀:ℤ)-r
  let G : ℤ := (w:ℤ)-r
  let x₀ : ℤ := (a:ℤ)-G
  quinticSum r M (budgetPoly a c d h e G x₀ M)
    (stepPoly d h e x₀ M) (28*e) (↑((Y₀+1-r)/2))

def edgeItem (a w Y₀ c d h e j : ℕ) :=
  weightRow j * ∑ i ∈ range (Y₀-j), item c d h e (a-i) (w-j)

theorem moment_sum (ha : 2*w ≤ a) (hw : 2*Y₀ ≤ w) (hr : r ≤ 1) (c d h e : ℕ) :
    360*((∑ k ∈ range ((Y₀+1-r)/2), edgeItem a w Y₀ c d h e (2*k+r):ℕ):ℤ) =
      edgeMoment a w Y₀ c d h e r := by
  unfold edgeMoment
  dsimp only
  rw [←quintic_sum,Nat.cast_sum,show (360:ℤ)=60*6 by rfl,mul_assoc,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have he : 2*j+r<Y₀ := by omega
  have hn : w-(2*j+r)+(Y₀-(2*j+r)) ≤ a := by omega
  rw [edgeItem,Nat.cast_mul,mul_left_comm,item_row hn,weightRow,
    show (2*j+r)/2=j by omega,show (2*j+r+1)/2=j+r by omega,
    Nat.cast_sub (le_of_lt he),Nat.cast_sub (by omega : 2*j+r ≤ w)]
  push_cast
  rw [show (Y₀:ℤ)-(2*j+r)=(Y₀:ℤ)-r-2*j by ring,
      show (w:ℤ)-(2*j+r)=(w:ℤ)-r-2*j by ring,
      show (a:ℤ)-(w-r-2*(j:ℤ))=(a:ℤ)-(w-r)+2*j by ring,
      shift_poly]
  ring

def sumByParity (a w Y₀ c d h e : ℕ) :=
  (edgeMoment a w Y₀ c d h e 0 + edgeMoment a w Y₀ c d h e 1).toNat / 360

theorem sumByParity_eq (ha : 2*w ≤ a) (hw : 2*Y₀ ≤ w) (c d h e : ℕ) :
    sumByParity a w Y₀ c d h e = sumRows a w Y₀ (item c d h e) := by
  rw [sumByParity,←moment_sum ha hw (by decide : 0≤1),←moment_sum ha hw (by decide : 1≤1),
    Nat.sub_zero,Nat.add_sub_cancel]
  change _ = ∑ j ∈ range Y₀,edgeItem a w Y₀ c d h e j
  rw [twos (edgeItem a w Y₀ c d h e) Y₀]
  simp only [add_zero]
  omega

/-- The weight of a row contributes only its first three binomial moments. -/
def μOne (r M n : ℤ) := quinticSum r M 3 0 0 n
def μTwo (r M n : ℤ) := quinticSum r M (3*(M-1)) (-6) 0 n
def μThree (r M n : ℤ) := quinticSum r M ((M-1)*(M-2)) (6-4*M) 4 n

theorem splitTier (r M n A B C : ℤ) :
    quinticSum r M (3*A+3*(M-1)*B+(M-1)*(M-2)*C) (-6*B+(6-4*M)*C) (4*C) n =
    A*μOne r M n + B*μTwo r M n + C*μThree r M n := by
  unfold μOne μTwo μThree quinticSum quadraticSum
  ring

def leadTier (a w Y₀ c d h e : ℤ) :=
  2*(c+d*a+h*(w+1-Y₀)) + e*(a+Y₀-w)*(a+Y₀-w-1)
def midTier (a w Y₀ d h e : ℤ) := 2*h+4*e-d-3*e*(a+Y₀-w)

theorem tier_formula (r Y₀ n a w c d h e : ℤ) :
    quinticSum r (Y₀-r) (budgetPoly a c d h e (w-r) (a-(w-r)) (Y₀-r))
      (stepPoly d h e (a-(w-r)) (Y₀-r)) (28*e) n =
      leadTier a w Y₀ c d h e * μOne r (Y₀-r) n +
      midTier a w Y₀ d h e * μTwo r (Y₀-r) n + (7*e)*μThree r (Y₀-r) n := by
  rw [←splitTier]
  unfold budgetPoly stepPoly leadTier midTier
  congr 1 <;> ring

theorem evenTiers (n : ℤ) :
    μOne 0 (2*n) n + μOne 1 (2*n-1) n = 60*n*(n+1)^2*(n+2) ∧
    μTwo 0 (2*n) n + μTwo 1 (2*n-1) n = 12*n*(n+1)*(n+2)*(4*n^2+3*n-2) ∧
    μThree 0 (2*n) n + μThree 1 (2*n-1) n = 2*n*(n-1)*(n+1)*(n+2)*(8*n^2+8*n-3) := by
  unfold μOne μTwo μThree quinticSum quadraticSum
  refine ⟨?_,?_,?_⟩ <;> ring

theorem oddTiers (n : ℤ) :
    μOne 0 (2*n+1) (n+1) + μOne 1 (2*n) n = 30*(n+1)*(n+2)*(2*n^2+6*n+3) ∧
    μTwo 0 (2*n+1) (n+1) + μTwo 1 (2*n) n = 12*n*(n+1)*(n+2)*(4*n^2+13*n+8) ∧
    μThree 0 (2*n+1) (n+1) + μThree 1 (2*n) n = 2*n*(n+1)^2*(n+2)*(8*n^2+16*n-9) := by
  unfold μOne μTwo μThree quinticSum quadraticSum
  refine ⟨?_,?_,?_⟩ <;> ring

def binomialTotals (y : ℕ) : ℕ × ℕ × ℕ :=
  let n := y/2
  if y%2=0 then
    (60*n*(n+1)^2*(n+2),12*n*(n+1)*(n+2)*(4*n^2+3*n-2),
     2*n*(n-1)*(n+1)*(n+2)*(8*n^2+8*n-3))
  else
    (30*(n+1)*(n+2)*(2*n^2+6*n+3),12*n*(n+1)*(n+2)*(4*n^2+13*n+8),
     2*n*(n+1)^2*(n+2)*(8*n^2+16*n-9))

theorem binomialTotals_eq (y : ℕ) :
    μOne 0 y ((↑((y+1)/2:ℕ))) + μOne 1 ((y:ℤ)-1) (↑(y/2)) = ↑(binomialTotals y).1 ∧
    μTwo 0 y ((↑((y+1)/2:ℕ))) + μTwo 1 ((y:ℤ)-1) (↑(y/2)) = ↑(binomialTotals y).2.1 ∧
    μThree 0 y ((↑((y+1)/2:ℕ))) + μThree 1 ((y:ℤ)-1) (↑(y/2)) = ↑(binomialTotals y).2.2 := by
  unfold binomialTotals
  generalize hn : y/2=n
  by_cases he : y%2=0
  · rw [if_pos he,show (y+1)/2=n by omega,show (y:ℤ)=2*(n:ℤ) by omega]
    obtain ⟨h₁,h₂,h₃⟩ := evenTiers n
    rw [h₁,h₂,h₃]
    cases n with
    | zero => norm_num
    | succ n =>
      simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
        Nat.cast_sub (show 1≤n+1 by omega),
        Nat.cast_sub (show 2≤4*(n+1)^2+3*(n+1) by omega),
        Nat.cast_sub (show 3≤8*(n+1)^2+8*(n+1) by omega)]
      push_cast
      simp
  · rw [if_neg he,show (y+1)/2=n+1 by omega,show (y:ℤ)=2*(n:ℤ)+1 by omega,
      Int.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    obtain ⟨h₁,h₂,h₃⟩ := oddTiers n
    rw [h₁,h₂,h₃]
    cases n with
    | zero => norm_num
    | succ n =>
      simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
        Nat.cast_sub (show 9≤8*(n+1)^2+16*(n+1) by omega)]
      push_cast
      simp

def fastRows (a w y c d h e : ℕ) :=
  if y=0 then 0 else
  let x := a+y-w
  let (u,v,t) := binomialTotals y
  ((2*(c+d*a+h*(w+1))+e*x*x)*u + (2*h+4*e)*v + 7*e*t -
    ((2*h*y+e*x)*u + (d+3*e*x)*v))/360

theorem tier_sum (a w y c d h e : ℕ) :
    edgeMoment a w y c d h e 0 + edgeMoment a w y c d h e 1 =
    leadTier a w y c d h e * ↑(binomialTotals y).1 +
    midTier a w y d h e * ↑(binomialTotals y).2.1 + (7*(e:ℤ))*↑(binomialTotals y).2.2 := by
  obtain ⟨h₁,h₂,h₃⟩ := binomialTotals_eq y
  unfold edgeMoment
  dsimp only
  rw [tier_formula,tier_formula,←h₁,←h₂,←h₃]
  rw [Nat.sub_zero,Nat.add_sub_cancel,Nat.cast_zero,Nat.cast_one,sub_zero]
  ring

theorem packed_eq {a w : ℕ} (ha : w≤a) (y c d h e : ℕ) :
    fastRows a w y c d h e = sumByParity a w y c d h e := by
  unfold fastRows sumByParity
  rw [tier_sum]
  split
  · subst y
    norm_num [binomialTotals]
  · dsimp only
    have sub (x y : ℕ) : x-y=((x:ℤ)-y).toNat := by omega
    rw [sub]
    congr 2
    unfold leadTier midTier
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show w≤a+y by omega)]
    push_cast
    ring

theorem fastRows_eq (ha : 2*w ≤ a) (hw : 2*Y₀ ≤ w) (c d h e : ℕ) :
    fastRows a w Y₀ c d h e = sumRows a w Y₀ (item c d h e) := by
  rw [packed_eq (by omega : w≤a),sumByParity_eq ha hw]

end Aster71.Bevel
end
end
end BevelTotals
end

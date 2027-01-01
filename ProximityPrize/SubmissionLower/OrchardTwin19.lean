import ProximityPrize.SubmissionLower.LinearSmallFast19
import ProximityPrize.SubmissionLower.Grid01
import ProximityPrize.SubmissionLower.EntryPocket
import ProximityPrize.SubmissionLower.Multiplicity19
import ProximityPrize.SubmissionLower.BlossomExtract19
import ProximityPrize.SubmissionLower.BevelPoint
import ProximityPrize.SubmissionLower.OrchardSettle19
import ProximityPrize.SubmissionLower.ClusterStart19
import ProximityPrize.SubmissionLower.MidRoles18
set_option Elab.async false
set_option linter.all false
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
section PartP16MixSpan
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
structure FlexQuota where
 D:ℕ
 W:ℕ
 H:ℕ
 P:ℕ
 K:ℕ
 R:ℕ
 N:ℕ
 M:ℕ
namespace FlexQuota
/- Each admissible pair defines a lower set. For fixed i,b,c,d we can
   use a single pair for the whole a-row. Thus all reductions and earlier
   layers stay in that same lower set, and the outer induction is shared. -/
abbrev Shelf18:=ℕ×ℕ
def supports(T:FlexQuota):List Shelf18:=
 if T.W=95 then [(43,47),(41,49),(39,51),(37,56)] else [(40,43),(38,45),(36,47),(34,50)]
def choices(T:FlexQuota)(i c d:ℕ):=
 T.supports.filter fun z=>decide (i+c+d≤z.1∧2*i+c+2*d≤z.2)
theorem choices_ok{T:FlexQuota}{q:Shelf18}:
  q∈T.choices i c d↔q∈T.supports∧i+c+d≤q.1∧2*i+c+2*d≤q.2:=by
 simp only[choices,List.mem_filter,decide_eq_true_eq]
def bestRow(v:Shelf18→ℕ):List Shelf18→ Shelf18
 | []=>(0,0)
 | z :: zs=>
  let y:=bestRow v zs
  if zs=[]∨v z≤v y then z else y
theorem bestRow_mem(v:Shelf18→ℕ)(zs:List Shelf18)(hn:zs≠[]):
  bestRow v zs∈zs:=by
 induction zs with
 | nil=>exact(hn rfl).elim
 | cons z zs ih=>
  rw[bestRow]
  split
  · exact List.mem_cons_self
  · rename_i h
    exact List.mem_cons_of_mem _ (ih (fun he=>h (Or.inl he)))
def count(T:FlexQuota)(i b c d:ℕ):=
 min (T.D+1-(i+b+c+d)) (T.K+1-2*(i+b+c+d))
def slab(T:FlexQuota)(i b c d:ℕ)(q:Shelf18):Line:=
 lane (T.W-4*i) (min T.H (q.2/2)-i) (min T.P q.1-i) (min T.R q.2-2*i) b c d
def rowcost(T:FlexQuota)(i b c d:ℕ)(q:Shelf18):=
 (T.slab i b c d q).sum T.M (T.K-2*i-2*(b+c+d)) (T.count i b c d) i
def pick(T:FlexQuota)(i b c d:ℕ):=
 bestRow (T.rowcost i b c d) (T.choices i c d)
def Ok(T:FlexQuota)(i a b c d:ℕ):=
 i≤T.N∧i+a+b+c+d≤T.D∧4*i+b+2*c+3*d≤T.W∧i+d≤T.H ∧
 i+c+d≤T.P∧2*i+c+2*d≤T.R∧2*i+a+b+c+d+(b+c+d)≤T.K∧T.choices i c d≠[]
def price(T:FlexQuota)(i a b c d:ℕ):=
 let q:=T.pick i b c d
 due i T.M (T.W-4*i) (min T.H (q.2/2)-i) (min T.P q.1-i) (min T.R q.2-2*i) (T.K-2*i) a b c d
theorem earlier18{S:Submodule k (Stream k)}{T:FlexQuota}{q:Shelf18}
  (ok:T.Ok i a b c d)(hq:q∈T.choices i c d)
  (ih:∀j,j< i→ ∀{a b c d h},T.Ok j a b c d→atom α j h a b c d∈S)
  {x:Stream k}(ht:Pack α (i+a+b+c+d) (i+(T.K-2*i)-(a+b+c+d)) (4*i+(T.W-4*i))
    (i+(min T.H (q.2/2)-i)) (i+(min T.P q.1-i)) (2*i+(min T.R q.2-2*i)) i x):x∈S:=by
 obtain⟨h₁,h₂,h₃⟩:=choices_ok.mp hq
 induction ht with
 | zero=>exact S.zero_mem
 | add _ _ h₁ h₂=>exact S.add_mem h₁ h₂
 | sub _ _ h₁ h₂=>exact S.sub_mem h₁ h₂
 | base j h a' b' c' d' _ _ _ _ _ _ hj=>
  apply ih j hj
  unfold Ok at *
  refine⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  exact List.ne_nil_of_mem (choices_ok.mpr ⟨h₁,by omega,by omega⟩)
variable{S:Submodule k (Stream k)}{T:FlexQuota}
theorem reduce(kill:∀x:Stream k,(∀y,lineX α^T.M∣x y)→x∈S)
  (paid:∀i h a b c d,T.Ok i a b c d→h<T.price i a b c d→atom α i h a b c d∈S)
  (ok:T.Ok i a b c d):atom α i h a b c d∈S:=by
 induction i using Nat.strong_induction_on generalizing h a b c d with
 | ind i ih=>
  suffices ∀u v h a b c d,T.Ok i a b c d→T.W-(b+2*c+3*d)<u→T.R-(c+2*d)<v →
    atom α i h a b c d∈S from this (T.W+1) (T.R+1) _ _ _ _ _ ok (by omega) (by omega)
  clear ok h a b c d
  intro u
  induction u with
  | zero=>intros;omega
  | succ u hu=>
   intro v
   induction v with
   | zero=>intros;omega
   | succ v hv=>
    intro h a b c d ht he hf
    by_cases hh:h<T.price i a b c d
    · exact paid _ _ _ _ _ _ ht hh
    have h₀:T.Ok i a b c d:=ht
    let pt:=T.pick i b c d
    have sel:pt∈T.choices i c d:=bestRow_mem _ _ ht.2.2.2.2.2.2.2
    obtain⟨hs₁,hs₂,hs₃⟩:=choices_ok.mp sel
    unfold Ok at ht
    change ¬h<due i T.M (T.W-4*i) (min T.H (pt.2/2)-i)
     (min T.P pt.1-i) (min T.R pt.2-2*i) (T.K-2*i) a b c d at hh
    refine exchange (by omega) (by omega) (by omega) (by omega) (by omega) (le_of_not_gt hh)
     kill (fun _ hx=>earlier18 h₀ sel ih hx) ?_
    intro h' a' b' c' d' hd hw hw' hr h₁ h₂ h₃ h₄
    have ht':T.Ok i a' b' c' d':=by
     unfold Ok
     refine⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
     exact List.ne_nil_of_mem (choices_ok.mpr ⟨hs₁,by omega,by omega⟩)
    by_cases hm:b+2*c+3*d=b'+2*c'+3*d'
    · exact hv _ _ _ _ _ ht' (by omega) (by omega)
    exact hu (T.R+1) _ _ _ _ _ ht' (by omega) (by omega)
end FlexQuota
end Aster71.Contact.Mix
end
end PartP16MixSpan
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
section PartP16MixRows
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G : Form k} {α β : k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace FlexQuota
variable {T : FlexQuota} {x : Shape}

instance (T : FlexQuota) (i a b c d : ℕ) : Decidable (T.Ok i a b c d) := by
  unfold Ok
  infer_instance

def tiles (T : FlexQuota) (i : ℕ) := (entries (T.D-i) (T.W-4*i) (T.H-i)).filter
  (fun x => T.Ok i (x 0) (x 1) (x 2) (x 3))

theorem tile : x ∈ T.tiles i ↔ T.Ok i (x 0) (x 1) (x 2) (x 3) := by
  rw [tiles,mem_filter,entry,deg_eq,ord_eq]
  unfold Ok
  by_cases hx : T.choices i (x 2) (x 3) = [] <;> simp only [ne_eq,hx,not_true_eq_false,not_false_eq_true,and_false,false_and,and_true] <;> omega

def charge (T : FlexQuota) (i : ℕ) (x : Shape) := T.price i (x 0) (x 1) (x 2) (x 3)
def bill (T : FlexQuota) (i : ℕ) := ∑ x ∈ T.tiles i,T.charge i x
def ceiling (T : FlexQuota) (i : ℕ) := T.M*178295-i*132145
def size (T : FlexQuota) (i : ℕ) := ∑ x ∈ T.tiles i,(T.ceiling i-132145*x.degree)

def clipped (T : FlexQuota) (i : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (b c d : ℕ) :=
  if T.Ok i 0 b c d then f b c d else 0

theorem form (T : FlexQuota) (i : ℕ) (F : Shape → ℕ) (f : ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ b c d,T.Ok i 0 b c d →
      f b c d = ∑ a ∈ range (T.count i b c d), F (vec a b c d)) :
    rows (T.W-4*i) (T.H-i) (T.clipped i f) = ∑ x ∈ T.tiles i,F x := by
  rw [tiles,sum_filter]
  refine rows_eq fun b c d _ _ => ?_
  have eq (a : ℕ) : T.Ok i (vec a b c d 0) (vec a b c d 1) (vec a b c d 2) (vec a b c d 3) ↔
      T.Ok i 0 b c d ∧ a < T.count i b c d := by
    change T.Ok i a b c d ↔ _
    unfold Ok count
    by_cases hx : T.choices i c d = [] <;> simp only [ne_eq,hx,not_true_eq_false,not_false_eq_true,and_false,false_and,and_true] <;> omega
  by_cases h : T.Ok i 0 b c d
  · rw [clipped,if_pos h,hs _ _ _ h]
    have hn : T.count i b c d ≤ (T.D-i)+1-(b+c+d) := by unfold count; omega
    refine Eq.trans ?_ (sum_subset (range_mono hn) ?_)
    · refine sum_congr rfl fun a ha => ?_
      rw [if_pos ((eq a).mpr ⟨h,mem_range.mp ha⟩)]
    intro a ha he
    rw [if_neg (fun hx => he (mem_range.mpr ((eq a).mp hx).2))]
  rw [clipped,if_neg h]
  exact (sum_eq_zero fun a _ => if_neg (fun hx => h ((eq a).mp hx).1)).symm

def area (T : FlexQuota) (i b c d : ℕ) :=
  ramp (T.ceiling i-(b+c+d)*132145) 132145 (T.count i b c d)
def cost (T : FlexQuota) (i b c d : ℕ) :=
  T.rowcost i b c d (T.pick i b c d)

theorem area_eq (T : FlexQuota) (i : ℕ) :
    rows (T.W-4*i) (T.H-i) (T.clipped i (T.area i)) = T.size i := by
  refine T.form i _ _ ?_
  intro b c d hw
  rw [area,ramp_eq (by decide)]
  refine sum_congr rfl fun a _ => ?_
  rw [deg_eq,←Nat.sub_add_eq]
  change T.ceiling i-((b+c+d)*132145+a*132145)=T.ceiling i-132145*(a+b+c+d)
  rw [show (b+c+d)*132145+a*132145=132145*(a+b+c+d) by ring]

theorem cost_eq (T : FlexQuota) (i : ℕ) :
    rows (T.W-4*i) (T.H-i) (T.clipped i (T.cost i)) = T.bill i := by
  refine T.form i _ _ ?_
  intro b c d hw
  change (T.slab i b c d (T.pick i b c d)).sum T.M (T.K-2*i-2*(b+c+d)) (T.count i b c d) i = _
  exact Line.sum_eq _ _ _ (by unfold count; omega)

def subrow (T : FlexQuota) (i : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ T.H-i then
    loop (fun c => loop (fun b => T.clipped i f b c d) (T.W-4*i-3*d-2*c+1))
      ((T.W-4*i-3*d)/2+1) else 0
end FlexQuota

end Aster71.Contact.Mix
end
end PartP16MixRows
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
section PartP16MixModel
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G : Form k} {α β : k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace FlexQuota
variable {T : FlexQuota} {x : Shape}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)

abbrev Output (α : k) (m : ℕ) := Form k → Image α m
def record (α : k) (m : ℕ) : Stream k →ₗ[k] Output α m :=
  LinearMap.pi fun y => (project α m).comp (LinearMap.proj y)
def stamp (α : k) (m i : ℕ) : Form k →ₗ[k] Output α m :=
  LinearMap.pi fun y => (project α m).comp (LinearMap.mulLeft k (peak α y^i))

def keys (T : FlexQuota) := (range (T.N+1)).sigma fun i =>
  (T.tiles i).sigma fun x => range (T.charge i x)
theorem keys_card (T : FlexQuota) : T.keys.card = ∑ i ∈ range (T.N+1), T.bill i := by
  simp [keys,card_sigma,bill]

def col (α : k) (T : FlexQuota) (j : ↥T.keys) :=
  let x := j.val.2.1
  record α T.M (atom α j.val.1 j.val.2.2 (x 0) (x 1) (x 2) (x 3))

def pool (α : k) (T : FlexQuota) : Submodule k (Output α T.M) :=
  Submodule.span k (Set.range (col α T))

instance finite_pool : Module.Finite k (pool α T) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem bound (α : k) (T : FlexQuota) :
    finrank k (pool α T) ≤ ∑ i ∈ range (T.N+1),T.bill i := by
  rw [pool,←keys_card,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem raw_tile (α : k) (h : ℕ) (ht : T.Ok i a b c d) :
    stamp α T.M i ((unitJet α).raw h a b c d) ∈ pool α T := by
  let S := (pool α T).comap (record α T.M)
  have kill (x : Stream k) (hx : ∀ y, lineX α^T.M ∣ x y) : x ∈ S := by
    change record α T.M x ∈ pool α T
    have hz : record α T.M x = 0 := by
      ext1 y
      exact project_zero.mpr (hx y)
    rw [hz]
    exact Submodule.zero_mem _
  have paid (j h a b c d : ℕ) (ok : T.Ok j a b c d) (hh : h < T.price j a b c d) :
      atom α j h a b c d ∈ S := by
    have hm : (⟨j,⟨vec a b c d,h⟩⟩ : Σ _ : ℕ, Σ _ : Shape, ℕ) ∈ T.keys :=
      mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ok.1),
        mem_sigma.mpr ⟨tile.mpr ok,mem_range.mpr hh⟩⟩
    change record α T.M (atom α j h a b c d) ∈ Submodule.span k (Set.range (col α T))
    exact Submodule.subset_span (Set.mem_range.mpr ⟨⟨_,hm⟩,rfl⟩)
  exact reduce (h:=h) kill paid ht

theorem raw_times (α : k) (h : ℕ) (ht : T.Ok i a b c d) (P : Polynomial k) :
    stamp α T.M i (cc P*(unitJet α).raw h a b c d) ∈ pool α T := by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←inner_smul,map_smul]
    exact Submodule.smul_mem _ _ (raw_tile α h ht)
  | add P Q ih ih' =>
    rw [map_add,add_mul,map_add]
    exact Submodule.add_mem _ (ih h) (ih' h)
  | monomial j x ih =>
    rw [pow_succ,←mul_assoc,map_mul cc]
    have he (Q : Form k) : Q*cc Polynomial.X*(unitJet α).raw h a b c d =
        Q*(unitJet α).raw (h+1) a b c d + α • (Q*(unitJet α).raw h a b c d) := by
      rw [raw_succ,inner_smul,lineX,localX,map_sub]
      ring
    rw [he,map_add,map_smul]
    exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))

theorem shifted_times (α β : k) (ht : T.Ok i a b c d) (P : Polynomial k) :
    stamp α T.M i (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      pool α T := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun j hj => ?_
  have h₀ : j ≤ a := Nat.le_of_lt_succ (mem_range.mp hj)
  have h₁ : T.Ok i j b c d := by
    have hc₁ := ht.2.2.2.2.2.2.2
    unfold Ok at *
    refine ⟨?_,?_,?_,?_,?_,?_,?_,hc₁⟩ <;> omega
  have he := raw_times α 0 h₁ (P*Polynomial.C β^(a-j)*(a.choose j:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at he
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at he
  convert he using 2
  ring

theorem mono_tile (α β : k) (hx : x ∈ T.tiles i) (P : Polynomial k) :
    stamp α T.M i (tube α β (monomial x P)) ∈ pool α T := by
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
  have ht := shifted_times α β (tile.mp hx) (P*2^(x 2)*6^(x 3))
  rw [map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
  change stamp α T.M i (cc P * (cc (Polynomial.C β)+lead α)^(x 0) * xx 0^(x 1) *
    (-2*xx 1)^(x 2)*(6*xx 2)^(x 3)) ∈ _
  rw [show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
  convert ht using 2
  ring

def tranche (k : Type) [Field k] (T : FlexQuota) (i : ℕ) :=
  seriesSpace k (T.tiles i) (fun x => T.ceiling i-132145*x.degree)

instance finite_tranche : Module.Finite k (tranche k T i) := space_finite

theorem collect_physical :
    tranche k T i ≤ physical k (T.D-i) (T.W-4*i) (T.H-i) 132145 (T.ceiling i) := by
  intro F hF
  apply series_mem.mpr
  intro x hx
  obtain ⟨ha,hb⟩ := series_mem.mp hF x hx
  exact ⟨(mem_filter.mp ha).1,hb⟩

theorem collected (α β : k) (hF : F ∈ tranche k T i) :
    stamp α T.M i (tube α β F) ∈ pool α T := by
  rw [F.as_sum,map_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => mono_tile α β (series_mem.mp hF x hx).1 _
end FlexQuota

end Aster71.Contact.Mix
end
end PartP16MixModel
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15400
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.LinearFlex19
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71 Mix Mix.FlexQuota
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def base:FlexQuota:=⟨213,95,28,43,268,56,0,158⟩
def side(m:ℕ):FlexQuota:=⟨212,90,25,40,266,50,0,m⟩
def layer(k:Type)[Field k](T:FlexQuota)(D YB:ℕ):=
 seriesSpace k (T.tiles 0) (fun x=>YB-D*x.degree)
def spanSize(T:FlexQuota)(D YB:ℕ):=
 ∑x∈T.tiles 0,(YB-D*x.degree)
def valueAt(T:FlexQuota)(D YB b c d:ℕ):=
 ramp (YB-(b+c+d)*D) D (T.count 0 b c d)
variable{T:FlexQuota}{D YB:ℕ}
instance finite_layer:Module.Finite k (layer k T D YB):=space_finite
theorem dim_layer(k:Type)[Field k](T:FlexQuota)(D YB:ℕ):
  finrank k (layer k T D YB)=spanSize T D YB:=
 series_dim ..
theorem layer_physical:
  layer k T D YB≤physical k T.D T.W T.H D YB:=by
 intro F hF
 apply series_mem.mpr
 intro x hx
 obtain⟨ha,hb⟩:=series_mem.mp hF x hx
 exact⟨(mem_filter.mp ha).1,hb⟩
theorem value_eq(T:FlexQuota)(D YB:ℕ)(hD:0<D):
  rows T.W T.H (T.clipped 0 (valueAt T D YB))=spanSize T D YB:=by
 refine T.form 0 _ _ ?_
 intro b c d hw
 rw[valueAt,ramp_eq hD]
 refine sum_congr rfl fun a _=> ?_
 rw[deg_eq,←Nat.sub_add_eq]
 change YB-((b+c+d)*D+a*D)=YB-D*(a+b+c+d)
 rw[show(b+c+d)*D+a*D=D*(a+b+c+d) by ring]
theorem single_bound(α:k)(T:FlexQuota)(h:T.N=0):
  finrank k (FlexQuota.pool α T)≤T.bill 0:=by
 simpa only[h,Nat.zero_add,Finset.sum_range_one] using FlexQuota.bound α T
theorem supports_base:
  base.Ok 0 a b c d↔a+b+c+d≤213∧b+2*c+3*d≤95 ∧
   a+2*(b+c+d)≤268∧base.choices 0 c d≠[]:=by
 have hp (h:base.choices 0 c d≠[]):d≤28∧c+d≤43∧c+2*d≤56:=by
  obtain⟨x,hx⟩:=List.exists_mem_of_ne_nil _ h
  obtain⟨hs,h₁,h₂⟩:=choices_ok.mp hx
  simp only[base,supports,if_true,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl<;>dsimp only at *<;>omega
 constructor
 · intro h
   change 0≤0∧0+a+b+c+d≤213∧4*0+b+2*c+3*d≤95∧0+d≤28 ∧
    0+c+d≤43∧2*0+c+2*d≤56∧2*0+a+b+c+d+(b+c+d)≤268∧_ at h
   exact⟨by omega,by omega,by omega,h.2.2.2.2.2.2.2⟩
 · rintro ⟨h₁,h₂,h₃,h₄⟩
   have:=hp h₄
   change 0≤0∧0+a+b+c+d≤213∧4*0+b+2*c+3*d≤95∧0+d≤28 ∧
    0+c+d≤43∧2*0+c+2*d≤56∧2*0+a+b+c+d+(b+c+d)≤268∧_
   exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,h₄⟩
theorem supports_side(m:ℕ):
  (side m).Ok 0 a b c d↔a+b+c+d≤212∧b+2*c+3*d≤90 ∧
   a+2*(b+c+d)≤266∧(side 158).choices 0 c d≠[]:=by
 have hp (h:(side 158).choices 0 c d≠[]):d≤25∧c+d≤40∧c+2*d≤50:=by
  obtain⟨x,hx⟩:=List.exists_mem_of_ne_nil _ h
  obtain⟨hs,h₁,h₂⟩:=choices_ok.mp hx
  simp only[side,supports,show ¬(90:ℕ)=95 by decide,if_false,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl<;>dsimp only at *<;>omega
 constructor
 · intro h
   change 0≤0∧0+a+b+c+d≤212∧4*0+b+2*c+3*d≤90∧0+d≤25 ∧
    0+c+d≤40∧2*0+c+2*d≤50∧2*0+a+b+c+d+(b+c+d)≤266∧_ at h
   exact⟨by omega,by omega,by omega,h.2.2.2.2.2.2.2⟩
 · rintro ⟨h₁,h₂,h₃,h₄⟩
   have:=hp h₄
   change 0≤0∧0+a+b+c+d≤212∧4*0+b+2*c+3*d≤90∧0+d≤25 ∧
    0+c+d≤40∧2*0+c+2*d≤50∧2*0+a+b+c+d+(b+c+d)≤266∧_
   exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,h₄⟩
variable{M:Type} [AddCommGroup M][Module k M]
variable{V:Submodule k M}{R:Form k →ₗ[k] M}
theorem raw_reduce(hn:T.N=0)
  (kill:∀x,lineX α^T.M∣x→R x=0)
  (paid:∀h a b c d,T.Ok 0 a b c d→h<T.price 0 a b c d →
    R ((unitJet α).raw h a b c d)∈V)
  (ht:T.Ok 0 a b c d):
  R ((unitJet α).raw h a b c d)∈V:=by
 let W:=V.comap (R.comp (LinearMap.proj (0:Form k):Mix.Stream k →ₗ[k] Form k))
 have hk (x:Mix.Stream k) (hx:∀y,lineX α^T.M∣x y):x∈W:=by
  change R (x 0)∈V
  rw[kill _ (hx _)]
  exact Submodule.zero_mem _
 have hp (j h a b c d:ℕ) (hy:T.Ok j a b c d) (hh:h<T.price j a b c d):
   atom α j h a b c d∈W:=by
  have h₀:j=0:=by have:=hy.1;omega
  subst j
  change R (peak α 0^0*(unitJet α).raw h a b c d)∈V
  rw[pow_zero,one_mul]
  exact paid _ _ _ _ _ hy hh
 have top:=FlexQuota.reduce (h:=h) hk hp ht
 change R (peak α 0^0*(unitJet α).raw h a b c d)∈V at top
 rwa[pow_zero,one_mul] at top
variable(hr:∀h a b c d,T.Ok 0 a b c d→R ((unitJet α).raw h a b c d)∈V)
include hr
theorem raw_times(h:ℕ)(ht:T.Ok 0 a b c d)(P:Polynomial k):
  R (cc P*(unitJet α).raw h a b c d)∈V:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←inner_smul,map_smul]
  exact Submodule.smul_mem _ _ (hr _ _ _ _ _ ht)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial j x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:Form k):Q*cc Polynomial.X*(unitJet α).raw h a b c d =
    Q*(unitJet α).raw (h+1) a b c d+α•(Q*(unitJet α).raw h a b c d):=by
   rw[raw_succ,inner_smul,lineX,localX,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem shifted_times(β:k)(ht:T.Ok 0 a b c d)(P:Polynomial k):
  R (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   V:=by
 rw[add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun j hj=> ?_
 have h₀:j≤a:=Nat.le_of_lt_succ (mem_range.mp hj)
 have h₁:T.Ok 0 j b c d:=by
  have hc₁:=ht.2.2.2.2.2.2.2
  unfold Ok at *
  refine⟨?_,?_,?_,?_,?_,?_,?_,hc₁⟩<;>omega
 have he:=raw_times hr 0 h₁ (P*Polynomial.C β^(a-j)*(a.choose j:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at he
 simp only[unitJet,Jet.raw,pow_zero,one_mul] at he
 convert he using 2
 ring
theorem mono_tile(β:k){x:Shape}(hx:x∈T.tiles 0)(P:Polynomial k):
  R (tube α β (monomial x P))∈V:=by
 rw[mono_eq]
 simp only[map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
 have ht:=shifted_times hr β (tile.mp hx) (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change R (cc P*(cc (Polynomial.C β)+lead α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
theorem capture(β:k)(hF:F∈layer k T D YB)(P:Polynomial k):
  R (cc P*tube α β F)∈V:=by
 rw[F.as_sum,map_sum,mul_sum,map_sum]
 refine Submodule.sum_mem _ fun x hx=> ?_
 rw[←tube_C (α:=α) (β:=β) P,←map_mul,MvPolynomial.C_mul_monomial]
 exact mono_tile hr β (series_mem.mp hF x hx).1 _
end Aster71.Contact.LinearFlex19
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15400
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.LinearFlex19
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71 Mix Mix.FlexQuota
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
/-- Exponents of t and the four independent coordinates after expanding U. -/
structure Exp where
 H:ℕ
 B:ℕ
 C:ℕ
 D:ℕ
 F:ℕ
 deriving DecidableEq
def Exp.eval(α:k)(v:Exp):Form k:=
 lineX α^v.H*xx 0^v.B*xx 1^v.C*xx 2^v.D*xx 3^v.F
abbrev Bag:=List (Exp×ℤ)
def weigh(α:k):Bag→Form k
 | []=>0
 | (v,r)::us=>(r:Form k)*v.eval α+weigh α us
def bump(v:Exp)(r:ℤ):Bag→Bag
 | []=>if r=0 then [] else [(v,r)]
 | (w,c)::us=>
  if v=w then
   if r+c=0 then us else (w,r+c)::us
  else (w,c)::bump v r us
theorem weigh_bump(α:k)(v:Exp)(r:ℤ)(us:Bag):
  weigh α (bump v r us)=(r:Form k)*v.eval α+weigh α us:=by
 induction us with
 | nil=>
  rw[bump]
  split
  · subst r;simp
  · rfl
 | cons w us ih=>
  obtain⟨w,c⟩:=w
  rw[bump]
  split
  · subst w
    split
    · rename_i h
      have h':(r:Form k)+(c:Form k)=0:=by rw[←Int.cast_add,h,Int.cast_zero]
      rw[weigh,←add_assoc,←add_mul,h',zero_mul,zero_add]
    · rw[weigh,weigh,Int.cast_add];ring
  · rw[weigh,weigh,ih];ring
def Exp.one(x:Exp):Exp:={ x with H:=x.H+1,B:=x.B+1 }
def Exp.two(x:Exp):Exp:={ x with H:=x.H+2,C:=x.C+1 }
def Exp.three(x:Exp):Exp:={ x with H:=x.H+3,D:=x.D+1 }
def Exp.four(x:Exp):Exp:={ x with H:=x.H+4,F:=x.F+1 }
def scatter(m:ℕ)(r:ℤ):ℕ→Exp→Bag→Bag
 | 0,v,u=>if m≤v.H then u else bump v r u
 | a+1,v,u=>if m≤v.H+a+1 then u else
   scatter m r a v.four (scatter m r a v.three
    (scatter m r a v.two (scatter m r a v.one u)))
theorem scatter_drop(α:k)(v:Exp)(r:ℤ)(us:Bag)(hv:m≤v.H+a):
  lineX α^m∣weigh α us-(weigh α us+(r:Form k)*lead α^a*v.eval α):=by
 rw[sub_add_eq_sub_sub,sub_self,zero_sub]
 rw[show -((r:Form k)*lead α^a*v.eval α)=(-1)*((r:Form k)*lead α^a*v.eval α) by ring]
 refine dvd_mul_of_dvd_right ?_ _
 refine(pow_dvd_pow _ hv).trans ?_
 rw[pow_add]
 have hv':lineX α^v.H∣v.eval α:=by
  unfold Exp.eval
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
   (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _
 rw[mul_comm _ (v.eval α)]
 exact mul_dvd_mul hv' (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (contact α).first _) _)
theorem scatter_dvd(α:k)(m:ℕ)(r:ℤ)(a:ℕ)(v:Exp)(us:Bag):
  lineX α^m∣weigh α (scatter m r a v us) -
   (weigh α us+(r:Form k)*lead α^a*v.eval α):=by
 induction a generalizing v us with
 | zero=>
  rw[scatter]
  split
  · exact scatter_drop _ _ _ _ (by omega)
  · rw[weigh_bump,pow_zero,mul_one,add_comm,sub_self]
    exact dvd_zero _
 | succ a ih=>
  rw[scatter]
  split
  · exact scatter_drop _ _ _ _ (by omega)
  let u:=scatter m r a v.one us
  let v':=scatter m r a v.two u
  let w:=scatter m r a v.three v'
  have h:=dvd_add (dvd_add (ih v.one us) (ih v.two u))
   (dvd_add (ih v.three v') (ih v.four w))
  have e:lead α*v.eval α=v.one.eval α+v.two.eval α +
    v.three.eval α+v.four.eval α:=by
   simp only[lead,Exp.one,Exp.two,Exp.three,Exp.four,Exp.eval,pow_add]
   ring
  rw[pow_succ,←mul_assoc (r:Form k) (lead α^a) (lead α),mul_assoc _ (lead α),e]
  convert h using 1
  dsimp only[u,v',w]
  ring
end Aster71.Contact.LinearFlex19
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15400
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.LinearFlex19
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71 Mix Mix.FlexQuota
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
structure Piece where
 n:ℤ
 h:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 d:ℕ
structure Rule where
 ell:ℕ
 z:ℕ
 q:ℕ
 i:ℕ
 j:ℕ
 k:ℕ
 w:ℕ
 e:ℕ
 p:ℕ
 r:ℕ
 deriving DecidableEq
def Rule.degree(u:Rule):=1+(u.q)+u.i+u.j+u.k
def Rule.weight(u:Rule):=u.i+2*u.j+3*u.k+u.w
def Rule.order(u:Rule):=4-u.z+u.q+u.ell
def castPack(α:k)(p:Piece):Stream k:=
 (p.n:Stream k)*atom α 0 p.h p.a p.b p.c p.d
def pieces(α:k):List Piece→ Stream k
 | []=>0
 | t :: ts=>castPack α t+pieces α ts
def good(u:Rule)(v:Piece):Prop:=
 v.a+v.b+v.c+v.d≤u.degree∧v.b+2*v.c+3*v.d≤u.weight ∧
  v.d≤u.k+u.e∧v.c+v.d≤u.j+u.k+u.p∧v.c+2*v.d≤u.j+2*u.k+u.r
instance (u:Rule) (v:Piece):Decidable (good u v):=by unfold good;infer_instance
def assemble(m:ℕ):List Piece→Bag
 | []=>[]
 | t::ts=>scatter m (t.n*(-1)^t.c) t.a ⟨t.h,t.b,t.c,t.d,0⟩ (assemble m ts)
theorem pieces_dvd(α:k)(y:Form k)(m:ℕ)(ts:List Piece):
  lineX α^m∣weigh α (assemble m ts)-pieces α ts y:=by
 induction ts with
 | nil=>
  rw[assemble,weigh,pieces,Pi.zero_apply,sub_self]
  exact dvd_zero _
 | cons t ts ih=>
  have h:=dvd_add (scatter_dvd α m (t.n*(-1)^t.c) t.a ⟨t.h,t.b,t.c,t.d,0⟩ (assemble m ts)) ih
  rw[assemble,pieces,Pi.add_apply,castPack,Pi.mul_apply,Pi.intCast_apply]
  convert h using 1
  simp only[atom,unitJet,Jet.raw,Exp.eval,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,pow_zero,one_mul,mul_one]
  ring
theorem intPack{g:ℕ}{x:Stream k}(hx:Pack α q g w l p r n x)(i:ℤ):
  Pack α q g w l p r n ((i:Stream k)*x):=by
 have pos (j:ℕ):Pack α q g w l p r n ((j:Stream k)*x):=by
  induction j with
  | zero=>rw[Nat.cast_zero,zero_mul];exact .zero
  | succ j ih=>rw[Nat.cast_succ,add_mul,one_mul];exact .add ih hx
 cases i with
 | ofNat j=>change Pack α q g w l p r n (((j:ℤ):Stream k)*x);rw[Int.cast_natCast];exact pos j
 | negSucc j=>
  have h:=Pack.sub Pack.zero (pos (j+1))
  rw[Int.cast_negSucc];convert h using 1;ring
theorem packed_pieces(α:k)(u:Rule)(ts:List Piece)(h:∀t∈ts,good u t):
  Pack α u.degree u.degree u.weight (u.k+u.e) (u.j+u.k+u.p) (u.j+2*u.k+u.r) 1 (pieces α ts):=by
 induction ts with
 | nil=>exact .zero
 | cons v ts ih=>
  refine .add (intPack ?_ v.n) (ih (fun t ht=>h t (List.mem_cons_of_mem _ ht)))
  obtain⟨a,b,c,d,e⟩:=h v (List.mem_cons_self)
  exact .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) (by decide)
def cleared(u:Rule)(ts:List Piece):=
 scatter u.order (-1*(-1)^u.j) (u.q) ⟨4-u.z,u.i,u.j,u.k,1⟩ (assemble u.order ts)
def Witness(α:k)(u:Rule):Prop:=
 ∃x:Stream k,(∀y:Form k,lineX α^u.order∣x (lineX α^5*y)) ∧
  Pack α u.degree u.degree u.weight (u.k+u.e) (u.j+u.k+u.p) (u.j+2*u.k+u.r) 1
   (atom α 1 (4-u.z) (u.q) u.i u.j u.k-x)
theorem witness_of(α:k)(u:Rule)(ts:List Piece)(hz:u.z≤4)(he:u.ell≤6)
  (hg:∀t∈ts,good u t)(hc:cleared u ts=[]):Witness α u:=by
 refine⟨atom α 1 (4-u.z) (u.q) u.i u.j u.k-pieces α ts,?_,?_⟩
 · intro y
   let yt:=lineX α^5*y
   have hd:=scatter_dvd α u.order (-1*(-1)^u.j) (u.q) ⟨4-u.z,u.i,u.j,u.k,1⟩ (assemble u.order ts)
   unfold cleared at hc
   rw[hc,weigh] at hd
   have hp:=pieces_dvd α yt u.order ts
   have ht:lineX α^u.order∣lineX α^6*y*(unitJet α).raw (4-u.z) (u.q) u.i u.j u.k:=by
    refine(pow_dvd_pow _ (show u.order≤6+((4-u.z)+(u.q)) by unfold Rule.order;omega)).trans ?_
    rw[pow_add,pow_add]
    have hr:lineX α^(4-u.z)*lineX α^(u.q) ∣
      (unitJet α).raw (4-u.z) (u.q) u.i u.j u.k:=
     dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd (contact α).first _)) _) _) _
    exact mul_dvd_mul (dvd_mul_right _ _) hr
   change lineX α^u.order∣ _-pieces α ts yt
   convert dvd_add (dvd_add hd hp) ht using 1
   simp only[yt,Exp.eval,atom,peak,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,pow_one]
   unfold Jet.raw unitJet
   ring
 · rw[sub_sub_cancel]
   exact packed_pieces α u ts hg
end Aster71.Contact.LinearFlex19
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 15400
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.LinearFlex19
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71 Mix Mix.FlexQuota
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def rule0:Rule:=⟨0,4,0,0,0,0,0,0,0,0⟩
def rhs0:List Piece:=[]
theorem witness0(α:k):Witness α rule0:=
 witness_of α rule0 rhs0 Dp Dp Kq Kq
def rule1:Rule:=⟨2,3,3,0,0,0,5,1,2,3⟩
def rhs1:List Piece:=[⟨1,2,0,3,1,0⟩,⟨-1,1,0,4,0,0⟩,⟨-3,2,1,1,2,0⟩,⟨3,1,1,2,1,0⟩,⟨1,0,1,3,0,0⟩,⟨3,2,2,0,1,1⟩,⟨-3,1,2,1,0,1⟩,⟨-3,0,2,1,1,0⟩,⟨2,0,3,0,0,1⟩]
theorem witness1(α:k):Witness α rule1:=
 witness_of α rule1 rhs1 Dp Dp Kq Kq
def rule2:Rule:=⟨3,3,3,1,1,0,5,2,2,4⟩
def rhs2:List Piece:=[⟨1,2,0,4,2,0⟩,⟨-3,2,0,5,0,1⟩,⟨-1,1,0,5,1,0⟩,⟨-3,2,1,2,3,0⟩,⟨8,2,1,3,1,1⟩,⟨3,1,1,3,2,0⟩,⟨6,1,1,4,0,1⟩,⟨1,0,1,4,1,0⟩,⟨1,2,2,1,2,1⟩,⟨-4,2,2,2,0,2⟩,⟨-16,1,2,2,1,1⟩,⟨-3,0,2,2,2,0⟩,⟨-3,0,2,3,0,1⟩,⟨2,1,3,0,2,1⟩,⟨5,1,3,1,0,2⟩,⟨7,0,3,1,1,1⟩,⟨-1,0,4,0,0,2⟩]
theorem witness2(α:k):Witness α rule2:=
 witness_of α rule2 rhs2 Dp Dp Kq Kq
def rule3:Rule:=⟨3,3,3,0,3,0,5,3,3,6⟩
def rhs3:List Piece:=[⟨1,2,0,3,4,0⟩,⟨-1,2,0,4,2,1⟩,⟨-1,1,0,4,3,0⟩,⟨-3,2,1,1,5,0⟩,⟨2,2,1,2,3,1⟩,⟨3,1,1,2,4,0⟩,⟨1,2,1,3,1,2⟩,⟨2,1,1,3,2,1⟩,⟨1,0,1,3,3,0⟩,⟨5,2,2,0,4,1⟩,⟨-4,2,2,1,2,2⟩,⟨-8,1,2,1,3,1⟩,⟨-3,0,2,1,4,0⟩,⟨-1,2,2,2,0,3⟩,⟨-2,1,2,2,1,2⟩,⟨-1,0,2,2,2,1⟩,⟨4,1,3,0,2,2⟩,⟨5,0,3,0,3,1⟩,⟨2,1,3,1,0,3⟩,⟨1,0,3,1,1,2⟩,⟨-1,0,4,0,0,3⟩]
theorem witness3(α:k):Witness α rule3:=
 witness_of α rule3 rhs3 Dp Dp Kq Kq
def rule4:Rule:=⟨2,4,4,1,0,0,5,1,3,3⟩
def rhs4:List Piece:=[⟨-1,1,0,6,0,0⟩,⟨6,1,1,4,1,0⟩,⟨1,0,1,5,0,0⟩,⟨-9,1,2,2,2,0⟩,⟨-3,1,2,3,0,1⟩,⟨-5,0,2,3,1,0⟩,⟨2,1,3,0,3,0⟩,⟨6,1,3,1,1,1⟩,⟨5,0,3,1,2,0⟩,⟨2,0,3,2,0,1⟩,⟨-2,0,4,0,1,1⟩]
theorem witness4(α:k):Witness α rule4:=
 witness_of α rule4 rhs4 Dp Dp Kq Kq
def rule5:Rule:=⟨3,4,4,0,1,0,6,2,3,4⟩
def rhs5:List Piece:=[⟨1,2,0,4,2,0⟩,⟨-4,2,0,5,0,1⟩,⟨-1,1,0,5,1,0⟩,⟨-4,2,1,2,3,0⟩,⟨12,2,1,3,1,1⟩,⟨4,1,1,3,2,0⟩,⟨8,1,1,4,0,1⟩,⟨1,0,1,4,1,0⟩,⟨2,2,2,0,4,0⟩,⟨-1,2,2,1,2,1⟩,⟨-2,1,2,1,3,0⟩,⟨-7,2,2,2,0,2⟩,⟨-23,1,2,2,1,1⟩,⟨-4,0,2,2,2,0⟩,⟨-4,0,2,3,0,1⟩,⟨5,1,3,0,2,1⟩,⟨2,0,3,0,3,0⟩,⟨10,1,3,1,0,2⟩,⟨10,0,3,1,1,1⟩,⟨-3,0,4,0,0,2⟩]
theorem witness5(α:k):Witness α rule5:=
 witness_of α rule5 rhs5 Dp Dp Kq Kq
def rule6:Rule:=⟨3,4,4,3,0,0,5,2,4,4⟩
def rhs6:List Piece:=[⟨-1,1,0,8,0,0⟩,⟨6,1,1,6,1,0⟩,⟨1,0,1,7,0,0⟩,⟨-8,1,2,4,2,0⟩,⟨-7,1,2,5,0,1⟩,⟨-5,0,2,5,1,0⟩,⟨-2,1,3,2,3,0⟩,⟨25,1,3,3,1,1⟩,⟨4,0,3,3,2,0⟩,⟨6,0,3,4,0,1⟩,⟨2,1,4,0,4,0⟩,⟨-15,1,4,1,2,1⟩,⟨3,0,4,1,3,0⟩,⟨-17,0,4,2,1,1⟩,⟨5,0,5,0,2,1⟩,⟨-4,0,5,1,0,2⟩]
theorem witness6(α:k):Witness α rule6:=
 witness_of α rule6 rhs6 Dp Dp Kq Kq
def rule7:Rule:=⟨4,2,3,1,2,0,5,2,3,4⟩
def rhs7:List Piece:=[⟨-2,3,0,4,3,0⟩,⟨2,3,0,5,1,1⟩,⟨2,2,0,5,2,0⟩,⟨5,3,1,2,4,0⟩,⟨-4,3,1,3,2,1⟩,⟨-2,2,1,3,3,0⟩,⟨-1,3,1,4,0,2⟩,⟨-6,2,1,4,1,1⟩,⟨-5,1,1,4,2,0⟩,⟨-2,3,2,0,5,0⟩,⟨-3,2,2,1,4,0⟩,⟨2,3,2,2,1,2⟩,⟨10,2,2,2,2,1⟩,⟨10,1,2,2,3,0⟩,⟨3,2,2,3,0,2⟩,⟨6,1,2,3,1,1⟩,⟨3,0,2,3,2,0⟩,⟨-2,1,3,0,4,0⟩,⟨-4,2,3,1,1,2⟩,⟨-9,1,3,1,2,1⟩,⟨-5,0,3,1,3,0⟩,⟨-3,1,3,2,0,2⟩,⟨-2,0,3,2,1,1⟩,⟨2,1,4,0,1,2⟩,⟨2,0,4,0,2,1⟩,⟨1,0,4,1,0,2⟩]
theorem witness7(α:k):Witness α rule7:=
 witness_of α rule7 rhs7 Dp Dp Kq Kq
def rule8:Rule:=⟨5,1,2,1,2,0,5,2,3,4⟩
def rhs8:List Piece:=[⟨1,4,0,2,4,0⟩,⟨-2,4,0,3,2,1⟩,⟨-2,3,0,3,3,0⟩,⟨1,4,0,4,0,2⟩,⟨2,3,0,4,1,1⟩,⟨1,2,0,4,2,0⟩,⟨-1,4,1,0,5,0⟩,⟨2,4,1,1,3,1⟩,⟨1,3,1,1,4,0⟩,⟨-1,4,1,2,1,2⟩,⟨2,3,1,2,2,1⟩,⟨3,2,1,2,3,0⟩,⟨-3,3,1,3,0,2⟩,⟨-6,2,1,3,1,1⟩,⟨-3,1,1,3,2,0⟩,⟨-2,3,2,0,3,1⟩,⟨-2,2,2,0,4,0⟩,⟨2,3,2,1,1,2⟩,⟨1,2,2,1,2,1⟩,⟨1,1,2,1,3,0⟩,⟨3,2,2,2,0,2⟩,⟨6,1,2,2,1,1⟩,⟨2,0,2,2,2,0⟩,⟨-1,2,3,0,1,2⟩,⟨-2,1,3,0,2,1⟩,⟨-1,0,3,0,3,0⟩,⟨-1,1,3,1,0,2⟩,⟨-2,0,3,1,1,1⟩]
theorem witness8(α:k):Witness α rule8:=
 witness_of α rule8 rhs8 Dp Dp Kq Kq
def rule9:Rule:=⟨5,2,3,0,3,0,6,3,3,6⟩
def rhs9:List Piece:=[⟨2,4,0,2,5,0⟩,⟨-4,4,0,3,3,1⟩,⟨-4,3,0,3,4,0⟩,⟨2,4,0,4,1,2⟩,⟨4,3,0,4,2,1⟩,⟨2,2,0,4,3,0⟩,⟨-3,4,1,0,6,0⟩,⟨4,4,1,1,4,1⟩,⟨5,3,1,1,5,0⟩,⟨1,4,1,2,2,2⟩,⟨4,3,1,2,3,1⟩,⟨3,2,1,2,4,0⟩,⟨-2,4,1,3,0,3⟩,⟨-9,3,1,3,1,2⟩,⟨-12,2,1,3,2,1⟩,⟨-5,1,1,3,3,0⟩,⟨-4,3,2,0,4,1⟩,⟨-7,2,2,0,5,0⟩,⟨-2,3,2,1,2,2⟩,⟨4,2,2,1,3,1⟩,⟨6,1,2,1,4,0⟩,⟨6,3,2,2,0,3⟩,⟨15,2,2,2,1,2⟩,⟨12,1,2,2,2,1⟩,⟨3,0,2,2,3,0⟩,⟨1,2,3,0,2,2⟩,⟨-5,1,3,0,3,1⟩,⟨-4,0,3,0,4,0⟩,⟨-6,2,3,1,0,3⟩,⟨-11,1,3,1,1,2⟩,⟨-4,0,3,1,2,1⟩,⟨2,1,4,0,0,3⟩,⟨3,0,4,0,1,2⟩]
theorem witness9(α:k):Witness α rule9:=
 witness_of α rule9 rhs9 Dp Dp Kq Kq
def rule10:Rule:=⟨5,3,4,2,1,0,6,2,4,4⟩
def rhs10:List Piece:=[⟨-3,3,0,6,2,0⟩,⟨6,3,0,7,0,1⟩,⟨3,2,0,7,1,0⟩,⟨12,3,1,4,3,0⟩,⟨-22,3,1,5,1,1⟩,⟨-8,2,1,5,2,0⟩,⟨-18,2,1,6,0,1⟩,⟨-7,1,1,6,1,0⟩,⟨-11,3,2,2,4,0⟩,⟨14,3,2,3,2,1⟩,⟨-1,2,2,3,3,0⟩,⟨8,3,2,4,0,2⟩,⟨60,2,2,4,1,1⟩,⟨24,1,2,4,2,0⟩,⟨18,1,2,5,0,1⟩,⟨4,0,2,5,1,0⟩,⟨1,3,3,0,5,0⟩,⟨4,3,3,1,3,1⟩,⟨4,2,3,1,4,0⟩,⟨-9,3,3,2,1,2⟩,⟨-36,2,3,2,2,1⟩,⟨-16,1,3,2,3,0⟩,⟨-18,2,3,3,0,2⟩,⟨-54,1,3,3,1,1⟩,⟨-12,0,3,3,2,0⟩,⟨-6,0,3,4,0,1⟩,⟨2,2,4,0,3,1⟩,⟨1,1,4,0,4,0⟩,⟨12,2,4,1,1,2⟩,⟨24,1,4,1,2,1⟩,⟨5,0,4,1,3,0⟩,⟨12,1,4,2,0,2⟩,⟨15,0,4,2,1,1⟩,⟨-3,1,5,0,1,2⟩,⟨-2,0,5,0,2,1⟩,⟨-2,0,5,1,0,2⟩]
theorem nEx5(α:k):Witness α rule10:=
 witness_of α rule10 rhs10 Dp Dp Kq Kq
def rule11:Rule:=⟨5,4,5,4,0,0,6,2,5,5⟩
def rhs11:List Piece:=[⟨4,2,0,10,0,0⟩,⟨-27,2,1,8,1,0⟩,⟨-9,1,1,9,0,0⟩,⟨58,2,2,6,2,0⟩,⟨19,2,2,7,0,1⟩,⟨52,1,2,7,1,0⟩,⟨5,0,2,8,0,0⟩,⟨-42,2,3,4,3,0⟩,⟨-83,2,3,5,1,1⟩,⟨-86,1,3,5,2,0⟩,⟨-37,1,3,6,0,1⟩,⟨-24,0,3,6,1,0⟩,⟨4,2,4,2,4,0⟩,⟨103,2,4,3,2,1⟩,⟨36,1,4,3,3,0⟩,⟨126,1,4,4,1,1⟩,⟨28,0,4,4,2,0⟩,⟨17,0,4,5,0,1⟩,⟨3,2,5,0,5,0⟩,⟨-39,2,5,1,3,1⟩,⟨1,1,5,1,4,0⟩,⟨-97,1,5,2,2,1⟩,⟨-4,0,5,2,3,0⟩,⟨10,1,5,3,0,2⟩,⟨-43,0,5,3,1,1⟩,⟨14,1,6,0,3,1⟩,⟨1,0,6,0,4,0⟩,⟨-10,1,6,1,1,2⟩,⟨14,0,6,1,2,1⟩,⟨-10,0,6,2,0,2⟩]
theorem nEx6(α:k):Witness α rule11:=
 witness_of α rule11 rhs11 Dp Dp Kq Kq
def rule12:Rule:=⟨6,1,2,0,3,0,6,3,3,6⟩
def rhs12:List Piece:=[⟨-1,5,0,0,6,0⟩,⟨3,5,0,1,4,1⟩,⟨3,4,0,1,5,0⟩,⟨-3,5,0,2,2,2⟩,⟨-6,4,0,2,3,1⟩,⟨-3,3,0,2,4,0⟩,⟨1,5,0,3,0,3⟩,⟨3,4,0,3,1,2⟩,⟨3,3,0,3,2,1⟩,⟨1,2,0,3,3,0⟩,⟨-3,4,1,0,4,1⟩,⟨-3,3,1,0,5,0⟩,⟨6,4,1,1,2,2⟩,⟨12,3,1,1,3,1⟩,⟨6,2,1,1,4,0⟩,⟨-3,4,1,2,0,3⟩,⟨-9,3,1,2,1,2⟩,⟨-9,2,1,2,2,1⟩,⟨-3,1,1,2,3,0⟩,⟨-3,3,2,0,2,2⟩,⟨-7,2,2,0,3,1⟩,⟨-2,1,2,0,4,0⟩,⟨3,3,2,1,0,3⟩,⟨9,2,2,1,1,2⟩,⟨9,1,2,1,2,1⟩,⟨2,0,2,1,3,0⟩,⟨-1,2,3,0,0,3⟩,⟨-3,1,3,0,1,2⟩,⟨-3,0,3,0,2,1⟩]
theorem nEx7(α:k):Witness α rule12:=
 witness_of α rule12 rhs12 Dp Dp Kq Kq
def rule13:Rule:=⟨6,2,3,4,0,0,5,3,4,6⟩
def rhs13:List Piece:=[⟨-2,3,0,7,1,0⟩,⟨2,2,0,8,0,0⟩,⟨6,3,1,5,2,0⟩,⟨5,3,1,6,0,1⟩,⟨-3,2,1,6,1,0⟩,⟨-5,1,1,7,0,0⟩,⟨-24,3,2,4,1,1⟩,⟨-6,2,2,4,2,0⟩,⟨-6,2,2,5,0,1⟩,⟨12,1,2,5,1,0⟩,⟨3,0,2,6,0,0⟩,⟨-7,3,3,1,4,0⟩,⟨24,3,3,2,2,1⟩,⟨4,2,3,2,3,0⟩,⟨9,3,3,3,0,2⟩,⟨30,2,3,3,1,1⟩,⟨3,1,3,3,2,0⟩,⟨-4,1,3,4,0,1⟩,⟨-6,0,3,4,1,0⟩,⟨4,3,4,0,3,1⟩,⟨3,2,4,0,4,0⟩,⟨-18,3,4,1,1,2⟩,⟨-24,2,4,1,2,1⟩,⟨-10,1,4,1,3,0⟩,⟨-9,2,4,2,0,2⟩,⟨-6,1,4,2,1,1⟩,⟨-3,0,4,2,2,0⟩,⟨4,0,4,3,0,1⟩,⟨3,3,5,0,0,3⟩,⟨9,2,5,0,1,2⟩,⟨9,1,5,0,2,1⟩,⟨3,0,5,0,3,0⟩]
theorem nEx8(α:k):Witness α rule13:=
 witness_of α rule13 rhs13 Dp Dp Kq Kq
def rule14:Rule:=⟨5,3,4,5,0,0,5,2,5,5⟩
def rhs14:List Piece:=[⟨3,2,0,10,0,0⟩,⟨-17,2,1,8,1,0⟩,⟨-7,1,1,9,0,0⟩,⟨27,2,2,6,2,0⟩,⟨12,2,2,7,0,1⟩,⟨33,1,2,7,1,0⟩,⟨4,0,2,8,0,0⟩,⟨-6,2,3,4,3,0⟩,⟨-45,2,3,5,1,1⟩,⟨-36,1,3,5,2,0⟩,⟨-24,1,3,6,0,1⟩,⟨-15,0,3,6,1,0⟩,⟨-10,2,4,2,4,0⟩,⟨48,2,4,3,2,1⟩,⟨-5,1,4,3,3,0⟩,⟨66,1,4,4,1,1⟩,⟨9,0,4,4,2,0⟩,⟨11,0,4,5,0,1⟩,⟨3,2,5,0,5,0⟩,⟨-15,2,5,1,3,1⟩,⟨9,1,5,1,4,0⟩,⟨-42,1,5,2,2,1⟩,⟨5,0,5,2,3,0⟩,⟨6,1,5,3,0,2⟩,⟨-21,0,5,3,1,1⟩,⟨6,1,6,0,3,1⟩,⟨-6,1,6,1,1,2⟩,⟨6,0,6,1,2,1⟩,⟨-6,0,6,2,0,2⟩]
theorem nEx9(α:k):Witness α rule14:=
 witness_of α rule14 rhs14 Dp Dp Kq Kq
def catalog:List Rule:=[rule0,rule1,rule2,rule3,rule4,rule5,rule6,rule7,rule8,rule9,rule10,rule11,rule12,rule13,rule14]
theorem catalog_good(α:k){u:Rule}(h:u∈catalog):Witness α u:=by
 simp only[catalog,List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact witness0 α
 · exact witness1 α
 · exact witness2 α
 · exact witness3 α
 · exact witness4 α
 · exact witness5 α
 · exact witness6 α
 · exact witness7 α
 · exact witness8 α
 · exact witness9 α
 · exact nEx5 α
 · exact nEx6 α
 · exact nEx7 α
 · exact nEx8 α
 · exact nEx9 α
end Aster71.Contact.LinearFlex19
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15400
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.LinearFlex19
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71 Mix Mix.FlexQuota
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Tickets.Fourth
variable{V:Submodule k (Mix.Stream k)}{o:ℕ}
/-- Lift a homogeneous correction by a certificate at the first derivative slot. -/
theorem redeem{u:Rule}(hu:Witness α u)(hf:lineX α^s∣F)
  (hp:Pack α q q w l p r 1 (block q F))
  (ht:158≤u.order+o+s)
  (kill:∀x:Mix.Stream k,(∀y:Form k,lineX α^158∣x (lineX α^5*y))→x∈V)
  (low:∀x,Pack α (u.degree+o+q) (u.degree+q) (u.weight+w)
    (u.k+u.e+l) (u.j+u.k+u.p+p) (u.j+2*u.k+u.r+r) 1 x→x∈V):
  atom α 1 (4-u.z) (u.q+o) u.i u.j u.k*block q F∈V:=by
 obtain⟨x,hx,he⟩:=hu
 have ha:Pack α o 0 0 0 0 0 1 (atom α 0 0 o 0 0 0):=
  .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
 have hc:=low _ (((he.mul ha).mul hp).mono le_rfl (by omega) (by omega) (by omega)
  (by omega) (by omega) (by decide))
 have hd:x*atom α 0 0 o 0 0 0*block q F∈V:=by
  apply kill
  intro y
  refine(pow_dvd_pow _ ht).trans ?_
  rw[Pi.mul_apply,Pi.mul_apply,pow_add,pow_add]
  refine mul_dvd_mul (mul_dvd_mul (hx y) ?_) (filter_dvd hf _)
  rw[atom,Jet.raw]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
   (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (contact α).first _) _) _) _) _) _
 rw[sub_mul,sub_mul,atom_mul] at hc
 simpa only[Nat.add_zero,sub_add_cancel] using V.add_mem hc hd
theorem advance{u:Rule}(hu:Witness α u)
  (hw:b+2*c+3*d≤w)(hd:d≤l)(hc:c+d≤p)(hr:c+2*d≤r)
  (hg:s=capGain a b c (w-(b+2*c+3*d)) (l-d) (p-(c+d)) (r-(c+2*d)))
  (ht:158≤u.order+o+(a+s+h))
  (kill:∀x:Mix.Stream k,(∀y:Form k,lineX α^158∣x (lineX α^5*y))→x∈V)
  (low:∀x,Pack α (u.degree+o+(a+b+c+d)) (u.degree+(a+b+c+d))
   (u.weight+w) (u.k+u.e+l) (u.j+u.k+u.p+p) (u.j+2*u.k+u.r+r) 1 x→x∈V)
  (late:∀h' a' b' c' d',a'+b'+c'+d'=a+b+c+d→ b+2*c+3*d≤b'+2*c'+3*d' →
   b'+2*c'+3*d'≤w→(b+2*c+3*d=b'+2*c'+3*d'→c+2*d<c'+2*d') →
   d'≤l→c'+d'≤p→c'+2*d'≤r →
   atom α 1 (4-u.z+h') (u.q+o+a') (u.i+b') (u.j+c') (u.k+d')∈V):
  atom α 1 (4-u.z+h) (u.q+o+a) (u.i+b) (u.j+c) (u.k+d)∈V:=by
 obtain⟨F,hF,hn⟩:=buy α hw hd hc hr hg h
 have hg₀:(unitJet α).FourthNarrow (b+2*c+3*d) w (c+2*d) l p r ((unitJet α).raw h a b c d):=
  .base _ _ _ _ _ le_rfl hw (by omega) hd hc hr
 have hm:=(hn.expand le_rfl (Nat.le_succ _) le_rfl le_rfl le_rfl).add hg₀
 rw[sub_add_cancel] at hm
 have he:=redeem hu hF (filter_pack (q:=a+b+c+d) hm) ht kill low
 let A:=atom α 0 0 0 u.i u.j u.k
 let T:=V.comap (LinearMap.mulLeft k A)
 have hz:atom α 1 (4-u.z) (u.q+o) 0 0 0 *
   block (a+b+c+d) (F-(unitJet α).raw h a b c d)∈T:=by
  refine filter_mem hn ?_
  intro h' a' b' c' d' ht' hw' hw'' he' hd' hc' hr'
  change atom α 0 0 0 u.i u.j u.k*_∈V
  rw[atom_mul,zero_add,zero_add,zero_add]
  exact late _ _ _ _ _ ht' hw' hw'' he' hd' hc' hr'
 change atom α 0 0 0 u.i u.j u.k*_∈V at hz
 rw[←mul_assoc,atom_mul,zero_add,zero_add,zero_add,Nat.add_zero,Nat.add_zero,Nat.add_zero,
   block_sub,block_raw _ _ _ _ _ _ rfl,mul_sub,atom_mul,Nat.add_zero] at hz
 simpa only[sub_sub_cancel] using V.sub_mem he hz
end Aster71.Contact.LinearFlex19
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15400
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.LinearFlex19
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71 Mix Mix.FlexQuota
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
structure Pass where
 u:Rule
 w:ℕ
 l:ℕ
 p:ℕ
 r:ℕ
def FitsPair(T:FlexQuota)(p r:ℕ):Prop:= ∃q∈T.supports,p≤q.1∧r≤q.2
instance (T:FlexQuota) (p r:ℕ):Decidable (FitsPair T p r):=by
 unfold FitsPair
 infer_instance
theorem choices_fit{T:FlexQuota}(hf:FitsPair T p r)(hp:c+d≤p)(hr:c+2*d≤r):
  T.choices 0 c d≠[]:=by
 obtain⟨q,hq,hp',hr'⟩:=hf
 exact List.ne_nil_of_mem (choices_ok.mpr ⟨hq,by omega,by omega⟩)
def Pass.Ok(x:Pass):Prop:=
 x.u∈catalog∧x.w+x.u.weight≤95 ∧
  FitsPair base (x.p+x.u.j+x.u.k+x.u.p) (x.r+x.u.j+2*x.u.k+x.u.r) ∧
  x.w+x.u.i+2*x.u.j+3*x.u.k≤90 ∧
  FitsPair (side 158) (x.p+x.u.j+x.u.k) (x.r+x.u.j+2*x.u.k)
instance (x:Pass):Decidable x.Ok:=by unfold Pass.Ok;infer_instance
def plans:List Pass:=[
 ⟨rule0,90,21,40,43⟩,
 ⟨rule0,90,22,38,45⟩,
 ⟨rule0,90,23,36,47⟩,
 ⟨rule0,90,25,34,50⟩,
 ⟨rule1,90,21,40,43⟩,
 ⟨rule1,90,22,38,45⟩,
 ⟨rule1,90,23,36,47⟩,
 ⟨rule1,90,25,34,50⟩,
 ⟨rule2,87,21,39,42⟩,
 ⟨rule2,87,22,37,44⟩,
 ⟨rule2,87,23,35,46⟩,
 ⟨rule2,87,25,33,49⟩,
 ⟨rule3,84,20,37,38⟩,
 ⟨rule3,84,21,35,40⟩,
 ⟨rule3,84,22,33,42⟩,
 ⟨rule3,84,25,31,47⟩,
 ⟨rule4,89,21,40,43⟩,
 ⟨rule4,89,22,38,45⟩,
 ⟨rule4,89,23,36,47⟩,
 ⟨rule4,89,25,34,50⟩,
 ⟨rule5,87,21,39,42⟩,
 ⟨rule5,87,22,37,44⟩,
 ⟨rule5,87,23,35,46⟩,
 ⟨rule5,87,25,33,49⟩,
 ⟨rule6,87,21,39,43⟩,
 ⟨rule6,87,22,37,45⟩,
 ⟨rule6,87,23,35,47⟩,
 ⟨rule6,87,25,33,50⟩,
 ⟨rule7,85,21,38,41⟩,
 ⟨rule7,85,22,36,43⟩,
 ⟨rule7,85,23,34,45⟩,
 ⟨rule7,85,25,32,48⟩,
 ⟨rule8,85,21,38,41⟩,
 ⟨rule8,85,22,36,43⟩,
 ⟨rule8,85,23,34,45⟩,
 ⟨rule8,85,25,32,48⟩,
 ⟨rule9,83,20,37,38⟩,
 ⟨rule9,83,21,35,40⟩,
 ⟨rule9,83,22,33,42⟩,
 ⟨rule9,83,25,31,47⟩,
 ⟨rule10,85,21,38,42⟩,
 ⟨rule10,85,22,36,44⟩,
 ⟨rule10,85,23,34,46⟩,
 ⟨rule10,85,25,32,49⟩,
 ⟨rule11,85,21,38,42⟩,
 ⟨rule11,85,22,36,44⟩,
 ⟨rule11,85,23,34,46⟩,
 ⟨rule11,85,25,32,50⟩,
 ⟨rule12,83,20,37,38⟩,
 ⟨rule12,83,21,35,40⟩,
 ⟨rule12,83,22,33,42⟩,
 ⟨rule12,83,25,31,47⟩,
 ⟨rule13,86,20,39,41⟩,
 ⟨rule13,86,21,37,43⟩,
 ⟨rule13,86,22,35,45⟩,
 ⟨rule13,86,25,33,50⟩,
 ⟨rule14,85,21,38,42⟩,
 ⟨rule14,85,22,36,44⟩,
 ⟨rule14,85,23,34,46⟩,
 ⟨rule14,85,25,32,50⟩]
theorem plans_ok:∀x∈plans,x.Ok:=by decide+kernel
def atPlan(i:ℕ):=plans[i]?.getD ⟨rule0,90,21,40,43⟩
theorem plan_ok(i:ℕ):(atPlan i).Ok:=by
 unfold atPlan
 cases h:plans[i]? with
 | none=>exact(by decide+kernel:Pass.Ok ⟨rule0,90,21,40,43⟩)
 | some x=>exact plans_ok x (List.mem_of_getElem? h)
def Pass.line(x:Pass)(b c d:ℕ):=
 lane x.w x.l x.p x.r (b-x.u.i) (c-x.u.j) (d-x.u.k)
def Pass.inBox(x:Pass)(b c d h:ℕ):Prop:=
 x.u.i≤b∧x.u.j≤c∧x.u.k≤d∧4-x.u.z≤h ∧
 b-x.u.i+2*(c-x.u.j)+3*(d-x.u.k)≤x.w∧d-x.u.k≤x.l ∧
 c-x.u.j+(d-x.u.k)≤x.p∧c-x.u.j+2*(d-x.u.k)≤x.r
instance (x:Pass) (b c d h:ℕ):Decidable (x.inBox b c d h):=by
 unfold Pass.inBox
 infer_instance
end Aster71.Contact.LinearFlex19
end
end
end
section
set_option autoImplicit false
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15400
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.LinearFlex19
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71 Mix Mix.FlexQuota
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G : Form k} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


structure Band where
  lo : ℕ
  hi : ℕ

def Band.Has (x : Band) (a : ℕ) := x.lo ≤ a ∧ a < x.hi
instance (x : Band) (a : ℕ) : Decidable (x.Has a) := by unfold Band.Has;infer_instance
def Band.len (x : Band) := x.hi-x.lo

def band (v : Line) (B n z u : ℕ) : Band :=
  let e := v.small
  let t := v.middle+e
  let lo := max z (max ((u+3*z+3)/4) (max ((u+2*z+2-e)/3)
    (max ((u+z+1-t)/2) (u-v.last))))
  let hi := min n (min (B-z+1) (min ((3*(B-z)+2-u)/2)
    (min (2*(B-z)+e+1-u) (if u ≤ B-z+t then n else 0))))
  ⟨lo,hi⟩

theorem band_valid {v : Line} {B : ℕ} (h : (band v B n z u).Has a) :
    a < n ∧ z ≤ Line.room B a ∧ u ≤ a+v.gain (Line.room B a-z) 0 := by
  simp only [Band.Has,band,max_le_iff,lt_min_iff] at h
  obtain ⟨⟨hz,h₁,h₂,h₃,h₄⟩,hn,h₅,h₆,h₇,h₈⟩ := h
  split at h₈ <;> [skip;omega]
  rw [Line.gain_eq]
  refine ⟨hn,?_,?_⟩
  · unfold Line.room;omega
  unfold Line.room
  omega

def Pass.window (x : Pass) (b c d h : ℕ) : Band :=
  if x.inBox b c d h then
    band (x.line b c d) (266-2*(b+c+d)) ((side 158).count 0 b c d) x.u.q (158-(x.u.ell+h))
  else ⟨0,0⟩

theorem window_valid {x : Pass} (hw : (x.window b c d h).Has a) :
    x.inBox b c d h ∧ a < (side 158).count 0 b c d ∧
      x.u.q ≤ Line.room (266-2*(b+c+d)) a ∧
      158 ≤ a+(x.line b c d).gain (Line.room (266-2*(b+c+d)) a-x.u.q) 0+x.u.ell+h := by
  unfold Pass.window at hw
  split at hw
  · obtain ⟨hn,hs,hu⟩ := band_valid hw
    exact ⟨‹_›,hn,hs,by omega⟩
  · simp [Band.Has] at hw

theorem window_le (x : Pass) (b c d h : ℕ) :
    (x.window b c d h).hi ≤ (side 158).count 0 b c d := by
  unfold Pass.window
  split
  · exact min_le_left .. 
  · exact Nat.zero_le _

end Aster71.Contact.LinearFlex19
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15400
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.LinearFlex19
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71 Mix Mix.FlexQuota
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G : Form k} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
/-- Each byte specifies two previously certified local corrections.
The usable interval of each correction is recomputed from its support. -/
def nhX3 : List (List ℕ) := [
[56304908893249923263041981556686535717043640521385004633376277903669217308210572593136599830714643235349249940051968514795778258743359611131475769071569412532420204112862080575319749184739935795495503826407609454832334738984424621525515740456107216299765743950481772340980683843093428886977482851077586430312230942388849891862709068326818334533839520584690054513911366721723744592126876868729683273758337267155923575174745314318273842836986198068089957562012346084514172235348982084897111430450525231176762922096424385909660917098401752041300562737269145223089928741007517832340369222916045181631846324048751169550321167010516500367762566280362590362789755412392174006679360405309722265823613749039183063889743872,13058498419050375570486542220882026286283209078536272473822424215507719103973178410760369851916523596672117082370220126064051451515962208429696602883207849448158293892910963160521730132127959614484293937753795142005009994495758539870223077979385703247539847004088106568301234835497220668538567855485188260799733102082590227560366264430460937909820918941069742866122052873948055773671684724684144178855800479938238115801335993592136817159050117457664765034171088182002364691332686453838690036962093337177395102161894607648564179883826377864597321510741453189747513063329681389025379216971097696989512909464377473938098027355496778813223719782993475432681839330903904801015851633824848719562037817731190864,438397624827736661680763876469307578910231254647623302068644338958728151983831031632752581655981550811699677485529050496536703693097916305741733060886554178043087930097835975499271207849615023130408578420883189608487327349396142607630719013913661423236020471973976158815076675534863470532539217644305798058118053989292395496498965021876281996686972322039438764554617610620752646199358845750987107965877219712464332687071375078671248337140131672122880997492416891515486388842767128405833039100506692120243060014230129826785236202088219564717962548108870655329514213652060128818080449584650520314388284657132544040354800841804575803620536080894760056629069675347999116987873583329972304,101428567484890123743558593458994776992180118382934152357621820370952754401931322242198857400014750518953379357737592028745095105466093574618765201864043381396620396431294341354738188398621405666106306008883456473175615568255571178535507016195584561838661513275622280476622863873538717382757864404797682033103140131839961614686751846571603845368015450200307192129898927052783570168736493280895838876191567750693816427199702567660074010808156441980384146947243145113825243141679022772133625965859405637805605072260790164288528666141076140062367815189982257234979512767983522489942359701410981970839686634153254303367447348330669406996789536424579549154145811394129952592891984,5533355954693597801384926903029301421987177003369170366921892375005551462674854982255407252298848411226840930358823145835457164645713030469468511872716598325365057269044811362447033753562183327810419151933630934861801493779726708844526126564769550439267055858752832340246467813497813271773837819451269121035221272390126427751013378651922011647571024493090353394984045081491980690938501119604513149406950754731480932052329719372049365293285658365782015293431789150018923693608640266920363168664372923722301034893608326564319881604352759440791386408938441271464648631911524693115711137614188078005100190938550960603643052685999201186877759006993599307976784,1280208504982414522593064560017104224700356477519603490565171135643463538912863710011577779725428760697136371702686501805828370412813308221601199219922095432096884774397165560748753135788533938150416441667157809625488355696099586745877656853229627236406127094915905333428890608350614388514030542751789573360642048339512942805400253158091139255002494923045229455552677931626517239551733032075597036080621375490466824475369943405663857259089881940133680275286740479827016882585484675843023285050189396159766197045113911412080928004270816030450245906998235906254415832463313309957650049563884821442867350017017782646940200334087489708083814788501584,69840770997274680781425514728569808979473862399911822891715466136091900918573116233371539847827655138396008037084105966953004906086773476390361576444521160709894528704992937115399637413855295557934806357035179926451046001665125564456661143974515809063965137964749977181946405014596907875180023425036108609417530779694499853724381135952932678429412569229539292221318535774565321097924723665766235987867527024731891149060640851119722588689621733564426540052991006986941847024423858605565168563904671619851516868947342168727340760366909193803613420289634103032077531396649206299100677681683647931321926522163525404249689078894672,16158503041793051557880339095268101616148951495927485709012786326455106715304150702238277077422315635251017613805936670221587929118149842928112423761653585902961444691224354947653397149003791272905575205359921918031487089318645306564840341350240694123322234753767801478180397714327453143430897562520099200191629843539462129191629011015061338445727045224407125342035519752916343990629673336230000752721481346917848394799861771031230543985451918834246263872486235258489228457682877116747439711741650379680372383211029184319400183223499073913191347727000546857631115574383542894865957640572027634617661537449904079638608,881514461283895873668419303361977662195179433999649257408415152050535453416027465389442047042923382529347818509251778572927568184961639368269087460674386448327474418881894063574880522757604717040711298562090254634460835715163229092157691419642874320545045766021841849545176982266529870531845340080087702028825415110634089241388293572219584799492480123971879376784002045273186354447188379065528779719082162290393555166855748852827099103534638840258445584042886972439265438066444598719813349203968832181125723127078702975872503232741574677049426338826763411801284084215414585058001617158007501623376,203948981385045430474859747458884189972052411589031232091198297274558841453158350141802232289398308297964651361065070371871553579553314605374690098179352679932913726422946197175127569168738075181761608140115483627186389438717975293981924465799525117858979726519387832107903065771646712619557231362104587568454736868142710481309036460024818572606875375940409652981564758214108491221385350699725989791001781770766646244725434463693500599723092626096661980790073428101833705584046242728182664303537983643640418099547968791881278161439184761778102903428178733785797620889854889788156119355472,11126276734301226614603776807384883512091951560746396813380621110981478679724990194693742857184609928844842074325221664687938246602148625840161206468618903328043433578923827755849072401697471401777646748270171689216633249382165278380365874933859956725843424225697290243837088020051484248042873444501290869432290790892689447972861629141862682096292037711093061457332392249432431536764414016706718581814312658416118759951206043690416774738607480196563576509470490792302549618296437646248220303782740453452838558678096223191912683620542353780736982299313314114485313605712,2574198049188963589412869635540608373441065305644173560323987020744165929999105106372910642362340655346256561788756765454736096157059867052140383495195693297001148248077514110646877795652399548677170976769116604883307345392162432334176272290000940716816312765251808924232307988887759989323706620280409033618820272377183714258088402093681016015275887885008747564334739498461298843872017708120505291451003856908302312971533182247070051306489197518897651632026521478676188589030141912973471971189841735856352567820094115168074222690755498260990012683934845898832,140433355781765578853837552852037729959201388406195769225170955900814984046429697739145095932365931098742080762781585319020902958490004238652644351094149808003061888550344299404958771664618318956501918837210408094953409829166635834761805900516712241619736943187831588069480750932680615954268038453552018880956561167128852458920375736918285299947987781637389931091403179343708945238819605714325097545094994832789608448022886062993396311231519683138049734585140486961692007184510624477748056454390110880636498592827811040711042924834582433872,32490947252821895863918196125781133557956783519801108892709883753945734330133869719206370440428399184201473452134202301299655124208201432287774839911370175751338782117093618842777013820129514228498758674849172972900526176035167446635387937591702285404966016185528744192699115284908495377506589149075257713783253345762052730689713164718188931365246777945158381026042025277643560430684511897409960966122556584764635752078286915072521386898306556269402410383501882692981091807820232458869756401477878225176975783471772118972038647888,1772518146643648104541484406865179162114229298607252843569270751728909874019243834079650515655763079375659184984741487880540777552984647456786529466005077148833633161371018973633804357748799693322759888334589223255636709344304708696012792332030375919259010700593345847883651265732476839914666102848891692238942159075057085536444971644736572677452843087039264186463680797968338117521699187347038685862038885892731052581266146258734394692580922047244852162634331399999903993799905648288295868828106363672344924240,410093408981587639790554794995853401685208896680665142262720111719658848193742796051055948180850729446807265842161961565442096943950198715841628298279553972752657616966754383365034046980392251483297858755939138621707385786796100103810762640613540712186416673638684465592868851620965832201965652193394123379909389807913583864317172149939917077423345400491990783450888171679515396622981932554765172870907543106709541070873844269230295949567978764564880590548105573218175551980197953990439840635230883920,22372324314911654271438299393086210193883720174509911612570679326669428140193167548625035350433343744057425575689117148887100332933485800375657298125771389424650877708676088182301283175999868391916761801106557419833973381833856175857415043649832938769466156701254913776489946691132206432947975081383793954982029272625007641890294161494854676771482481732565221532955181023817006798028714054573471631557849064899000369951979661116568735061898450357301863933965405946802008920287088720,5176106525350173417095394127683754914985574247687896221005818553170410028901881975119826087273208621197221235108797779052527221815446010420177799015225487265988456368634158876460175910934581072439026666023239078297537432476525675399954871539863444896866673787514935791025815265397154484914573572082754791547974205058339233687168754929780614414018137326109881713293938613724307829375833867740695721436586989877047938836389943447974894626550146259770559987504665903294845008,282378432175348165947348330066835932296947266704998611688642566605629016809684517260462292579567375998126107081440297614227772934885201040766452201007443920739695296082451946442926605924736443260433614239668787924149349693998176047222163393306470333160313478117347102231621811358524776715737805218759214902736490147401914640317829876165198772820887333031479291499954477688477464932258278573684402426805474961150189419524143436419679537827376903859736656,65331649265729982270206177284877728665471921040112050666338756561088981264421739279015032595062770335142162019142051003217413805515821315974766648362749210669913244081957144058021607089464487754809633931431665636365188423401573775701618823435228826181561849066257072154606778286219671573428612479768880575199377583563758889741900047374935786491107125918741527684840834757503601601254622942834986897144795179228837432878038562508982875933642832,3564116889931763839739558838601352869550036405860966758209936605224075106730221299174073018921419152850529522964147158328333413608081170159223315547291541275327710838814217235080311111232761290457425911290625688152829073765456214207836961849040367736612513618181525206570230080066282526846043557363276688221047073497146437994308686176048194550190107581627805530270425374284273058664839873405462643129539422648440435858477136,824601343669526480864857820694920845840719469575830290128371426403650864263206966877886154993554258849746376832976443026107270825195952882910198691573957849995481279317185077770760373371795050225903843235277925387496629954961682894407309774574937724182182782978475605015844886540098389311311895451718928484912557213556318968433838320587085065123199434100721613334778374252324398580126446778918095945380912427962448,44985479617681096310487640581858144620701341739893524729079338236813552941590338970853676353303373741396505156669572900103160103232003671929066627277013770192078873270965127164764978575251000816217855607707564210454964178702026584839658865385238750963359533331247941913159124903105974192190631889352591498771372446590745037423594651790755400311073770254234071946444087235451082204650575833870416,10407932198617684997213699557124400840466871571730027555109196948926708610902088131105903494566949425138839139860094274178083701506611346155732166385898311182549898886807969896185273437702867611905421147485069666664122361751389041483507549037560340805366417136485303609209795239432015747616007807859267735528004051103031112395053527176788047924293259557561993044016068308327569860603984,567796578768084571271994514115598672079421519976647397564779962265914186877783626991173054575135566493604488438355327665406746044083943558394640838075302122303690062474813095478182954819870916003574926396297402798607551868368960238762653602902305602239041161920659759279098079747885684256451943766454934344128534537034147044522833505965561166947199697760279700975696,131366573050887401947620441102147969393720127555912842522621957819932799975855366658534205202153164913044375885532524741389657388299172347275972805633094793151913563215146966382615218393694193324281280799286304738696826119211861192389354598106420275644197452196424599399510801913648649788827224125187014969000923872764334838857611954392678074526833394593872,7166600369734155631844795388774385258364609142471491853462984101596611629852014820575863966004272016216764453792267515984883106746097972335499532385081479891169666050708961814896678354376998311516581714691940897046431390580838709604810877071328891955810652736201212439505871256688681495307606606948332925682603546476877533153918511493200,1658079259723283366947631615502431257621544615189918176002649908649751453223906883977298801157054020822349702481516451385292664853643583578762713500629433822452445074769674171514544319639512330517502630121693195583332578289108919581365901129160539604580604948181735771190226905338526868276102272152950779613737641517798380286032,90455213680411582520435828871344821318059568165517159749078279690376511194558272706264845938563456052266662370109785703490099017095288089018713547960570070045822846074422219347731364814816087990357860518144934864377071238779177699784417459800108197338088953896795573411534166673853174739223044304741896040528,20927902492055911314063056255975121528369335302007430515668036295933897296631538011077692910996505945499381363562660097919170334976980200604912433812015557536535545447206832490383180126825657750309971984962433432475016950942635238843853666536427465228645463818691716226256797386770563078453936009296,1141705307934232509503434260873694312784652112757462833101103753308585650096993139749610592842743824567775720071040117094842081163827334779594156403613917685607466919654103382361924947758803592273970421134177007565934593691146242884198310927160315962179144973391298398082695180368,264147265668164720368982594768442734065719350161675679265911393435449188992820153127772712844720228052361475055277102355337479615348249076036566853911033486193900930174370307427054896932426095860889551487626715179126864016400281209487003764266105413660692958372711903312,14410346923402123028511975812277847214623942325428534144192455709198056037132227695829791578206335566418168099444051936683274105588688510359601887500715242255119220426492627481028656481313211829949412136673930583063915065598578144446045033256962764880,3334007217706296241267842147860408732112789786908539177359759818201905187380817601936500894073363878471504557700003118045251852652922383593310141146706593855839509169836121237350770043510599643580023057197771200718347647529519958027806978128,181884149096701139861499991327594873772836911059876269496821149367006542466490412079046060858477354682068997241725248561707400056439473257758450764761397708709306397497357392475572653696091215229078326589334884590638084176,9860221108160815765882868094943261204039190321593760619845651890953492937376248772211826317454258557746426499606738289712984292883889869659290076686182155518271166351131305946430189622400679975922446416,866484902843248659029392878593939886266066676696136583820344596114983375375028862401864034752281870551305387172533500965346087925336296347450257953914138575312015533932482795114868816,46972241991576632973822752891996613064298841345182938484257400057603249121081128709556576565655497937577951815468815733270744046135234810788490526988969978111209552,2546370340689102828780133690507115669231688443039126569855365669880292434005181980934545629899403819869436469770981868678039070297819310655025232,138037076066609557542322045116804523626241549463478769435404908378880204302034147864405803651004143878131865330737686636408912,4602693080956004208309382871212805644869972885564714171967378498744182939501929619494442741598768900091984,0,0,0,0,0],
[3052295227182998293234097170964585767692657813735803905967976034657838659144812171074843164097060642909783994812911195478336135223033205324004824328884805352612530658871596609506876150065412731120982778614046998968117979297269680120014504769952301733589860273467972751156804204515411807343502786735470494369858897569603507633605278511640864204002157978933639301890677290273376183651837977979172718103174979234868214671515930292652291047378017799278032650226049156303352390050719917651408118547359307530301016981299468931171550120868161180988785741059166036311043253900230028571588060074201729936901879338065821879121570484522525384418374990345512295995093505757935338684617315497275871772807168,707902617766647112743275898493206177164352242190297125763299221243671607155179383949926346292892968818661577526505817684578117133856569829754334308332267859760038801730567396078119939537354774529144168992305683938652126216393389806614529191033594092567795099664717615762048166463419027700770545595401981361207663784458872186062815551769845083682735695417754849129006026171301203335564900750962433177086311275032807219922524957351823188638477742359908345886204866933371319608324457599393449936986082137574388920274470903371053338448648358427241033421131754000566223323114955016671472985597546019116488338829625109475887902962938539307912669294984611813490378383942032827327451369574480,23765582862535860257525764555861412937161220560834375466275374803281237363711819278669909073687909374070241013935487393889063584289707769654826429854389855639018761342749372068778148598713321816610612300610035899197569931575994590392773788524453103733698258302036504107815257699876937854784488253810225184333210895977115116708953708689392261132457074182069390794767513884301821439296663207790724504804678728101166578763233634700440863554061201371320254056223507145328542689247928944785777496761434519827175431980015927134195343117904870504080455711347019639735829403237031251456084448986942544685952396237349495378642649627541963876130579974498786433136135733514320,5498453660960523429652665401690091845711466470488456190864882064728766343266522613594655770602565292496677869462685507049936158792776242169233363446276533750563925478368247924911644381353243797350523994860185842519537784321680475243453504769125558741569730572996959243489812657696017211500476404729145027985975096307400684333551227354485273504225572476569044572911294563310133656381202922315545458949494366326201106025939854201086744233109031308541153254719043513855101457418523873461143841994390503056774133404642651280104030693718068391587565053672373331985194801901023968858891224681893055198263568975907545112861862851803515115939451444439426739998800,299963827360720059085062310019173646419807374294425352603663566112632768449387136644945569809056160148136962798256401249993232513387183064570448355651277774886715662378076840751655118830935589983303216247156134367844894165714662254472874540390124004132595638531150907383878780005867962966483647211262120236327970091898700277821488013306060998995954325703958045350966761516093428057962433342586015675863850083874387203861269311736923353874055594871728087080330426673366604447528591707273612870721195740184561694857100578341304285515153218521935312711409835304804168387765491328212455902988173013604436834746362476017143485688748178411600,69400242116817677641137907495566724793364492139698828307717289717960743712343500245075612915152897481790696842579845677864939678184563537919195059422715139452581769446816828013008495399854279271635085563939770917495973432369119209357563553038475859138948159184279929188968238080581322423558585205441124068304170631835448468849241439298979227041273773373484084491700343433563432746210524700654366822421093674711445779919508656091365373074218038782589986981070157003374586324178495619516417281348629308283619643408726924325173948902607466967338748972835824180370620861133224247270102987130217572236964646059327786251221780664400,3786075782165390948875208455954796909010831237880284036039828793247921489606103652250762258293603461150592193113770102716605584136664570839984205019390789193387346394574203564773321373902351786771875404471586084971515529573665669540433639706645435318245665748043757270021843827471480106553219459387217549977372865857317419580203352207305779119002232099190472794918515131021238628011411239951402575959587096803823227944814759980496581854692501833082334984387164481572118772944530974394596596659843028496242153387384912024848577299696570340406044971692567576841038326759272288150354498965598905753736018137168,875954205101282907363764365522726700581416261772820534154282376245116156868964467094560847250108166081584808919788810972110707610518609888244067553361151267274963596114122584200144020123658112616896231155355564861199286245271286976534047311040677588889584164007294155353841294148081934055712677361567840294395066396221704337826674872624401664617261742515901453800062484917186410490713164701099275326588535098252326252340483379737250297413946847156419443113086704656344137248976371674861840149623218249409143136814431141563233120206261837401069709466093301567256940338086968382143957432890465194064,47786994700069449722408017385801365969204552498221931663308382871832637391140104025609558428286653172862642969417401040556324559906242796268620627493086156830903690039788460156558139752284905892591428261508904834024317180745605233033748456105971017174720086633271927744973755866323310386792622968086288543639029682495922445028727367867287705347177646567973699703348155883702921790369822021070669801035900265501890972077024113356334076757356052047581066769925784377832664560168524272427566170318203468796480148444316464466402130008237604283709588027268596840246377893214091743312,11056096434693597940663046926158352243873130471141969654539407418424666252143581741138253086715633491234406496061543500321656343795136623015596999353342361288420673313121400420590862799038776950449284888729569008551612465454551267775530515931744976349480052378820276170627528315316897721961384368330753097249223802655860621446856968285887106568454825956493786750501303283914807021791844673525082693181519206155577648895953607102764736337234965517091282195278116991560112165017279945669108793200530857614027657761502547357854759043108365197612331466918744444377253285968,603156670350215674315741453596173577132849377482404392595672515603058576226177297352793363836539788016418766514638265636805963484790614049903669135588893267590627522945923052623071734372899694631624709229433231053064590621014028330355907766563295590582864323403872730752614887394043451717094350591807475885362614691561746695702566340371879343421623491507916771627093827428465140506691381138701650025004658311172432789407074740307836501244729686646940263474157904142078846044673073263047016224371459029720424491698335276493438411492869619889898262608,139547555866931086448246318779543871085232505798897531118723723539158639906629437745916064116501092775367502608720603405578248806994044818214120343537301373890307178760772220598084891591650149270389934641539177698563435863462124671216192157052973436479944037969870265923389611195559907007242697394721439413022244360370797741930618272566142890190757878271724248447662966114208424451768447321155561173945444886746679453230095174118516153593714088201798602212383431182536076496633501536246203637297015341512912673483418587662279358532264398928,7612907471401000775138064602779902382461297053763169311533021789245003366644132342021749223851040643741023463958666579082598699101968862352164568680655857939476034742379040581175822535938070684589035481385682022372082227506836660656773578521780521025473473716408777957293091178264438868441559355021258283981685597561998578542665185341601518555524164999796155305436441270030599006423386932185004731331691756956786654165900122875453780734557648366661691481982535511992402120003057093086719996424279891348939656007166988368,1761337779881071579058261134203174815848323498171699741545570319837401073269153980874883243703025091826494609065212711688394290178970120265196659231684974525731600637003206719152749590779917717651610277096862782272755359668467046141686118288194149610936097015766477982861167293516716087891997769892749390381129123454615171818447739294783226287409372644969170555492530578234266463060772237015606245579216702346570777672982281186781448428395474368015521459692660350824475050034137222388641390903210062994465624144,96088401268051160225086202775161921291312397376335483203841690196548494465151757743993016596955110808652831979418485434015806572143701390743447409239807075096320425852757558329256929902876371880099820779838464731325160748612177868174799161934874435411845097060223281047679388344288748612329948754116659315310353241076115343398930258678906038712077668350429817239657286313312134101287907008903247755412921321783735114440845368244132191746984344258439344481225700012739024066533730631197659216,22231208246991189774353285090632175590342301705599317884261978911576948189043997875991538726046072875519461517434332586476533488541249879624167048177620194333374126442420597310751565562030835248539143722065581646477667672879733690584497123944549604276618578072037701788862040114874676661179235938054579636191252694182341434064722386780604838680887910410841609679874929525787805279759034777248997379425523999449178858102429331654049154312623407651638496413234144457919647801561583696,1212806131288874510157441935557273823413058671134558716928123158204678356706229257711234575079359956920392863630670158598404635368359484711117836652824387848881894245288648035737055600000864978653748055070389493276617733402540653771848160245266366978170546534119792022313381239271223596391844174758537571410362707699396257759099659439262443043886000652418112552748205244444529055169996526959386489729798118544247811855309467799443565468535966313359952900464316496,280597296990052687417195366615727919976963625273575561787419967487182600676648098554808184088168609656594530000258432339887072207393142439566240500848145473133490974820508411113514387503878423832589349337003315620894189291892723274888711795135737026412956547395397248946460762037658424976304574970768236703625917429066017211171420855159934840888346487404690985414313471461308611400167087960606691369481568004806949932489870910746364742401913594905104464,15307765481378157363276790369260552956073160598782234949454817221670665335254009974795275516991841825607535778992431865158336229777659661742322176755455973232020665951742504015574170761392082833003258713118563444764824683116682601864166565140737415724840255247472630113662504800209859926544292441582792208190833197466017693618455283080114044757130563954225732392923314518643139422899217281771248835571653892459366811118706493112717392,3541635803298272867120534135574517026194547746938658088147546918144551357012609058819880712344118448309930191443184964873975055202284481719133160950815768288892757122076419745391280584262692289368794803303893468816192464639241965237071559494728448278962423436054078430878132683908643297872397247270897926258900310716947373344186359712370311625130414748542419141592994962945673605921049636993855878731631225038655315713724496,193211163752814892010970678111283142057150587356162427233563017916436513133695104109370837138806486580100154463716930447748260048315236832784187409004056133848116073360973666752266959510022839447547781749056719424004043969504880961370928585713240506082403071267139288954630699932919992163509704335287713907790900930819659084492882846972709176026629481492025366304571958296603407182056171768753779037442128,44701728412048333470262690721018985413400126772012586490372838604463195784746057581209616085032456151313354005047615438310941819179423913755810399680578793462427233220312569745319884857486991899046769977613185965205476618011385861549113943199292721190721992763484759104879785574605246162950723692989755458845747512978329881872595077116257237188033626793747574186390886580621281425807197095342160,2438667736589611202175397558817906660042143742898311256264239979368215488182526107309405400612335785800051355779468053322888836848686610385041291693142759819568189654164052204523604993607530404797087398677364232472820957151809930605195173610054272125150276144189654863013131275883384359141124117756110341899085014731528267584669220199267679095383064489460681661125957205897296,564215135041156335143436499554819723898836895629594070061059449008102832814008389424493210640600779236916584165030436860801258666806020798956522107405132632996163401609047044579416446214254291083378003398612251870307798479067299447716634700322331248275622524726509682594873843681106288990359944039019510107855562628126556740009970310677616003928604786847957543563344,30780314211509706652947612342597590207180506710737662122953941062925388334627661747953521815175982703988756996637064770785884051033971860536196188031394362295112128537797317104513674757908525204105406550763267682386547373166400128517242391017709902383634658889385543388328104669404406608750965420286318897671208439305168781572709635100920284983376,7121396194687392070780845133238588859972684867245603394847353366988070010125192271925587670795981815618774697680146490028815070186857832689558256034138513320542495603620689568093042554763449118362585903460772572347782197579470664133434681925721779240589324989106395516540713302655469216750993347572914710411904599646005827932698044280912,388502184510059542744877136669078599100029459450778916049098777414108121507205674439656537216883185938780755736360952639018429495928258549591120090949466087461038166375486031653976174174219127754348991940705400753403345452069456286617217374289002865295002995410317077226988868816073303833554507374813478822568187146320,89884656777257038897377211501221351553971831331380197213786631483577066666855268993967568197652504969304192513046886634284208695896207346666987447911713686023933205977973766760395612337883956015127587936731413182470008581851246791598477482523645823864102800665949818351316611533522179788895441207539404910672,4903586959247137947177259350138449460111275515030607248104746881963340127876572371296668629396718622262078128338243932008685955846856012431819041251803937221893862803387573100586888705352752500403959343824917435833056968498294177074876563947938466007269025739292413310616088586570678939728,1134503867372591062325765297323682235661089723658769355005674722439043354757045386435213545539281451002374657302760333037149874671531814393678749755242443237145011014676439084707938694951588975800398474223222655626962737171743290955552898936874447827902139582814174341552021712976,61891968760026335464427411658076389052094525226305743334525945825187224986921034233052168725574660800263142403469802352324420351789576267881177649316194271925164578014561552429130116370387483974993505474951046238580199079865607082273632645042227066013194661968,14319451964676494489533107601550851877617257118094984709894912097805411067874599750295890870223197583321020519768143345822567349227201454659850189303354686057924781535011710306522686330408931045751749912255693877433997304227991632576946885088204828752,781186472031119337191064432256303605191582666143829287452190758751154142578540024400223276029427120580330828037614708215644602692315424852134637571233601247831227692860850771141681256061885720170244339894995729557578254334460702800,42349327190879582423148111034463129846933908364054823086286647944833329123013764551038824991978001151724435496579464961694455034973201091849411907213531959899095745366481765576274826245131647352235743243075072080,3721524320189490404927097516296270934327500883925494987374968204932262514548361436284578160439592884807632930469631103919416899045195089990491911938392455843526281454957054042730114031002071120,201744243173619546100364101212979737704665614308031764239231410404908647829006070417567113913694080225055432349949929761771328453339072669678302061042734277232271166194856016,10936577336764110478996940164826021777535518944538882580645708380640309565020987929207413822954466074484846687292956262083898210780570632607493207247302736,592873045403767104442262484344447885926740347184037456720919737098806638737484342636202276275921165224555293866495574494233625113931856,32139261268686865815502136274428228760660055434209939426603938541114377859522157317121952978911609375923584927543376,1071647992580198731345446517507733228818972801222632213488076463980642831768358503350626528800848,0,0,0,0],
[165465255818947152884691610326145699214748293960706771006488690975186093588606175187343068491071284236792245516372212262540965624565601187158284738269818244080815143412748955629807331452099917758776489714616102079658572452241500738268168691736200984860263747583873202840008354351346677896744088452427473826426303474702357600070326814985193300501279256648067391186208404745416551925723981662524112308400681995382341443198830104123101146560153890513880856615668076226160630360301549400895051487531438247916536870885121514490446565643373058779839250579007483140381483546041040803950076527385072804960150035851190973780736530390296706623025031840895046706269494547299688202113024,38375477804538722428248940766863464967687687796280673162464641453893335546614366379147839511512723668194790693954284587363402354217123772748802407072151195543791729187510909522970059729288118233254531593365206336229132178427906881447273577285736147536489981769510004641222942343255644339574324859943307698576206952429424732975536311412059172739281808081979253658019554519992906992519743258319250897553273674496456024968526520228178635233116290385776858353178261371841963295603836377157129009179302216862860696042521912539529875586994287635456278390284844321610366461249266759518285770796808461196772157741258544914750115997062166877822534722296732854990947017035856,1288334828497282648781530303654563944318140159214215445042913993707841178337759808454681291754648164611133916999739757352760253035934709042927916755865025055653963988110326724984897636179846843547880445846858698134014647246596963879896777397155506978684275397222387590389543898657724436896564280139540372237283509005015351764960463206820797111405169727334337728575650043751826684352465449904142047411654773992411875786682792587708972265853773595766226001223573799182026409780237353194374307723329331391500019321104914196251403067016104436828320413711131068697475271589351260653759782532568671719878949208400821057102542817435011873615989225558096,298071770226213737063357736919332347973332851547655530871166273473121026809996208508575844863212482208291552837462135865290351337046378887484896296783644514304672161473741105140540670124531371967819886533193631630050186437455089167033187760930078494734606909404980468815156156777227792093239666037690943156266077106880451097175234202083766993722229489230360765557797170065698755193049267410364259315045698090797563906321037622740231713144606250767544296260223353839342725735710294420016579674961697301670603946375867018310589910653155063727777845812679074045492100194036306758869123800981881062646909140602930589307682115519336231735376,16261071664577974188473428303508509178523407876471016297982030778361158703740597976640772538240243072197588488229783967625536662901779059258987518283606829696419830091407880123618345912424906057506787510978008696660353474755840433745505499060753388950491978196148782242595416452883873713844791560320555373247377222871147522401671752678387072551079808657452181944905371560220474399397146903551944815050677778241671259316690246312824786476960015994370876148932557730864532899761034664361768896038355365075921745162339919962081744926518201697242385840288312742188282549803248634723711133918227373296066120913038999556176,3762194663703686454771165525370301123743167029676839175869893824321945551369142349722543740978220130736288517055536692312299748812538126574401493874416371930394891411076178011988125282012440353596523970105266062392399637195781635250937705431625112172965234119870102011329404401194659173194103133613308427460513818233012469947095643033907996855419115750931605205521830272671306982302864315047695736861121900790916121018616922853329498207685724547800933623764658997246534658365522248348544812130812609533610086255191733819253234986934731035617781982548778727034787496535962153741667332494355740928763153616976,205243579410923615486458713040216281589860896114178294643856387597167974506576804011378224338593541655188800453694437427542293137431389236142846589042100101200468168696842733918159021555633637444138715737422989155158450055820456037790607066507771623518856682737098268643244728546566185231940692052389742996974974460144077878997600280494398301606196870736958719971122079996801909488734693643721217375693559271803346812915634036681083630508545607793983598276554309538259448464561281437869191209035111129513977319259070317096004741299338334950695855322584550087740367706237823103123139334224,47485572608431202935720735103563449804683311746695831439271172805353729392671586339970794942859852790731237934847633925525382131477118983708304701400984520168091864535397807819014534250313112928722920943339187372354277981373201832805493492872148759026406346926050994127640227860736380700939047254988461756880234855702230708641090727323134504411927518409446692031296217730126355216204563075755710258647558158866921327090418653045481494821461880158419192189130016713336572361081804769729745361934526663532575093937001692960977730304041187524953911877649933560117909470072619929680,2590538173518429187732696721187067104524921523580885681645158005641186302463755288666943066434793770898208074827766584017812207143185445109072319676902615427925812552594260103158086325327898369926472402859351500224831102260452115348094980033288166146859120819878875393496627436329757687683126902559825119659458465787983631063627152923017801775146427582881925928223794868286913004646223008667450858764864726925769034117040193793110314059622041303760691417363040623205017814164573235746344142438411549400432290211357555372332963088753384508128871064218639536208,599352188685201944180966735710531560108313640962395249010060685860031733754813928709577490749656804651857027955169703011421429474783090696958173497821320535357176516730044335447739303878517437044922121178179271467550084845102865840185208915735487670633458637325467807548309596722783006517316329986200311249058554340436105086303634098081984244347034994256832242306233748296742865470021394912988253331769103446974650148401913798206979579437704342569606956116284097989012182647310802815626088239081193689211595450756349745766451316166562750991824851024,32697188617141353630888637353674911418743754831653965922345164208862693991146445679279301486742697432074320022768544951371667768059472105219245945963076259800998545922250281330191295536743137819451821285791547883073837015196150936966645382713262854578105589588249117107032785998807253764335265064356449880539314168366630722757484175487430934154430239353722463374168006647219635806060111898511307276934601630636008589897731148381613918332644704557230086519547103588653684418968761621806759608644552148532600013434943094972652458064,7564888161798449201490310050030502853439371921075766182669877017369897647326316153445832999522890816770638687045953078195160068674114500363715834939973052416503812814739061791570033762842120644668562653899385362990712441145348461603834669584991677402510421001077891099185222366816592858660442215386768598327479091079894988883476314822810966165373524644473563559292132193795735989532154316231980934411355173131094828594956626015295055378776590507803820188805249109209338076661646934839035762962337424955350450178551189584,412696540971204662821601239700144893050712835650717104684857360955539595805863811187364746736307534660989261661286649559307620598978342659800861525043635184507560275008171791630535396325331185136630061232637939337571739167856164988292280591818189109606315144517266048302896705655899216717145145263298397106436479285181919521745068094595739358852963106916913067238343575269491172575216864135789689601646903016791243898824628130481713836263471722080490194255107385453156265426615547790428761649077817424,95482312371392650480976979014429590125849679270914090392813112521464668259430396382477122401085414329192154840056194140440612383607971617809413030272389529567165569583133913992989806454381917840920671671079148535479100608282929093947341552862362281074980599024884584121611801614533002445896429764054418129152835260844846483827156902460905586532592141591075131123909880015815423594681986980167885625728419523323865784684802924890193355825504819418278894287483639305548567047186144309762068560,5208962670273998349774232924237430606475966091852148904598010547149327616252276941348108311750307619585055942107491271467537624940085294011787745459870996132742427590746811697281769027349935081381281444818431886855365902853441936703440945742706092759892742982567831350089426905023952733371687439111855095353207747265655507831084593580790408264267385307548042705400194100370463487952808572710843176064878289238914633879414698143567893556966330519946271745687470115442921552,1205156213918275529773764807657281615535163843931606090861796064574832569086431054193486014211831760661845732613942939552897345151436755171263405960522098249659043742383699702251977123000400290842110547833136412290053048712391288844271329405827232357583407859528929936997786789825276655803867753333570601912861930913447739238887915549393837365238757453644175524243457079677630172293827515142951245693827460087726373617370214896460788159738913657137616650324938832,65746352117356882884015406031821838649210349355125476533696652996733090097476848694603574747904320859097146761380954613565837192752014899632729403104670421391293724739640377674436042508601380258501147570408942284900078183213978766323308199876925633893236208800467912193888429332788952605482486852430354222788918091429736121781888312296234207768026586833746307536217544866145057493836397397511720978966252856338481556361422305950431949232279632,15211209949508770897566847802344180798500757906612020606719599236056437078961576167264728014139172233441415810394202486439728047725304142170294304742790118179336643638896605936097283453920307642826705655343239054823583174556266704620849795206296750086161377786043581768164916652585949876692741150324187157976390249409919388100786468091381246517669649043543930202674635514200295928226340338247911223607497163950690701930531487721984080,829835629540440589128890735702904143731583935641908729032132915506156884769494947785062957504994859015959816027202352779406509219586638627110614138002174447994184846771811241301028468596132408685847316855413286719630966670532021455418412240759372807896127697552812204927127339934841495334478277816802922240500025830046032733437618566114883468972391675852393987942399974067766479517150694885082317708177204982059088,191992461604421604626080445175739202145654584648048107076522760652855705531129372976228406497054178157938631043079886610000021332277427797909973155645103821666066119923530134272963845496975134820955770370646179847674170568198033874730984150673338010785431519787478436425944086592384167398923241298235656599591577291781192520305320931373695561373639054285248139617542869811519200362641985402452101812981840,10473998174462722686698576570921145524061597357479279099283585845682200263624624109560082748835758123577780292683046253231446976097054805649777976339938255113173929005764053814395747746074742898114478018806905588317321353307143856006189289008822342437249150419970906248909677965965979709438285241148125954306738565905064615430002434040378872776772287312960553295016405574104178211426384,2423285552909990073464275234640669273321254079167271860667783056601581305941121683247830615350854486248874234996759199993495110819341840412264243633692363699175342514153335898403282547616235416488453885756461064958436581698689289971869866341241002061475727722572362385443391887196827858287904498688421810183651371196320754694355625816253949571243713522356519766638028437590096,132200442899038216860963617012742597628250140691326790853585107779576020985326420635294142976483798047635667812137836897475519622738055922303129020527730296613425642845684028824364719766026682055411835950474254851148273687849066566810243541123186961662913128960159185675530317678788302814041027467432365551994815009057253324215571303356485961483251289690192,30586163758041197887533447030500501718772604958133968180655957623369246715646089673632337991649548984615733611328732610527904543329544544776387095003801477150502153950153150478798389360423553052571424612054047540378236548160345160774833337555256331688508335044187179553858651899326849816419042745232529345258914930260398672620982212457606067261520,1668604176895263519101961373531814957588121560977653566157208779267177830881442642015680741109528751296099430530460925604684934907987644839559798197426352224968128093755751870929369129675539633970038713797550494798753470811152702308414384574454924629457787728309727764232476365594066141273808276490861780308276981711580242645072,386051661270503738650035023573420768981227794473506085575243902543967462429757191325193172435442711777087691255209603672857982924435291240733244234200115315984350469359296051622771207101891885258709608056064322056924746947028974068183824890849469546154531088618506243329445670129978082115695340211170948041646137151568,21060745623058542264726904423754853503326784857902014569630445840390518120154336259296339713179695777763887996824609550402609140449251791122667481710781926749310501227590072509588903909420662683642548099107692346856641777633988741166287445768623489743316424652285681855849921137060434166999736651856,4872657007550800059471059650176931528460545302836091843356386827289568562207636083611986450471188735638412875607181086908590116605739210158687836767328818067888531638775945837150445538176681226214930448984671096758962544501468814671834297967027256848964665560482930429983543572423483854928,265823981709366782918440704437367225248518426147630166518758924982652988224211277132025430436092663038804834312672277227849009044865550652984512124909915306487563003157559585875376480230742508831429166068732211907966554777792670496765760514790476207173448045739107160144,61501577884928491052468911457909907695306313727441169150618695056868993960570831402470028526535060346718318889955378384450791285217205695576836930355914916937390592175605678441072793483994122299992957450338202089566699968563670060660533434475855411715947630672,3355170349451276247508818239969631474144743365568233221814142484546417100138020112271113867437062663358028340457623608373378530722703903192829262956767752783769128340236331223000125277803390782081271175765667404773687021888068923102269018192,181888975292431355981557570257195871610382622297076329937156837630921645259535998401605992133637066310243302156365497769535990929883337885759617555569646366395586961459537319393229605928404280875090852168381127685837951056,15983825246482493812067681096695310709691980708895878024347604359541318820440016840798001630396555370422461944268183251855549384364908481699870315155743807695793908424965060971226848753511991415608971344,866484926586967200447428148402182057593361784519481843096459624177202826604676649330830334443353745048239632582243842393956641305911232218847540789535573410306114397810646196773982288,46972241991576632973822788617801791453889015668079202119082075172315502499464450035136637868132279179787950715016553291753433292506843108783492386700630457754587216,2546370340689111146842348427704074833899624399966300134697395465485823705098821765067384226102376537292994311468851678860996289366656996892217424,138039012766388967736219634382158491277773945402362723071342272939813937697905195558033646900481232708895718350084563230789712,7483004887748245572555376280664519583960076662295018189261653120888950736150647820159486082860107462348880,249512491882824974913486865700160439316875487850660507913696687664054993486113475137616,0,0,0,0],
[8969889491488612864253751650274552009134567166548518749648272867539276460575782154793207119520370763226659164395595443688295008862745578100642698233614346025331434036299152578033051626049194978501930871457858262372574135201213661167940954134427321246958515255080844599724668650200076210540164827163184530424113571179468634365565734026747181790771874747035714109682038878101675932195392717666754446646656451842292579780472201653613637719478240068191708613750587658053902739076600582990937622257089376852700781549074331377689835124228740088330556376103985541618989903191500263074792210148094293636561264958846833324643294968984926083341184957893558685143040,2080338820292506947303537779705445848605211290524871486097256779713588508969912114606546472859263341838113885843549235718345647524483151520613552524019288053515836541522622403833944701688925425062816538198979216685233878003424990649947340527364897743079125026587745334452310676636476737009526317758644566002269987835641145745647749793668603628294105395705063937828434084738625411130783603203120072069435765468894702183895544229126944783527804324055899456187604161291305597861929303053347073306037624604588465086986454345118460425463575104110273798236482494396083681016048464997973740822287861567534018053204791663297094092742790657581040628928592,69840770997274680781425514728569808979473862399913312612438381742369844547039723522631454676276507767710447817103200751065735485701157464462867846927109834515694187070333262122193934575247280702305185834240116993037943368780309657482080292029684430936207356210853485281019823656841417647656081447924963632343918582696135314178920291983739525537944806790610029926367099731365397998647778272763504313372046895911622457649570985062900298399758734886081106247862420503197270804707943460614203428419510821079748553633998895949595065315180480396981358094098204196402590310881244333295741346071627468708136540005922233341578818097232,16158503041793051557880339095268101616148951495927485709012867084377315804129933283864511889229061950364592068920217396762884427973380984239730131503552814975535967683639720803779285427852911324182689109117511455022735699806182036713011885996809079425144104467426744380215194138592589052419688031843745350315593774220165353116284692762262759347206261016734140385233481290299325551130370249044090723974893250114131859744106462143234810977953072139999822588264620170302628443597091867064832253976779525903734134128091483876773241080816542298940089036976242478502223625976751454303322259148177243728357177922075294175312,881514461283895873668419303361977662195179433999649257408419529946270678889645872698025110374155786940484208937634980401094228339710013462182935835222674349232473996120812872080487794807093633419279986512232617381211532425269751443974453826519620613764428721358198679446648647882145861869127260075670446764322764022231704436359943143074878487595251488453570811208529040785431387142816254842700224772396451079166773089149395851430887935057737793104349274208694826007592671430917209108623629894988327837909982090952441984741974835826535192016177168281374244134987165774210715321466910977367066284112,203948981385045430474859747458884189972052411589031232091198297274559078779361702465962126298806461412014099095882244177326282544279415733391111967927874405086333739124897506668884971976222974122067457234171111105374017452518703617788889568305876676480101830367977294469143483587417717207832886873133754823234521681328614849543800430237182507116079922844195421644942344022476034265675178406494203910328497433353479830322634787307089393095965189556908983112708244722553419098769484954662744752101704526085274019530406561676843373960757348327149108676170181954074282192673791589595911032912,11126276734301226614603776807384883512091951560746396813380621110981491545204253311016714800588553764418026811481353347007232126421196807870603241569863788300508555595025899217606744600490757627716626709098287509138415434386380159470780177498966152854355720027448724439129639231030657346186834138058277998444465989104881834187909751761064771703030419990280222573664154275645369592545179352552159398795402849090011347498614605819121133485266693103416641302369359140448184666348403837564059017943471392021237058358392505249493794071421198395315739283121329855356038287440,2574198049188963589412869635540608373441065305644173560323987020744165929999105803811938999258544790768503371144995256780456715382555899358931822960111443247913210555807807061637703166735524592770632950274305182265228963477674962437253532950451760524064600997305544913416811559928064166894489580292275081843853221168034166388822468107905246907084082907775384473737107650485962316068409484951944643486038467290382017931645695411320585848457202357131636947917678989540143732826446563735034692433588998364603648581641804670272755936613075077997614657388942463056,140433355781765578853837552852037729959201388406195769225170955900814984046429735547390581968675754114971383661125181857848006258164099482284494623511595400235585435804887673549319264514224955935424205328695160224134565091281976961491651186772931778223411646048411030666211453720769674717752862657176261463733974332650387401609425959491371352141432970262354173423049989780721973414702572308210697341755058269921270363007729478692880491155750550297465218522663075095749397000204963833122029459588646566690054351940689795668832332917781827664,32490947252821895863918196125781133557956783519801108892709883753945734330133869719206372490017493875493155778415044937340108151061938258005635588391631548305634885183089895018575694260124769020224952895851449885118965562133306747119913420283773118810321353684031473230625413658989185650253590981315007316330075974491039196475805221559395737841455318405333593058513874375416882998055965651713344396717451372510253692379930342746336052492086185319343882465087863211783120710258424328178142414856750986424976861542915240665954652240,1772518146643648104541484406865179162114229298607252843569270751728909874019243834079650626764211055531044078217012670510504785112181237880134003165575699021534053084880741011448431590369385653472212817339015904470017279690035658067464565210475988334067400921793796110528068925402689834615802393880701103649154215110869004811847451381881206146927986190213166369724403725406682052581940235763122066394239901005901290852007250153444797409292474038254306199321753598113472132924383143986783100149836914646926233680,410093408981587639790554794995853401685208896680665142262720111719658848193742796051055948180850855469691087652379299528790979310320094040145446904120220765782134625493028092281805946169054768571890124778590498352582739322369740188889130878357649199383254845988906912931830013180030612059722600113633795243749324826038613061114359508949130614145627419276846881888777421071504060550022255329532743298786514399891500379222848976127434457069426918961306158424869110668678174629880305568571433731279032400,22372324314911654271438299393086210193883720174509911612570679326669428140193167548625035350433350279507190063793556006902582447070636936998321233241472648915519024274282542678282377389351389423143861799464392905131682272651923788574456223612743638448625401366911681649607277717455804323683890895212980127984801720471856228020466786983658320366310888976854482758368774948604799824746504004624854042382792392159318546337783190562561933990906404478806107934255226538466816169385922640,5176106525350173417095394127683754914985574247687896221005818553170410028901881975119826087273210142905661352352296560878854610513852817666846923415368020291889857106616924125251872227693591501736186301573696188587026489212677856827535301810058780142680720028638344336683414782196010217655875573298207154251993938022180252420815111533662806300628262583115274816269637658980015660025266072703520370622299312010403820069962147273239208514114237392365224382929686037198278736,282378432175348165947348330066835932296947266704998611688642566605629016809684517260462645226940502626912854104121283471269099988074205150511501459556788477027815361891021256231333745088741881019223515289801034717065046059387389349557231842217176404676457314108722773827825689548634771130113858259451153440481693295778059908179488580667361900565427349740898224888650927596635595293257082848855254404766152128418575503624783138202804014345311375743520848,65331649265729982270206177284877728665471921040112050666338756561088981264421739279015032595062770424750515821699295532627788853055614616379516139861436484044957534715413290964416770888472019653020394051495660516060411414817877707283051431801266051247053897478368513862501185781514286509323008615136299022692580285446506840911577997305366111268685962211421611755768404615356865501912316404985921251706758538619917261220554376689728017637838928,3564116889931763839739558838601352869550036405860966758209936605224075106730221299174077490820606491870429076938069839475841542794470304135333999380164366387876166867635100228433678180145818015705645838377273609825931088889988737011127776451852599523476754781276362477151718425888533099898463688927436765246498252749476991575884615991264904229144564668231874774070169551351260501183249409157679511357493324087311514496667728,824601343669526480864857820694920845840719469575830290128371426403650864263206966877887191331041615528503897899375483552464156744951213969706429017546610293038413855493671641120889868768420473823963209400241363671088836934253374562692119783055509363634936775510241597801550173992888674659882121665469779739983036289628604145317230258743185142412222368384681588845932994865441184174000593208332710276853097462501456,44985479617681096310487640581858144620701341739893524729079338236813552941590338970853676616638657903988932509290732266523614122352846366419837860159011615722131135454464440933288505656462738810778699292492718176513767141488443890437856254253305287580189562348533500587778666800238848627031433367120595842843683538455152952460966003678643296822858242124437586360784113674901065975548433711239248,10407932198617684997213699557124400840466871571730027555109196948926708610902088131105916636297529834629501909071686114737106722677571800866694782239911348844838983886841443468659410296791577593610834656800099296408385462803563717748110790097922454042625338063302565281954049750838551451099288515673061317092709648857444305647993730404000910042202864777573936080637779166852648818184272,567796578768084571271994514115598672079421519976647397564779962265914186877786672513327887424345876840960149316189084871061284331682510664449720362260740206203852578331151490687087265884538180416781268033887276867493692850438761074596882020647168268814974476890560042185278258104863536892258383874847972989249001086968644960115625251696205402691028287615035872645200,131366573050887401947620441102147969393720127555912842522621957819932799975855366658534205976026012176317361585754653688010027920957862647566394299821085296652074549065168575412375403170822145830341900129323494171019493514214927357533483155590760803771651002922515244460017222485176804671272677674824333297336759547158325477803875999040359403347255996977232,7166600369734155631844795388774385258364609142471491853462984101596611629852053440651007215648896577269944366139256894121019999065465718536502261703470160064736649292177433520993077166365003644670245526015593508060717914263447346567540805640468733169594992732188170893916221200106804457799481168326441275275167388221460893341973413367888,1658079259723283366947631615502431257621544615189918176002649908649751453223915833962519576492714727960420393038832611585712094625936116309333604589236199666957174607396670151305335357068749352322175570162694539812314205934722109767342448277385900779535508121407345738136657897923667054748339478450974195998317046697408850825296,90455213680411582520435828871344821318059568165517159749078279690376511194558274980472746470404286699839974124482025338352490598825650657679642240574272475464867582678515195896496978699955440643417339179719255924001716430558299255866081684560798658795971110326857447972731811749081083291999239184695549759568,20927902492055911314063056255975121528369335302007430515668036295933897296631651505278090966504612914212535211362485238001135119581798275098518935478687082441437590620872126151916369286105079696835679431613862033604496969802667581008373340613615718523965369941899205269939570599367258321878225260624,1141705307934232509503434260873694312784652112757462833101103753308611951739660550676440755116713231114992524212737663543511754975475473373215142514910558037933486254585765253221281071441799048212941496110433896696271743655432816947240910302210845548310033569858709336046269632592,264147265668164720368982594768442734065719350161675679265911393435449189217073241048435202443207952787497326140709493979896635032912670167856152059799534523990643127592722419481407831215529140101116999247304131417567108078781046008958962193602339278296023849177879416912,14410346923402123028511975812277847214623942325428534144192455761411378812470247841273270048401821161636050358777725134215837826959613366126633228763464510052380730369535910507813456952890872070358990009202866349637121294843862493398100376758103576656,781207200383944710265723743395878577232808216812663233495794355678062403344376559450721997853023942233842836235720970118460944103176745909014325838584192853316915105615720556238641458186394788590907769682448094014289874909630828624,68650006698621449959353060448863773174685607378170693042798627832815418483394625710110269428358303316839084547309891217355246317547269682281591795622258840455771523716070083394003502434656453879079509519844249680,3721524422167985025746380464697206592401477484647558336120006455271263508156373366294429046545069886468962640101585258087467191491711285025129185423366440640346477853277017754245564843026288720,201744243173619546100364101212979773430242590891117019015924932238721610573875864172341266321580770769137018266386761050319627535486636656907611919824731240596606868968706128,10936577336764110478996948482835104141240961878066058344689747973156131333760833373212793129662439997816247180960055002082160030211910319458138779513000016,592873045403769041129671049819457950712848502929128278598931487438401580319931156879952136740072472522683191236213416905507543746351184,32139712188862758459833476204171934950010006162684997491305659056393800680571958715216680457291857932723378906468432,1071648008494542296458619066479965169517239684437229039003203422075490092274199691930956614078544,58094154084759060040462498017624122862907938624420321526400905024271201341520,0,0,0],
[486258683681342535068281815234316878072710940627140110495607109986422581989264760679039308203053919214183494780793996807680168148053932920200020106547223452418001107881628319289679772605898109904725804911621839762737414198236774786305710473016765732780671008461109000832113354246322818561256135729084359608637067559908086958199312906686323216695658707289910114303997162415802874154389279273493767413914814559796553763530290416658822710029184622581769650468730873383763868213452583423699744454595730568531064929111867963575101515200351187246403048605128315334105983243931341267694932624251943000218376695419012538035117717735674840354816,112775393423353371454071542745101167733364025452979784760568344955614166108033835612703718037731734761474238861960808805517781994755437272417951243649180458881262585501031089421313614736990873244787779471617375009705114773812513053274320092498038845109415319810491632089637628341849923867871471599221085634711757849965213873057686170147090083990313441636056751670479378950460385036958280841226484346745871074386562560391028121123778827648235856829275165085402620677226294294117644179844220446464051908925708852333158989178759996032762189666503419354665890047199920384181905336195213611181514246742104673753171148947092497502288,3786075782165390948875208455954796909010831237880364793962037882073704071232338464057508573407177916264872663342768959374863974601534787688934501446433627967437940662391433826528264985002976281738546362534709413594980840837818167326214393319252432661755624970759770793179761568796559518897911880085894858872278434020708073479302804711397780224499355649162296985619661817213472769952624151196008388588342660584989618838181411336645730428608035952175369116555655736458740044393522840890712213044784680627302228367769945484343298623511660954559071985068717665942583916497963534799293805936552731456495290421328,875954205101282907363764365522726700581416261772820534154286754140851382342582874403143910581340570492721139389807871818219538139913264286429775781563827667638813170350698669577344436556343638401575931347196589687766917311616246279301660200220451070525067822579247670478291872052063762682716596330434886611836067534624396405264033520257484273508270204664196366126348112932538953397151992659848121360418132217683478650891102764528148022263725869891369632333609115130210775426749249341101824396738015674777364814011201261856963031947881625427980750729479264305572958612284914075745597888921869488208,47786994700069449722408017385801365969204552498221931663308620198035989715299998035017711542336100210230188117291836333186049310561730464422981649962576418076550693150124711227672089759249816975140468623870058396193549029254548734774527139199693903971984105982860108080396578389271059940733276656257662066600519448237341316933643851941840908939109643465855694917145354360778088887254738618683116327628591050002904263842154857564624520442898684334713026894105233401024419481420706768978205112825804407273242828996004057147383425919287590258505039381141640002951998193812957565008,11056096434693597940663046926158352243873130471141969654539407418424679117622844857461225030119577326807590514263918373106820747084226115705116609898548676800107570367912452966382029797861044526978785485240865154523793529776925864779699852316547242329919345167273271681175502333995686846711231842546301476191415035200819896255431818302333776388476738164608736494928187701039482127716907312186655821039114781776338960850272654350389094659883243733459686143405739391191643002856474795105747681132863970213395266567339017987211666615074539986348176126094846789234308681808,603156670350215674315741453596173577132849377482404392595672515603059273665205654248997499258786421958671259307264107981480523360440227236608289223849805091982344902494099764516893109828996360811504866028742521713189796020046472251507006350703340083298606857337442463955908728642972622382177905916852251203326352595748059204301994959638567379358633753314468664957431790474836133126851451329115581128433620495513889733319769281562921054940282493895004832343002947636297369395411878269028315408563161241258760703227586092306998959026846044313736974416,139547555866931086448246318779543871085232505798897531118723723539158639906629475554161550152810913740512398139236551222722979632472186965347730100954972215320806488059516369461575097042092027117974952804671581993772181398481388753536913864379573190598429028387927675309210520048899826394289690509552253317623211131654390771643894448385337807722011966550490430501668359104955195697825639380894782221283725349340248366523817259716597739418130579119113010952471975357913425935159441726301766497057952121942550647749035901041449915202447347792,7612907471401000775138064602779902382461297053763169311533021789245003366644134391610843915142720968342134982651956432334311087400301376641367877605328783499203598847571739999279654923079619284791858009126201268034284731609232267727043786513959688337444011474128357904454629399803541082522891355535626536115018609353560449619869045987707441906812041166987006650859596026694536950052165689680594935651462789689691323329042472680462167158548661237408759908858910629602821413142869077699439011815393122549936244684414259280,1761337779881071579058261134203174815848323498171699741545570319837401073269153980874883354811472550171329850546755442321011884480665092849373448940436686299250233365221786385972237233604914249735697327056967527638491877549121032444328663307590698080440619164136583395351566856754467561095621322014317213364353310536209199794100062990093025230053725392898510802641984543101152927024268199748886103840305522914402559601353177883743472768130084746325367829323369851399591835473076445905208764597857145360917467216,96088401268051160225086202775161921291312397376335483203841690196548494465151757743993022620156144670668664921831050087809013527446438402830251183449756712013736721128767595212083972576194888915943494413642462737501562225334053442632929157482838253694784403518517002750630024430409619840942310479932185281602816839486181505567961954612419571578572159091804776472555583327198766128959873194371959668376442971542166179713858066733979944041409519849423809133301399474241112897364031855662207056,22231208246991189774353285090632175590342301705599317884261978911576948189043997875991538726046079707233682642182707161820073334542428413533850961164845155359166320186316847882732123903621743034791172209890379926480412718342677369687934267516790198608451201741422859468055320111619302091952746307150251723767861446203105317137276958792021251142078623699169003418957779608941021328210103020786393403380798742743576131790917607869398226582250534286053253193270808956559849151712464976,1212806131288874510157441935557273823413058671134558716928123158204678356706229257711234575079360311207834505024727141830376451801377584371190059239063765078956522011236154633643254628321742973536763595595569309249931370630428935352126540762708326560841739700923030360110422118166847100231706108173025721388158411637075822935085528212691354159753791414980664587970310796291410750316841927588321582751864951858382897115661924582683089327727861995933294468860481616,280597296990052687417195366615727919976963625273575561787419967487182600676648098554808184088168692148574363232434981120969411415574068083421688171598136891454682772011374745417049496174323350345627649811728481453022457696264464452781114588091644772743040761762541476303644952152621174122891000687842223641722140819997644165234699084992696886839818475257918892904658193862425604902711911932374300834060985681281951172720413003964937934928951798945288272,15307765481378157363276790369260552956073160598782234949454817221670665335254009974795294634044245085468781924279199118660922976759215295278004250972749069997640211057515793632211701404867404029565861831041280347925006235641515040617310029531240108274339919758838512099176966393945167537280028486140496636986907597563948392698303758555520881824481291068681727704105142799989006026560388050138672953995569194657820074626429622999322704,3541635803298272867120534135574517026194547746938658088147546918144551357012609058819880712344118453167608784722298803292574179247383028768421177630756017465371790070323187557956759620213152788959094983462712656492057701334179792202949960892489837847638193921507812723595210693248172296691042604295187713156391081381977011634393952998674048484363593157336426038863807099331928394487303629014855117638764868979784514203029584,193211163752814892010970678111283142057150587356162427233563017916436513133695104109371079560947189036458121216684670629799930687565951225157629343436958227512318897838011908897879678625933453137849802552245340714100797996029525215723713870778061275753926714420793827131277166380228272078411669089204048325227516810823687164790075660112924240478737221916604738739137167718521744429847453235512899517026384,44701728412048333470262690721018985413400126772012586490372838604463195784746057581209672265000217165317996525628556106862947387494767731002744658855167037797302744303903283109142775124065262102796784553500231513270418277550297482002306824549233599545448925800689332009311854261130237051665495024834115391060411320027154129083653248627662279056854182709305575654507526668734886687078257265741904,2438667736589611202175397558817906660042143742898311256264239979368215488182526107309405414887770144858569304680230889705137393506107020263832969048741471428312293343990148664019699048807165629443376082975676327438503727901831146615869660892697382229556890239206037084596139448681312268663527545141985584521387837626198957753590251224090504648600704281991578548971304991592528,564215135041156335143436499554819723898836895629594070061059449008102832814008389424493923055243054194861249577165244829699318966077304470456789302688273369122353057353765790219505727509704825700965736649701205792744529181111220116987201698128509969126711662323810185392793991325339815942773728316151936921975675719510830666986323309703562063731574931213459112857680,30780314211509706652947612342597590207180506710737662122953941062925388334627826846040352940672023016183142297507774509357269281393171368578922550184595326068188327149174070427825464526091529771430911567096365938021936166589168836627415192639581496686648629666643050149150579003532795714289293321203084822266600867231015674646458592624218717032528,7121396194687392070780845133238588859972684867245603394847353366988070010125192271925587712747712927137950979150001151307530383340958548903309896444945939655968941793067893645692257423400798806948652914966912590494134977529671292432539001178278059568244094618598466283525042752909227745589605436675400699220587929045131668303438555648080,388502184510059542744877136669078599100029459450778916049098777414108121507207768038125130451561382235469157916331393319830911821973302089290488441899128231881751586577583117125086620188425677672203063628190834693551378061694526154046908626717279922403331152825623997810153620545845271208421054791545360132814669090896,89884656777257038897377211501221351553971831331380197213786631483577066666855754173638572086450322818063426699260242566660018018107663391645517390795968239455156644188579893744918972961461340602440027131703686820495665761164555512065369592198947029782066423338535571843773400311679291607049136996974528303184,4903586959247137947177259350138449460111275515030607248104746881963340127876572494581725970553643659178369727956598013566277183529770893271839438237308711459450423596638253201629882768536478723540081068534600595352077711057465794057469413268814843325429271588722065202548498058424660267088,1134503867372591062325765297323682235661089723658769355005674722439043354757051538968145349388481143938075228070520406603254702174502889051925823301221271851444270459683502495028548173305777852081652646929489650523659841437639382339582185900770361265337406954416623505763080605776,61891968760026335464427411658076389052094525226305743334525945825188650801827031451283293856861237578522443698952983068506988785131853412227901041879484078087472853535924287983686436306408674880781882305705936526857319591429112954585021813287008209113739169872,3355259377048761174063478947655994470401921469450465946526048511178669927013101103440095597617705925231225146391001747459204828109322765366565403739945003050121980324808702956823014478462438852813464114892460685856999987713593765441645580368,294849533640760055859521923945380986144436778771139430924474835514638153376059051184475662645664682453103345319008789354832176624397178196552954186337886722118570745715686896431615312407732046074250368473274461289425670224,15983825684476793103798422086247784856919947898641628207062043274823703826016457433761571466366278167053224760731215503893420762124765212005399016783764177498535084880833383230035616021146844378426511440,866484926586967200447428148402182057592387035968727239097528995758472102983640084475376187978958592787404997995537520509002252555774495795653211340970058511759729161663426605612273744,46972241991576632973822788617574840121416144610638994682059053164620454615134392010594197737592759373760307322517744691360974068299271302347005102116766984063684688,2546370340689111146789507202886312901995915804876913449964256048611367230658074283658598806220704347801022785943704294241406667523050461281390672,138039012754085911350441293893554082800949379441071776638312407396053152098331200131465623645100446360336634058205080795222096,4618476350537623587739124847018081415297721745721081710197967534177760094616500887881516774740684612833360,249512495588172714793856007684354193293366162827956548410318090179836991710222724632656,0,0,0,0],
[26360136061862663969946827268717869166163679681480020664300707352929220723896728709213750608655593309503976602418636593777599109016613824617738089678421637016112144930904551440660638247118062346898359141700624191556504352816103796522488344134273768100053205271099496721793381398889190431257628369095754868340322001839123376438573737614349396868560171732654031973019771946202954542936890444144796121780992886526957643383714493258062147738200776014295091636323031455348514659597902093352382962506760440598081346166059932732906316479195738339009495840495090914960156461924284413230375614438152247828759305404718284541952,6113566327625359720400007921382193827020873683554567704370315238166897436326951564307728684067999426643546322858924343909195974158996373456801149491654667304864789392956951522728557929053519440393997024810265482781265819273235477748118694448226987363368600717074731990682098593947058977461263772546736863241945204880770324435296050909719881580150517305522565678255337756969388083453074763329872988163960752021654360154438079240909479437917091678424909484618948549433870177738329470783447213130815150589639914219619619438199787299400807297000401156125188220592440849220230543730089006314001726460021590462544,205243579410923615486458713040216281589860896114182672539591613070786381815159867342610628749729872125207847405085771035877262324743159688371368868863455759529785478629628469938673206130861860493080860554804387791630242287059904484042629684061445836731659015412109684795816716808441468609877204620571916511143595775087818289646548765346700513050740122330265238771396296334067033234996842031147675887759095318814635247420904124362633698202414706509913938808152975298042992846783685828978346685299990452561171427348104400581685489270039957129065573994057247489256312953101042098748871675984,47485572608431202935720735103563449804683311746695831439271410131557081716831480349378948056909299828098779832372636201669458972649487235857345019489818308360192160947932614151696685618450862430369674186195020882781385750788529815210077674696319785438960256212378805051957770050388347629335440764016835699483152205645588423672290730705250443635541131123377581945991345260020964440356508064582537532507163349428465199953455363661964902687979683527418931308960456466291913967130700824896258360054949656103838191777578233281464384956483024126772799038645861083219384534959666499664,2590538173518429187732696721187067104524921523580885681645170871120449418786727232070886902007977751291762818125086693617331672348260690844804933071853144292855471790794001002892961446928266033273048012969158809955681084462663935008744318065615546037163726050760838254109057675793199552925624189726828867192641157805548170468435496780587824074740214208407968036614030811090456231591245033335931301982079985450261383215139996021883696711019986836966776962214145218665212724852559497916730714722419160826892625692575167887121236169573295491476224023977067024464,599352188685201944180966735710531560108313640962395249010060685860032431193842285605781626171903438594109481773234292880499476154045866211810152898945083365523092643745967358913787124934029265414954246195574215498016574728156145292153091754132519316401009918655346207846831923962286511122856533031279110143206764489037834394532807406101461628298955031872481360085042528906627516146951156597992908816236486362253100626825940645206572413227887341971951415365830594062545526033826468864399257255665824423802524323743712839248431632976006925040864989264,32697188617141353630888637353674911418743754831653965922345164208862731799391931715589122451887583453379032642341367767594682769104469899953973180138135106461650319578210138820374887489849061650570029065665182347352019652565826183138870169551034070015499186596585676556733341836269599120229112989950760823951080924864310509975260763003259615122881630284787979646848431629945328572389210999215549396697875068348875412665715378070301904851198117215834751757839383493113397094476486180575245625089251375032059959660251632533242908752,7564888161798449201490310050030502853439371921075766182669877017369897647326318203034927690814571030182241684772137233130374067554331234583397540566997999335287221955616080135271741030920544536919470626674227397611868556168395261431241641019339424719879391602888364399778825446788096215809589544689352090838875115650155100284950974845538465721391092116102822853029058854847522147460839367799915231747730939097234331449282912090525398113334162512655867147597000456930156909441062124723840700823049652495007173332998033488,412696540971204662821601239700144893050712835650717104684857360955539595805863922295812205081142667631256337412495938302219071274721074633969653987161868021523781463443346492372761802936983505530030227172872177344427678980628475893920947701750609922901345397461463055725437666556889881230921817666948985768572580917592306036895309097188330667966900897177570588651999941288633019247662384394942702395111068822482990489015521869243454395657654087384679902822117165224286310724740205673802729279041048656,95482312371392650480976979014429590125849679270914090392813112521464668259430396382477128424286420120641844365403697694284111310189494799855817115990808200637982362564382164268950876819935739803630709907293341932003323489445340457671668758028396045377544485015360432701604060298743710679250245991745252509337664726969219046388883829421674318062259812167760883766801817705406321984248180990543874201523142487618503438423304284626460254621740147145301625998459381123163120065842969047781609552,5208962670273998349774232924237430606475966091852148904598010547149327616252276941348108638268689931091752103749261396191449478726249317104497314553238242977646053440261126027360824823294622798851353715672436312916291876222595700622398633436690120308777013028503453134702268669410479516641578061512050917218077984428044276217840294135385580835390061055950072900432305069871460614806112153017884462061152799871957356219010743985925587179627248803234936736324936386258931792,1205156213918275529773764807657281615535163843931606090861796064574832569086431054193486014211832131009815749792343784347609956562280011804302944326136254162309172619335642482356651380960877363991049177683938195379727445225388530671610426876597967256663814045214892023376183824240516478896878761227574466896153692816324733764580924847994073016346003643718394754487441647392368734338928755802462084333829332572525426037328032193571792121496390880959419526583160912,65746352117356882884015406031821838649210349355125476533696652996733090097476848694603574747904340065057842357921230571833726347834736383062853150341287471742828170484396602647316812271818926715877023859924030622336249781238929189564672293165778502570085274718949921226881177847695770861681546574235592341923975427083296404209525950768444632434626236288769133380691469359565260502725244912717877701975217444263613229244658144061278194448207952,15211209949508770897566847802344180798500757906612020606719599236056437078961576167264728014139176705340603201431481164615327530160812700294830765727977259674853141277048770841980729263006469166413903258376133241167995837850771882314108008612166081284893012432398279901323194439974002287429318983581534392719407552648166991333234567006959001209371331028389419051783119498853780448433237276554223957784211037035199423190211427635826768,829835629540440589128890735702904143731583935641908729032132915506156884769494947785063993842482215694717337269243084236631102484439480959362069120187358687832952431387715642672017171865329845804765792859139535973562401660256595095790478661906911974447402673942849297797491950006547471625774504616433954576755591167394241050272300176081411502244656364605218651977490613470226571302839011235660693723631300503408720,191992461604421604626080445175739202145654584648048107076522760652855705531129372976228406497054178421273915246557102703439916076070952901203653733210606386118520713143786196573212125361074632560624342025190920890982687549939364653095081946436290380624499416010868189257695834028248263929813737974473489341047836321379301018031518207011411362883996991763399717266676914897501689135723004787082959833272400,10473998174462722686698576570921145524061597357479279099283585845682200263624624109560095890566338533068443061894638094306508580681798439477758611332322808920858243845738083920464990476014607180811126180563746457920358336817985170811800990213807187873614892531209680680919526581988001394731235944113235514473241061832321154774701778014709227496079544696600398471345620477533171726946384,2423285552909990073464275234640669273321254079167271860667783056601581305941121683247833660873009319098084545344114860871328868024996378699862810741263944322383875397923821965533011176368859558431095020143851139614484971283604054232544646694803166983468519839510600487954644597155558606811748698999704322206203990193266514118954144501514402142804047439069023822062774983331920,132200442899038216860963617012742597628250140691326790853585107779576020985326420635294143750356645310908653512359965844095890156913247321616645314586044351386976862239435258667584652561601756843751566434620722138040227974080904498323046194331068072523262072550589995375707412469103216176197800638966990078261679711551772927739093795267431035857456803886160,30586163758041197887533447030500501718772604958133968180655957623369246715646089673632376611724692234260358172381912524391395020488776236966078392478194440012620454937179881738713983348799063018668707799776998242930660925543305780180982557250881653121988340897642193768632368833448519381734471905655432934737552244430220961628829318199443880948816,1668604176895263519101961373531814957588121560977653566157208779267177830881451592000901516445189459950671220110871885675427915953670411113860310099492866087919979908661859004829438021674063547003483420207225934751275681189661285358731096362350960023199449381246657353076213556110235355846574447366143643956120132444973624996944,386051661270503738650035023573420768981227794473506085575243902543967462429757191325193174709650612662016448807921071404792359501669363885465110536512357548179745540364587575518042246581666355826379022489009625549973047273315942296534521066900274996213881346309636141403897542178084780311475721291862074367489340617808,21060745623058542264726904423754853503326784857902014569630445840390518120154449753496737768687803053857937133176524806510461909928737939258705456811093336179574748908513785919530524301449833214403038627999225371771816520650540130558843196383881664715742820386620943422967458008129257365558237869136,4872657007550800059471059650176931528460545302836091843356386827289568562207662385254653861398018897922172217640275939193546186667852783741764262987175156615904249751146835052105742709362718660655433182600572539138381953802749208879948276219930944067733702840698837223120350453179782280272,265823981709366782918440704437367225248518426147630166518758924982652988224211284093791056628126106628538821624202170981993890541752314083716016045705718499740586102092940712647235423351144268934557937153466581327767267141790389737944995908954696781713414788545793766480,14410729294021762239917205508166992108733092686850014332291063167622227941669065193805035185753412085273312613610367153615847492656845798339605979796390630697276103116054549703725929445644941652055075580457506392439608559499010955551508748135010939984,1266369104227916252499779833540410625750585097161630924476751997194576042603379440760018269570582318081310504784467687827916917423205809978770763542167134371233219769568377487165412748514483987518903127875439203350726453596983145552,68650008579792641251772556236838327312915215514708600867130467572595726125290575434143962385096633714589568462859271402928428316063678624456100989918736159468643024576025768273116565523127469142606873454263415888,3721524422167985025746380464697206592401687799994115663235154808260039441591747845550075983921870310223832262009856546974141220378380236162598780570226535897502651245971805701418050409418994768,201744243173619546100364101213028741287751820017305073926966548997955522680172608270543096445323749641237658435079605581492177797935370963620922559985350406239732487461024848,10936577336764110479008349700617328931943548618098273192836035720267831016216161747032088474787569265095992738800889916657095495114065044165837364990850128,592873045406423594004344391849624305682042393653992076749654282135696057129854769524128324158185580698909127837015602125413875499414608,32757773443286182602750711346069949235812800352511302212321741220413590430604068620188497396601602882511940068062288,1071648008494546094439146934737425951075470203099084249931356986282113939811357177273235904148560,0,0,0,0],
[1428985839264249479049828567534380036473480226563455712794967729336866996868748942999902314319472953558358538406172766255849228550447279523408764157021068602534786625373546043797365586625127285049948125357056383903203643617573013401916422114225442655544473972848324009730999696452120874574921877375459251170086477917887608629815258434126617075291170872323729018541056459202444206315441414776321175243808995522442177518002630877265519479567917622645503740513678892255155164340484145348821681077600600649566631984171577621738281876168896079675683140715796560862348318623911924546159773251316929794048,331417094702282108539988666236197826187041657141977153633268569897361065382970148730471876165901461979234510541842867714580577937746591385631954182502623753587113247329716424006396521961333311218620574197872557272092070103864881527222350374012142379234172003697372508293521981456798685276966287709270049144911325042027598339685823243068358948427473118290808059847664572744064706580188379912117973558275836437400465377862614866283400755974703480023037286881959048323948660322168367698523204160802139744839990772034959121562335259390591528426525905427963099118676999311574126758717931130960,11126276734301226614603776807384883512091951560746634139583973435141385554612406425066161837956095661943028334391285376471441514401427668355679940270756473628444356919989041847212393902109549872357601046110662232500260664572574341318771415412295128218492832174923343971829334947867474841472668491819523318593003077764902328166294208570068892104394009429821335423898648089232462484929420318049567275261443417682101066568638263684525550650849835089611241149406378189129224754002466978983857764088542637100313568821998333674031091723181840815396109723088376483658805022800,2574198049188963589412869635540608373441065305644173560323999886223429046322077747215882834831728771162057938240519535704910526917489059715412530215701597078203919209722108280420166090366930219510581964584620966498618001142252500893841753404102367678726016886747783685626817507798434521802560324749708570867074754241797248932170439722730067375768455476696318077696866328001835848920156446896161623277223079921185197417840343135705261106218064686964877580211224814991277500460302442259627592454693899212065071555477005129593529777158070384546293494286572851280,140433355781765578853837552852037729959201388406195769225171653339843340942633870969637215910928205883415727354983636123479687833759306842159032405358364615971060266924456494640896945414792185042774427814759827268095416177605141929250857807995471841884122034063494050411445659227549300674061087556016364820011467810483320751873211874860158773658441202386493522933135739358707842131719646820271508285797589554237445710673523733564893454759140206415688918848552812496263508902018403972328649464757636219636856554799111262408596989373295104080,32490947252821895863918196125781133557956783519801108892709883753945772138379355755516193455162379896797866285172668673392902243351211056947061697218529395477995278524350822254531958543554590296653164840943475423345011069307385655861489452197745552981692565491059850385525786850250430427467761731372603350954961551129485672390670144145161580905606284092766449134617698071024662550402128328454334772238173629396051554967512079515587118521849837171316044641022565659616273285171176354890193430854159287949881199647815231389333196880,1772518146643648104541484406865179162114229298607252843569270751728911923608338525371330840175813537761854241913500149804377014711919351801150509169638234402641440724151857749145275226182778786528637327526350655264917127282787414175954815440238260759703899061597198714281537153924063776091954067429189982171274101756963849774046714728468794202900176819325720543811554325764805735919584720817833986978449479856270656629244768181895519851623452897348344457135461856994360188570486110732794166375338010040438100048,410093408981587639790554794995853401685208896680665142262720111719658848193742907159503406525685982412362828602186441236336962598342614565052841641421498482304254667498229395111792294798444229138890711686779588395231920632433203349278933728003152356545292132172545926891372115884404359650947229905853819232333045137600923697564072399479382254386172123851820478091578253018014329885339349930201397948150904016592238721435911488111464800746125030015714910754120778797518840179450029868914211727965425744,22372324314911654271438299393086210193883720174509911612570679326669428140193173571826041141883033922446653407844517055705946916950288519256639386924998643678092915287541512179157754302041724837566979629172480330985142996353953525621015313018015713432870290295254590304634008182502900843301012898965966441945466605797156820720526809188776161004620727090762071108702085534807351300204142211563231468647619701148656934343540468614511869852558446620327618359332022222282337926398349392,5176106525350173417095394127683754914985574247687896221005818553170410028901881975119826413791590932703917734452578243685390427328670199551796460420692504635660749542457296073710700836904480043431271149225800466990410097787382053863002807720500615010994953987689288918980790873163972118942439590367417154495591936065927883558420961300195130351957417559343121341215299141710107850441600310574696960914939038753964915211839175638060405870935105212914596425295448677177888848,282378432175348165947348330066835932296947266704998611688642566605629016809684517260462662927537475556316002512782130774338783616917039550323656956953661903867296104772844127844519695552586162457146818525264485956878040294394861192076649240329949442587234675097635131050126902489470570754586724354382577742194020501865336286394773237606175069456282772370550208475471649627116979921847778025130615008419761653710630993220780364447467304939417285203857488,65331649265729982270206177284877728665471921040112050666338756561088981264421739279015032595062790501354199232763349353245876838544668687027683011053349232698520065225065343121691872297885184160543490393789395005747782276146389645265752793383701302281405304457915672132667623587247672452145883806934500444467411353118964246587594381191999688975069148406601686608860104154095643343317385170384674577107331638356860845894167135696481609954889808,3564116889931763839739558838601352869550036405860966758209936605224075106730221299174077490820607533027644618787013837696651862660810458576500088769276805379596397573764208059497478302779414661759152866582881566660814472268855689723002238350186042177064554897376854183839509096037323556244773865930960712678506455309336933542133939794977438095920901021992971792034050229427991058322601313494762534002944969503050831282311248,824601343669526480864857820694920845840719469575830290128371426403650864263206966877887191331041857950644603175601222978511095139257306021000652454868029153713036615201300587339561571959254129578269354492344879088878747153198679260686704393119497089313836982377933516382469529298177657806606339891066902469399037996665467879712323564663412046511863942999750578686066351008465412040953261712249685243183638430879824,44985479617681096310487640581858144620701341739893524729079338236813552941590338970853732796606418917993575039393228079389334185254091837101565500022402470025432586407780125431315574846532277938566479457638461364420547509776167679941987726969702605930650589281655991468220802810732917590394198385200035459694660855379157922454366366244144138661953237826584208737355395758384831508154762075836496,10407932198617684997213699557124400840466871571730027555109196948926708610902088131105916636297529848904936270346572902358197767638150473966756787083025748094293077224385885436946880739747443901829690349891096352941786033318795982894269892584803302019071971695214078585354734844195126218546050114002579994582908780405083180863982550454156550170724868450156919572033474841052654322323536,567796578768084571271994514115598672079421519976647397564779962265914186877786672513328599838988151798904814728323892867933852292132090231052612632157788501817454116271854801444257235905788962217385487209409081732348314833548680204501074245343913609732345464451479263794491049440171207756664224955867342160730791887185283244936353542235664974494042104875403242181969,131366573050887401947620441102147969393720127555912842522621957819932799975855366658534371074112843301813401925923546650059033554631872952539501367351404133435666197608086510814312816981025343371842410644618822403325482178358997990818547294475821609585917000356524790258459763012988399693119712431977886466587238549366600344904994644731329418567554478445909,7166600369734155631844795388774385258364609142471491853462984101596611629852053440651007257600627695302443270744860176550609840127434266535690236145207830278328939109545322020042685564916057075274546995903325592699591659015248315188401707711024032894129538381297692820829897224136879516852463119704943584616439887667760395673746630055253,1658079259723283366947631615502431257621544615189918176002649908649751453223915833962521670091183321195098595005697722301136446951423832248152331790324503058071229941435607324669683030290323209654183936439558484399997416880510693965787692517726981675233550698844827916944921110478561336873159884982304501716437184442273665193301,90455213680411582520435828871344821318059568165517159749078279690376511194558760160143750359202104548599208310695381266281493669229388835997611714169791637490007228929718269746829844916942395815154095645255577718655449083339161645670630219666414152178447210202443458325631768918223452155194994174854463558997,20927902492055911314063056255975121528369335302007430515668036295933897296631651505278091094926521721725293746996999768311896984430332747187204147078913631870598056154981182883954096805154862931934009334989599967152273105479465709083615857025448437582240120456874297431901118095250630579703313143125,1141705307934232509503434260873694312784652112757462833101103753308611951739667010585595903868961724879096605327109719533178098743151827602282919858909376462784191992961204499225052164533330819067153021821568610445687519169873177830120308565189149659535392139421086540462084658517,61893611029332637132732103405288292013698709082957580814321393058007635092126030662284463059567033183227967069577710776031771748987458828547302813056532458659921094270459106191495905455295545172261412969601310569272997171923919821799846271701071041809968600405,5439013887323715634713432632256387532009658445174187246649895740253388228964703763952190289944521316597266068524441347619633172621284719593518228930193698175359167622556277757365662010545417440702527717992325080199057920302880491759314736469,294849541720328800637823631067541446248314409056465247694261582896834543430009224299867474540342467051233591900499682908540278820672771850524695300449542428010466973009247246325997482308304219204750239779997952630353892693,15983825684476793103798422086247784856920851196181335661704712411449583761120837240965807577038622176753615431699254805468506567451537514734107020831821376845671003345749671324377476483800563279006602581,866484926586967200447428148402392372939968079492153671400360921764732663461112852640271027890534113996783227443666181025906101458601218257800531255710288488003535572324477702696670549,46972241991576632973871756475322421797862612319163294003056652671970625189573734186854429291399680396771588176109694170005539078035836784141209681264300276770477397,2546370340700512364627227771282107203411779093675655331532664380676484134185312053902457409702366622637465735728926474571068564420408074944451925,140693565641680371020989225678286184472054136921490163521743418226320512440890586023766232874132514241989189098327996647150933,7626908487475051591827239203708591574048403211268868039964401984742483022850879430694292505679518590375253,259263927890860007112612007820686338142374628062373208255666569563920865976555306030421,0,0,0,0],
[77465477569066056411617349790765419091300327467296256119052326359926917511124913032124600577455492478836346923591787530334760295341665703981952131712045834086737137393971683785080230604724919291436678113138579454847860062976291678510876502257347589092414972495298032026552170263096435774811795764409168283991945274751640282548612776701667220068893929541189536917500404935570774713200673334684351206637765840372907787526848511832056546720123555070089390961218219945223771037770779567932992344800010396479584498354995296189251013635256736134431472090859376265333637307306746056704,17966156703752421220981066000770661730033976216808881082031492548178412150431214936974280236740183850590935149605843784843544932568507357941234595452585282546876537279358154470740116719233134919660685696058406391530238422382967276382141704589369845658279384168527234029743708810600564601033656849720323143597548224490172225276087656409770525776853590087571002406329475316069981817286028411447135674950045609637943709345151423481805805268759843996151234794581737670918559412795298212450149453372113516867475595990299428847443043252764235366782341858343530981605596205136,603156670350215674315741453596173577132849377482417258074935631926031217069149489822181479652340989054195497398813109760661982589471608450148659245663197368979440832463634263256222113326824168912055888580183914761458685862930119714004501572300301967581409946551816886189366912486666311148145337652920663407878330460320372422006001581302076089180345943241973054310735209684384097474856680184700538207981564829972366427231811568633295276146729761973434995879060138719380187934423163074400186952779135909534500823033373191814132008909941441503769399376,139547555866931086448246318779543871085232505798897531118724420978186996802833610976408184095063365508956732281176513715094483017046279031877084544287009376477754754766427501144633230169220544230657282668820957238570526034475758220495663481302768184969302681983895492473232101263669808360757419293162588726918565389903688406820919389968370739699081845089992277728121795790055693698488730190689512690819416239925289077903320383492578540765076611000158238846958993117359750460074968790256531623124980953614254566335945596626182475697204760656,7612907471401000775138064602779902382461297053763169311533059597490489402953955356755729936447431363989622535032375913557102933846042096990621166527778315451748721960268636885102495795809185064375279714690780353630840663389374246299514716225275033389394858878714328820620915826944608780752642474910620377622907874663744527507568597509864039141237539815330053249408679997694456125332111295795989014975569317226211961504001747350593235742112366727808515077415832725448293245136674324792647003008881863058649893077678821456,1761337779881071579058261134203174815848323498171699741545570319837403122858248672166563568223075032402139899707301476459178962542676929892141720540020283934461429408365537577659885357949655614683024190124874959090826152661751413916592967254907181139582891592896448381806164053039891801662130469729647839200845340622275012162579400234561042079724565257400472366890181495495960707457887475566381890791025712492528043453974329898944514462638343355738908260474306870345063518182303458574214623095694761103411122256,96088401268051160225086202775161921291312397376335483203841690196548605573599216088828149562827857675415587252945731069527608904623991014821218443252284118418190092935057743558906630968969859103410846033058268599433040086493622808705754282008064477601979532081000988064965119654857102567946319447645861065117881827215285369945679530668830972060507007732764404504320400260669216090601532860508205031093824098461470723769697551010634728746508294032021714965527385261593033652420000751553613904,22231208246991189774353285090632175590342301705599317884261978911576948189044003899192544517495763023416548143475085315127221798761290002321123519282746300952682755243602332954281334425567267649628708827226380539533383134543384493141416275927173455583749742005259080286908334285109957865846261560179595881074645602037320848887303717667883975073139580497185909570906741523238759840533457718748228264734674142416768101515725925699176876131270981486172199777702267078608011206128046160,1212806131288874510157441935557273823413058671134558716928123158204678356706229584229615364877616374422137355748483388673977167231636039140072574965209194928599668183182833546688225403208806314019702262913744124263475327306466707836489369677310577463851670336006913822022809580121498979331859125416007239210001696484641284675403653087100942483182726627764643493717182676510396799557689885755691240948394633259065660682288963983030918741983734012038969585447211088,280597296990052687417195366615727919976963625273575561787419967487182600676648098554808201788765582585997696715781942805535092388300149698887666120915713955278472697965949822328685441588077070363591066319054510488657647799853338931063622097825193227131610460212286573541527944623774155763747182449795492805549951279807813152995547568686707628167943150715225416312912674503336884917863175608920972608689445583938718715242371657350348996181336396454170704,15307765481378157363276790369260552956073160598782234949454817221670665335254009974795295593595529702488902479500731933743385891671692579977412176751864228585209645867439320543366352577634016644800709625933088340724792032754019246048446543859695504059914370609265205506529492108368151429138920183299728887480547942298740175369875279312569268456484314061167597451858389969668951297306318011663218493454414941831830847502724975131889744,3541635803298272867120534135574517026194547746938658088147546918144551357012609058819880712344119541522475268960105007786064257321383298131338240337761333890018084002779423466027287572594123296986265555390813511998958009133154280931578922880163573683697512552697354768885719464822734177614144948931766581651248504388220712638568479107160202682664571785010718650786029374654352669530198658179519708805525954502683823034077264,193211163752814892010970678111283142057150587356162427233563017916436513133695104109371079560947245477703870688246001789713878462034652630708495998287759235129807222943138480148073452272618040804995227581316878936579330587611468522397616031585829522084752051911936918887944847433799021884941847695860363041958860389647709097218362982508335878337066554804591440345121321330067038929032849093310688477057104,44701728412048333470262690721018985413400126772012586490372838604463195784746057581209672265000230307048577087984557138775190207432062178890178042620476823755409208046158747996911586454008519837326411177992921185688388136902670378675892490722185650191713653273298295620211428841608937098759613204538855387880219474295774349863561768554188387374089937544613056169435320647370907473430369207849040,2438667736589611202175397558817906660042143742898311256264239979368215488182526107309408460409924977707779615543751089228244147993196425642764422124584630277766835082412822466188659373347210650028474862412824704678576108254660143749578937227125904186318930551082410053286903739733301368430290141621373929248216517373809075120773948557680644590069384788756477925176280574070864,564215135041156335143436499554819723898836895629594070061059449008102832814008389424493923055243054968734096960587826028409170057105821562590859668305095071712711620012211735505404600251429261113773016904292582947497712791294363217615105365595034697798852450268444559505202049370202701476978558129010773631780620295256047145408870870531615951125787173220408785966417,30780314211509706652947612342597590207180506710737662122953941062925388334627826846040391560747166265827766963157253018283075760095373924725757111200806531090115038888128997096723737732580851049440123127362740127218113560315725323930523469297516955086456962401772809378483753403125688204153363791954915668033071127807451550031789924809617677030741,7121396194687392070780845133238588859972684867245603394847353366988070010125192271925596662732933702473611687804572940887941343329491840642117939340423042358193295508680806661642625924910048358837571147091189433052552705599977527799691861639484030803350061816470170768645358821093579909535493601796854232981461601824596643242320405534037,388502184510059542744877136669078599100029459450778916049098777414108121507207768038125132820527467464923607229422251851244480746512262477337946741589963282922369492866425804504404861366849542108813172986236643044114808100800343151158273608923344220542978047379946112372508380618130349456724348135966999073133574821205,89884656777257038897377211501221351553971831331380197213786631483577066666855754173638691250741247260204787761612165563167905959513632153281563518369206892417104985603101552779156820755373542243123793424445334273458446754746486590650586791471368577820717001881641755364629076520690395466313112998476997006677,4903586959247137947177259350138449460111275515030607248104746881963340127876600116395220215788749281313425087925976271092931354617827148838463416477911046911567231951839236871265215527933102122334571586515205772921828153454022720742263743219210733564292696203643149266308545821816607020373,265831035202328573190519595255003447650533939508720960552787431617304223638983255766570898440234464683182795580500046746156762465289326881099803839065351704766714420565464758227141931790847638877802480949717268158449562173803130703174080186290073541156313354423323923797,23360386768545187616298075487440379137083636178153343247741587766198361768312598830397756097063699148629662687702400442935122684225471902269052403417332811432541522097879437744749239811147574127100434241298742311013929582397313646678749800974637143381,1266369138929399777106356436051060078761052282023084456207392908300537287458973881044266110330919549364765531737672021915785463616710163647427534005885152152158709336205717966198241527289723126734722073641981981607412886487547843925,68650008579792641251772556236838327312919095148081317425370430109160906225685930895378200359909889362508588351170285259540336976819905123019026592442917048904944410704858469409281282134884979240192469100632806741,3721524422167985025746380464698109889936998429339583567949365722556423418187184603376652329452864881073596665174614578018556797466265871287630309526162484756449556751668946785625756149721929045,201744243173619546100574416559586069147197272873719772525962348372474456984891535595929911641182763164151827694889009178859180974382280369580027136302104599015755360519918933,10936577336813078336517579000100556674875982485691522353287602128042732692317172266369755690854153767853356243161294505745110322598121591898377951573775701,604274263188648425055357764439559357795940762311457730191244929481509256909085460231302677509617149912757433064142411777698363902072149,32757782837636395942474984749563576071457114344626420592567930873109764514865649693683319623276736521297316998878549,1113530107238089552976168511698975995293763302522653603119812081052396361407153428205916654998869,60364587207059377597787419292304277918854408911981901213449092945994988197205,0,0,0],
[4199411953650426560761825154069157549704848000475893028197284931927531513970892778238829259963648086954247642542120966818316416031531013944015647200438665623286007318809591318052166369896676056702379873911795349288026598807992686562583375078122116806526114928113073943068403669074135257174276397783609282706500879088476403024142706007932995515481945817824355590474976706865846958253165186103632962335130041269757748060114543866338672273650948166164541034448813179039560689269240774213452096303920155363048296408279297039213031783776464499551336032808205291520,973947306471169218989554342912207082524140006009462252149565499957955017932025495280220802812397906200331815620261189999433379294670630007518081196019894273784529483521565802768956989422860965887115324016556211035797100370368455426569335075418303854270144554021580828427428513113912271103974089686839025743452274318439288655412342075183092464594124763593494367021681692350698146179076970549650850848455658529515233315786117806675591485486469808946021777200859237081176682324529703704599163691585628561447570511981729811869573472467441410692267118672,32697188617141353630888637353674911418743754831654663361373521105066867221638565657841574220331917595318992921156665970619318715846883118108973101089862810555652105512656637476618071566399166686011067344907235724351501788443746523050021994077880196373010504625162202403349166772453808198529194922836734491470088830875429724751881406199522299751435515946365001951919157697068826506375234616390091887601743009487680840468779907281496456167959640158725698919802963677735658508655698383784878467476962821772467402414359877595494879312,7564888161798449201490310050030502853439371921075766182669914825615383683636139168179813712119281425829728719342017705101586026524521470363741380853477435886964418282429298644817577337136595845582046216197284252596518235342167448665029259505783984820164436733974541275293308689192803130746498978447205949395349495388719591170481831397309049918452873126112100605692941735004667568177971791290327543251700080462309745140678868935672564744792941034403745421909237107503478154050644650065731942234936125563855595362730381392,412696540971204662821601239700144893050712835650717104684859410544634287097544135707414687311952710768509819775770852861191314233325926638240781659643569633430424464200216889026457181588175964738695272536623547770674327058792229394705288751041002958915344493648039810800721322717221323930977950717175079671371116871243124043739378598345901623326835992772624046941202461416447606062631866380472940438577345653932283356738014789947472203935164188494416792912172728177466689125850924941014649043095130192,95482312371392650480976979014429590125849679270914090392813112521464779367877854727312255366958133125388760487512551550485615270873637169690409330073041978534236754272810937010012121976693686487774371289206820758562461443560521476443693188733157999427354354970317477805251798086792443951457925279977479891523080454764940226132171915505359874653036376067624590768323104378061068529917234540704541202771951500015946558726043588257614969367917788963738701009078563457030458082314445870324518992,5208962670273998349774232924237430606475966091852148904598010547149333639453282732797791954451553917479380252747712426319190746666457982073169870939541787302083029200344262293578532041806429699375128002334282308290682073607459819049409664227984232765421742472492090814517179379214217262245582994761398176542198738652729557101904593145390589889622771898548977341433818315483682622661801810642348219175665901889625830838500845346651534200716593730509440863864092217645731920,1205156213918275529773764807657281615535163843931606090861796064574832569086431380711866804010088176510607937761542674151789419237524995536887783376098600392151386116322853329955475978894521006062364507865251175602220838197071945912165165768488735304947745831494799772658717007550882206932423834903227810733781144344443699927910548063416825948355341567812710469061932825817643000586074353478741964228457562558143040206484813931831069250097083648131659419389792336,65746352117356882884015406031821838649210349355125476533696652996733090097476866395200465185327656261561252796950433577412621764781950865637445646198050687306658393945751111289028674207263187369835482694408093437613012328819627992458432545780289735478798918838869257370524644722842374900060795470894657285322164692780294834907544030848215118808149452635314883388217078037923067599826805699108746432949658913383678652267317698547545811392139344,15211209949508770897566847802344180798500757906612020606719599236056437078961576167264728973690456850461537358032748841253931829678412154267518688122537535126290369708455689399687442517386887998295486074240660556660106005308034998739042856491921765819714437165181059428928266509342928591188257462292666207954720774913466159862352712481038003907316379543798030605676817811048591548717154732816397150928127518680074980758847234631536720,829835629540440589128890735702904143731583935641908729032132915506156884769494947785064045859861585346207647908424927476815651507837517116505464612699194999908758040986290286829607714630159219764593158900916146799523183091104423512684222673962069521031444249598604937094304242310897783419991565828846085777227437047027428091408242508335620159334059695053153021070427794711734395609364977234582261834354549125550160,191992461604421604626080445175739202145654584648048107076522760652855705531129372976228406497054237421109449115644437859122727124151129689610117985956452980987373699792957233908456572419401394270119240805591094307185475220328462057764187347073100427279671148630608185997046289665066217973516583910685756730540716817147261479609256528027557444209795272305170695382083401802402815519048830235539893941964880,10473998174462722686698576570921145524061597357479279099283585845682200263624624109560095890566341592754506030160124081683085086357283014484102247239499232537099502668732002420548697948220393276398851419566314013082267282803945725394796467991072965878545690570924958504112547434509692251798003322953913617652407763673213565172720884716472775421344329895088011620598175153229103123927120,2423285552909990073464275234640669273321254079167271860667783056601581305941121683247833660873010031512726828588906118391041271465998243643514470296811060059373236699894896639933187402357090536839317757175446511345926796220352200952750397321060850566682505885447417971239738885679047545922209982574628603860811006828079731712277937081806116215117894303318172613248315678527568,132200442899038216860963617012742597628250140691326790853585107779576020985326420635294308848443476436404693852535686852925754562726783603963228218957467211886444667227469929907463263030792064482692515935337217749756321977175710055330319376296376317876060108060788984341573945869446785446480108987485058779493539651577563818576387506403981667613431217591633,30586163758041197887533447030500501718772604958133968180655957623369246715646089673632376611724692277960069265907267946304885871722104682462506723824845917272173152661844162374780816589327011359892893314644344015995280234480166793438512519197965064758945150384821119580549608020649580278278642584900990740534058413015790047820260087684894486238549,1668604176895263519101961373531814957588121560977653566157208779267177830881451592000903714638366868204648398648020505893763876213550115328681779626545348896650580068783513268310484961696039108390877528384369805114585971455650373486600200532655175400622347122774501794370883609057640445567506973684393148671605969272458725365077,386051661270503738650035023573420768981227794473506085575243902543967462429757191325193684242174992740829143627003545922072227664827040801869607340265364523883797460642748757404051508861674409457670465289195020837427043682766271023302168265277986894841275784977968595208026211589787396759770820687712732441416883049813,21060745623058542264726904423754853503326784857902014569630445840390518120154455423587264365952655031348539631578914395963094391301874458918980927644609240637380219807037306693194476851970972934257528129280939947806144402833633212276779484225088328005514387383725451579460044258218889882424114222421,1141735602455825964899624038867396588026291307127998832363928100436158028212109624222295677024183591594432064507407084433526129949405848806359556626475572970584285076791844153313129466519091534129177154413855862404092697118382348388527133122944617620247608334082346286799839106389,100332097192812702310184430806295687143614918201931038922112545314935658043679341081326213106608382393528041585579758205397061341876552509906784536072922731959509403422420650235010314103246475288061804015416579637881231849842828538926859843685994651813169141077,5439014036365452495581490406558418424409903749835316456456696734573134588866686515893562165443613080760602513876047819121515659718862623956156415752942719828074577223154224617324201456500574109891175895095662040473203476945776701961456391509,294849541720328800637823631067541446248331071954921535490560918663320377626369083060356646994265559056183826581136780315690385384768226562250782761615018504601719173582436933031857132575706246226537120034531183757534762325,15983825684476793103798422086251664490293567754416901369775959580447988345729094049379022929425013452352624348468720444646571593431003368169652215968510529135371035714334425410166495425628125400164537685,866484926586967200448331445937703002284412267798086506382688905789283340065863367383171182583592617860434317926627126483556838818275619898449255457073137410151658193043617912307914069,46972241991786948320429084334529522104018898120676410815811899575636126038723037330196190132607568802262555451057298130256617780971686518824378460535915475614897493,2595338198209741664054959736521333509621379813474767604850857407167706123815036844850312576257813410002262289606654586627617939963289633342166357,140693605977186186845346340788115712929333473276284206645932761167510722887741366143110079090038215528792337443035159213970773,4798358594929001745512522564296676469477844489969574347353856854913989339799911461063479014200302313739605,259263931596207746992981149804880092118865303039669248752287972079702864200664555525461,0,0,0,0],
[227650578165469446481282138451433065242304233680977714490640321583796445665381912234973377183913650074545823777107944977299965052019548361878097412723719572421612418315627985961631036848763649051064930396270227552173918994428711724613158386128421422848930827902726102414539985812081413612220875659106541507751678961859478207877780583149988410001531719690731473200352410496332049026308265552117019713285219258275138323186249047739924103019707128299223808595925739881361603878767327000955073712340327825128064140947650784977200697020383236096,52797789278122352919469332410706953696981651148390806172750470057358243414171930381872423362703679609806514044326803867181000488453911762927010862699771398628562334085030877354558473956339807009415568884165180498760117412972877867922089983020905021731433051148479897327689994564903494658757149124983717229797070638003301680660279432843794907568035766034884695030149960741984652611180897866094053285196118165552554570560249739862392476810480960880347899954896045899404388936501571970240233077773744385210377309986371386874231001168,1772518146643648104541484406865179162114229298607290651814756788038732888753224546676041235823300572331734593887589779944320890950017022004619684729280157438794041607194248851606656920080289719754844832367344919347274726799506895042803761497012253704503752012200943526638622953285585718767656644258720517838626630430331301312319402282520252925380257804720111737199542269935102816465603284560772995802961757722138920233006680227371497814232886086200123040921843393465869243705805871786636028674981141774867632208,410093408981587639790554794995853401685208896680665142262722161308753539485423120571105888756496025549616282894895789309279021896284700332673888847330404465916436336721798803108244589238210280360342586014896793129918391951423706170251217497442051833408495783884873562516660925702507812094489864564997281257485494764844306855990011732800682945409516894764648156520959377429630147829309226716441055341318875350568837783668219462429190780771540518696011570131301180608194588962105579303941491056062763088,22372324314911654271438299393086210193883720174509911612570790435116886485028300514497754146629949718032163756541232019062600700264462085390227604725125935555657346643949851299754105282397048135863532163733282308026814462118091826240800143229452393137988492182075754718122396575765511947472588827181621470384284906505931907137143361399676508518014798842622230015176777935648178857493902472307645606766534580332375396236858498450366013141379016739095303385925421749736281196133879888,5176106525350173417095394127683754914985574247687896221005818553170416052102887766569509729974454919091545546860148936581031346047117941340564593122289541569222036684591144488289946749441091012373503647110208663985811625345260886495976311839752027000637098889984680889452884293096726400570696821969330231692247204866940520883289385891440515107867250455183618619414172657933207579508533244591993367396786312291907684105302208757860955497162992232912441537228025713380036688,282378432175348165947348330066835932296947266704998611688642566605629343328065307058718708428329581402363839152887976320779035074385480870070017194694915555596729139967781743507257163743139977324149350034175474471471690291317911932791280561629901474928315296036466088616774971349004055574211221786389164710689478649838568996973048555096136188418395228781717403443105762690075944476196014338044048152461597673506406315681232054517445998913910330249711696,65331649265729982270206177284877728665471921040112050666338756561088981264421756979611923032486105737606272526610624458507195751141599840638550575523462695973783032300593401621982254137098770628998436455612228222713732522887623687104996211593698239374796323728996649992496932739883175611930463193160101782447809969027230398477831518521146919053530680011449009305840239526105394805002193104830562866528092438072414943708594920207742760251297872,3564116889931763839739558838601352869550036405860966758209936605224075106730222258725357635941540752507245611553460695211215849674261873637707732302164702305075560264538279665502255292049452540573404511412442183119706337744043598358145043702358789317247965099310261735726822105560549310739916238746392216096693731241698925566696502388608917941741541226495487193970709298230195344489904804049278674217682354596961540541255760,824601343669526480864857820694920845840719469575830290128371426403650864263206966877887243348420985179994262337591431360319815936384089638637380152411979852653974807830881087432743252928803601766474008459597848367438597861269085534724284621993081713837430160258919384284201929026803174057185390367640356529587264786198097340529301656612197506986886125126560390849809600499872318762567348014225923219691601338044496,44985479617681096310487640581858144620701341739893524729079338236813552941590338970853735616474204896933825401670948753667255408418422530319312079618524348017993637305382509840703185933692135503667614378996204827438307654452846117510183343859491351492533849076784637437473684342211572663232960950493028209441685405025486296532780773590826321020589721508284017211736751833027654385436826832736336,10407932198617684997213699557124400840466871571730027555109196948926708610902088131105916636297533047292429375762863394228015978936132545502040216737238343638643052674556110855848385460438269794587091759919264712628318194912014556423892575394489470098374975575415874264758626502382978156733400131055359244934203564555717654787121127965660670001209375557544759405785063215025221224370256,567796578768084571271994514115598672079421519976647397564779962265914186877786672513328599838988160859624252772257561378298732389342798373367352762405969805827833115251208093087770836035077957170036764888163196690395222303864523820448590735189347802008907273310369621399703130498557713560724848374926568394472808177219852071082019781240893341936030310456392686768208,131366573050887401947620441102147969393720127555912842522621957819932799975855366658534371074112883851320370599632476563378167877703580227533215797438596572684335682615159727623682487371296735024095587257244031414527443061991742159873649341435041591229694923838292324303226067532667543289109400456398820749525605846685786496959114474204967996668094251865425,7166600369734155631844795388774385258364609142471491853462984101596611629852053440651016656816702165788906700220247375620610581679399290537259285349226763480095094839400553335227778698965249615864356766749721184938272438797444311356418218677270439046318945913855104096052545771844689652623392682380087489550237666064058021828273875785045,1658079259723283366947631615502431257621544615189918176002649908649751453223915833962521774685892140099864757246075080252368971707251136739637002653885814536903337561008946765951051534259767472628420710534736938652020042502912180273060901261551989677647711659219300393058063373488323404394108672639106255140359373776225289451861,90455213680411582520435828871344821318059568165517159749078279690376511194558784512997246066682016252983839468800715882348438995191515213236604955482669190759321602606854596264150279713373196788842846200593042331025560463105324217196043644488416470806868007484245612489487350788436945162204526331071175407957,4903717073226629803911529169630901226234906352283846670929257561468702067058856187201609366861045912593376676642725388532650207764287045460661338618327710805946812176589124563232426824767287676838893260004432650452247731275428065042205159843615421125193186783137195979875397187162697447765,430923076182223962675625778041414887187673728895008936217776473358966671641842116416891253882158949878363834604190885952882675320037900929607530163060743415903246852772115100539640411192463153900400681214114199112742667365650799010538719934047397384654844472713574693205,23360387408674573172764085799106151046324384704050449566292120515181955771757913280635345216395049139804373974201213800458744870206382532590364062407758951181253000632719601743638142485499802822028400206944196445019101177432324818593340238092922599765,1266369138929399777106356436051060078761123848627010781178143995038902901254999145527644628536110946448472744661248212370986540142140163534677185491196689513680527938369883940170254391827446403744732945445113767011403407131114289493,68650008579792641251772556236854990211375382944399635826453224709333169000855417016153039265801253892071719260627737756101628745479184465968909284680595601804169502322976685618695233565094526975157161256212314453,3721524422167985025750260098070826448176960962708031968859439327972676057209199308608811269221269897961337202763007378280379376542633435347345132207062486731003693426102685105899331431157021013,201744243174522843635885045905053973117111087302464983957777786080178805587967602875177121518353069572327264409634191843993301900731415079724001458377279437619923794156665173,11146892683370406195963031683220082441980964751851119603851707143856476335818154142046897903289817393635546177696533629329510711591438402584985856542062933,604274436483822508983551782887112867339900358002824676845072732368056581921976335674072015473922428032623488699537291451054836541897045,33530361800078231214756182720582569114343775632324350186203080306771349681025582553745639872187581620566971989440853,1113530107238093350956696379956436776851993821184508814047965645259020208944310913548195945068885,0,0,0,0],
[12340962570729155718916974411951548316928469095858911203492987942824455708806770308059507704543693246186578440078517177985434178983539254944955504667725565134560654482273914514004215482602153154758106495264982310429138377294399564119561223754702824803636763230305415339160779724914693582553917799207523039515463302639491732081191982569179952191735828437884056846108824005721308715702542489935882145321860255510710556100338405087963857368070926949760776657580781409833791744549076217739035875154271570493337569643054764032,2862173891888606395867937211692833525106740771826196825970791188541936777242751009017589971524814902390047792269550353069448622140057048367690009405286705539040193156936240712982011931308395523844833679330132929542497686243103574171435021735945967174241799047661871643004186678132448273953055053595956955648987973524216515825979952538455822998004203659341398157688375394175039196676199358535390366371738654407831191229402361485798936443238644398141243055372527338755367286071824371850731850431460837124287238224,96088401268051160225086202775161921291312397376337532792936381488228818985201698319638192700081311968124928820830754321140380617614962124949729619840391378550309778695838949466430428587355057592938637290243834732099302586302483463755910638555481296147167420663436571844519552988314870150212670488693398091017073768794776813407349863123334793160260525880621791292520050719233528868906163843348615589347585604103401629163848993694512131370044795062024681595049684864146718094393753532380483664,22231208246991189774353285090632175590342301705599317884262090020024406533879130841864257522242678819002056970463391774436456561658300027852044587898866396316417396454838775391471278701668297490234685690200935855916682373226834382556102697589314950630422727193006950851826657736618213803610214405429299360129234890487052634602968316946578871622168879359704536122360718054587102667760666980538401433051638134671395033332335942554053666122948903371374307300431461497530196041078411344,1212806131288874510157441935557273823413058671134558716928129181405684148155912900412479351265244169128842128740758226835606603330575889735592717568711851130529112840038667801007894377898258937441513007274062258207949271846659514088222563958503036489412312653821588116327201573364569662305739729343509581814383914644667146646362741117357119688381574096044849903019761783328291075174731280145897514158745074458791454612846934379585015479262485651139200482796376144,280597296990052687417195366615727919976963625273575561787419967487182927195028888353064247289557688432045515109259603330200317998451765266220986920263962296412018915236832291534610557409760458567660171579408909160660244040754259490717918259006671214839649213509990273779722409346186300125165553343255190021197096384035307849174461553554686845392363668407767627212082316782321035723224533590773239913242161519411404944029053045723076062628500138143780944,15307765481378157363276790369260552956073160598782234949454817221670683035850900412218610829847598544431238424975547894644244208963133677802046015797535398320762856136367061559922277067963832470099660978554683520766275947606335681820204637408150453121140783035204003518493471200812670763951630974229504637150894530094490249899990704206879682330996133610542581193753484757159993275151553274282320059256805532157041933464106285747146832,3541635803298272867120534135574517026194547746938658088147546918144551357012610018371160857465052708946746968480711489788477960889657636077342525516266721288088786394668186151083846549867424246670415710690694534243043690540233836946319593446367898042473317526490544427292138978046862822975140603469235805851416633176395858729396523129396153647297704453105231145472997995161240614950812444435618106494336758214019495930892368,193211163752814892010970678111283142057150587356162427233563017916436513133695156126750206790296853838226733975506980165848412889091432252626432249172512117518804676310382391948408452788779249101531484587924329368748733751391254227593231542791360765977391240460779713100410143881228926880347343647591132261394501585567518409032708621368751102236437025783083410605091056969236104129595968948128398584057936,44701728412048333470262690721018985413400126772012586490372838604463195784746057581209675084868003144258249804357759470841555696239704583579522653996031426862767092682135184441907146010069238747934432181359355673384945213605123423145314653990585122065835343478804095941061599668044783376942292051397997192009606996375236067315408824920117077268249038500208904594560976208281553106547705256087632,2438667736589611202175397558817906660042143742898311256264239979368215488182526107309408613275263961720603570971737433362335151764344928896619158084772282158521167851397005014519409339022805509478186973104012551338560927871679658664518709584189377789327645539799033075208539437541743140566066118569468638187674786229908267057730693284078389799866529159013329195367740338081872,564215135041156335143436499554819723898836895629594070061059449008102832814008389424493923055243228353667520728521660634868609386905865475216667557082323989337677490468536789939537563832130820167057683000919440559411509995489065486401902458284469862478633488698635240581233174158214244486018233175825224025637836728433062286228059031510817166641096342874345496907856,30780314211509706652947612342597590207180506710737662122953941062925388334627826846040393490178991759818310911592077249796019965796087999122073413306512082971145260084667636102790550868441197977548556891668199343091200470513725648105873219820945375348690490624301150624483503680321990932429662333945831034460502856575662205660233628894128952907089,7121396194687392070780845133238588859972684867245603394847353366988070010125192271925597111963789602332504242894484898453395479891723494145669768079692428497874418222707904866299900896177112360548775433898260649878913405387234353544486935355974064778344526127058676493495941012811473564712530519385897631773384808722953197329941784042070,388502184510059542744877136669078599100029459450778916049098777414108121507207872632834458794463895037906030533203528749752539788384990981769446290196637362967476998937948935562049091855491089419534358889743461191872583162670037668966391413851227880548773765023812801168941745817336735930868845484476812768981473172058,21061304458345212204098910660914757157685219996681776360719635156068785105585386231198166117657372086902629091341892937116557568981611963483771832104752410903698630620294254669607033193740176665416865103560807729404246211058234929811197241740051237566890916834684194788079262900658863046828194667098,1850800519294368456239337373022431874038588079922433598683099886914977123055688945214570956406181790746989393798936752782211021419071034053554764956871514498967961733471068283503749954099073067502633684640948369412464823295864714525085502347811782117488314036405314597638616259162,100332099942147478483780706430498944776399413311219319621322041595197171529018677969532812942713622228340644229484660361173277635446883722104951841080025672949048761124079119689056947172456918483917139432753059724390438406220925972467935601013254037026526337626,5439014036365452495581490406558418424410211126058665807399540808670874586007825053358320781249023166785965769121320770301842545650166368087037618837652216449598977610792395488554417798233488111269606534915723532484735476952885374761062505050,294849541720328800637823631067613012852257396925672622228945515107672460719228416422017361718118504149621145200655555675495560488665525835119166091569256840990351053874473200042456991743793088104894370164756197030334437978,15983825684476793103815084984707952286611886155504092798442155287014425343129914121670427754520772974522081784872455234884012408964345809495966463167347854592621920691328339366344534316350851080955501146,866484926590846833821048004177665535653884385116438191112997537382184126519848137939670615628039054749934058749904337190159300643347569894636482089211330668134414976805758724434696794,47875539527097577665896988304681689083022522349974531085279935579765619794207759259883749222489286371326174438610818272801583194138915682533138712644491583466117722,2595338942506846909208808035789604085706358591967025284721133103859476189048871378972766196144975592077913713838999482315368786335880208598047322,144011807367372599282394918204882054789624168271271653563642831786913608177292462583202476753986771358086901848884976641776218,7806790731866429749600636920987186628228525955517360677120291305478712268034290003876254745139136291281498,269015363898895039311737149941212236967873768274085908597636451463786738466997136923226,0,0,0,0],
[669004921487342315109251179814999427500369250178242517943578761991624688672631406314537271957568222753802739560201436421005314637212166498491278667064316287944569180570520952199400448580572108869449952888286930337472271733498922726441294071717090638357157505572155429660008371667956642109987305854701218248249385361019405927293038109799616478659102234364872100679141799955252675340303900060501813148499070425644268258576859082981930474443397460736257989758964495360427773869916159504055276454078844928,155158757580845917593269780071151427956025000420099432144721605667552496112045147938148803943692158497662583590450278518379135798058136091835527970431168797047990416938553635621350414256955641198727512962187321477266787979153496954231706473570902769442997719688953435566784791625123352961217478061933900651601360037564896823054002983390584882533085327786825054950245688971336528200423206861875266829858878697431670428406216479726183125628660090525857011071310871911004734286205541290175631440,5208962670273998349774232924237430606475966091852260013045468891984460582124995737544707750037062744467686359417098658038872302338795985962373054738182698609501968992499822080261604762959566551938869082214108855198071722610643153193684200706022724606731776577730323851240436303930494442774704667804255651856130188278518013502877698245673389828878481189483302563564360411790892970487275339023798959662961503364454926761091329173991415673664571738141675256726121238945075280,1205156213918275529773764807657281615535163843931606090861802087775838360536114696894730790397715971217312628261839392836035750932978861724124269464985354802386084067968213351009424994358828862484462343359451009893936475620109274970722881315774742765069127121947459315778160029770450757257599372646142419161841338611854809097471210977866786191377251671858564844141575229951186401466113681700933071808928296658194002213194091438521917310122260527583277876677447760,65746352117356882884015406031821838649210349355125476533696979515113879895732911895992571031375473695473049059922837960798062882095988819215180057370105211037433032719726840010886040522667866569951763753625130439273175397149797201489232346445536013340255697467864584296369944520990056305045854092407091373051991148045589707751202544617711420498480987160627649535812106836392923642238468083103144555293078464606378313614861405859340441835540560,15211209949508770897566847802344180798500757906612020606719599236056454779558466604688044209942525692403872314355868865362528155347368708938056854858016135883517340294300237130241011533375261478572317636493799900121852129500303970272246770190705109540121594273084919365258147770766098334282000786131386155523875194225085234559471109632891531873915011148749064276391958909925038814695633570247517824135272033125876330919755259061473360,829835629540440589128890735702904143731583935641908729032132915506157844320775092905997213284133043528563793111440166131638192809936173789862077349159844709282073210480699030056705928170192606928662347430248232046840836944285434943898915395249334219014094911771395861934051988969752932818830494414219546407278118557460135621848244640132493664472968604664287442353170357498773675606628593937959436236838314942926928,191992461604421604626080445175739202145654584648048107076522760652855705531129424993607533726403842959707256943632503701033826175665135973057429667725194422528378927125422589337490003400238741165188973840171137224914896470995112975504461204355113903125154514559737156236123271676957095819385831524130114436697772441826841438052080996898348180589819717278031579482720758980643318449716015914827588591161424,10473998174462722686698576570921145524061597357479279099283585845682200263624626929427868727776011555174645312080496679552695832971140433254347859211715397174361368943204964301170047362518191494435667611034571239335060638625142332238327779109620566001792381819606180735883165296652021142664268514901921575067537559503337823780866584103289629219411567994729294793167752881752876222779472,2423285552909990073464275234640669273321254079167271860667783056601581305941121683247833813738348303110908658873252879042620540873070128917825404967933935490335738913014609400095597373262403859949227709464289236262478952630486558501318535940187758507681066589612962899471680279551987422878301219411243207658806055459926402483744830062331700641352319561836484628943086579355728,132200442899038216860963617012742597628250140691326790853585107779576020985326420635294317135290107646393538408496189777036357118337633588556459339045125555868788634887860828331463440989926777810447687029442990056891294232948428725414272273858681219637649586898797317985795279597602743565878887994385721792464713965500598650480847157136579768069975945777232,30586163758041197887533447030500501718772604958133968180655957623369246715646089673632378541156526678242951154968377409397562455815585813154668873739724587610848546663218127786505403731347694475795233578362491995993368642345768044092425609458428868300756575567355412238242103140041657939682448920322507329023062770174350214907828664599336646415697,1668604176895263519101961373531814957588121560977653566157208779267177830881452041231757416304082017409549257235689946402258904490739436882858211970537175999442678647588505649024426829954343665747647443640516802499311981390033256755163311078691174499722900125468049203370012081420362359037810392996872773886326346669302029621846,90457613859691680694784898437854627436039934948313457988476732020367287954941140798524936983236706188911100305998380267797730582541619222239831962605613363332842454410433882498949250248597151679219128436122621369942570721886640477041181761354314413142415750013262912500486560490761202934735470135116446702170,7949127701789129516521961165841897573383727245282286523075502682201125076112351606445317960435991286970990470846719196266232381138196947284948208779236346023214187633323508190157021483585455121330468199364844992688499425190202234419923178373877473080628590858832689799687367145297498741338,430923087990526912096701800554769864777145512805274047656949272935323522388837543814065024938314486205893612617306557617460297779824046029898187505072442579816437638070545935410245181729747419205811041720075779864874603314310645671004372406492473679978753273483365063258,23360387408674573172764085799106151046325704874877303020174462578659148146338984030158437819124946972761619330530989243010572542409183046003285851011739613897019865258607708126210665122198557106522827534239110000757931137410271937411562777871092685402,1266369138929399777106356436051367454984473199569854855275883614842767118972923284584440712969557366714822807495298367152195427875207371976234473876171572776767149369392882821060844777223351240432872603330878538171704471522954058330,68650008579792641251844122840781315182126469682765249636208347398380098347835818073154237458297442662664461118125566927533090961414375914138741005422801129770170364421317978844770151035029109624950713500613352026,3721524422184647924206547894389144849259755566077026443514207304565500298891804780858803127221331234246797094590120419531365092228125313623156787273113402102028224793636004618176043951670827610,205623876547239401875847579273502374771481792586356388143413811431209742284291123333434852394333594470389983859142208363605532611218231203081069316432984003497036382257945178,11146895880102131731130520240159285331153162868925044181269126218432560591383997309702564829246607472516343728733381962179234506130616882339911174589127258,618526002880719148399462152829520231018561181148463966667352580445835517460328556767110345170671337472772384468186846639140218835966554,33530371194428444554480456124076195949988089624439468566449269959467523765287163627240462098862715259352348920257114,1155412205981636809493717956917986821070286920608078167236420740029302630540107164480876695919194,62635020329359695155112340566984432974800879199543480900497280867718775052890,0,0,0],
[36266829464003543215193553788560386542579280548647677691569198563517394675141203726433952994393656728722735041556780325171960442676294752783077675234723956373731798019704984225154820208057157574933605493764804695171908597558787608341486565883339328404436720328668954759074423447150975947124966668118720616617924900705356083867153956185113592849441040186050678230082722986948953234454835892354929266658332324277004872285305123082140925591589382823168416121405941698908489851929104384,8411173102465243711627214096045669154039540442322117713915257843622043903121182061485752243305095895035884234067163906823062769090923381075826802601113534228315268356321670317003736601236165890578951702512891859816654285036512765337085631605994736391905678453903205084068354817151109935401906060318107097588638707646139766813879456356782163237091117814304771656266873949063291222612336769995370636872847948548626886996506845150112269750105518631664149729850023148902158416,282378432175348165947348330066835932296947266705004634889648358055312659510929293446346503135034271902660538720489813893148935572559613262987317853655952016358563849376290128004611446129051938784704325230407766450755719745522098989604488486591955365077127902095331345776296126829203652035103629233813904987102202214829263369278100747785688038036474677794628743695050138975385585010184898061859552572997513926708641164027749412084089090591746314841624656,65331649265729982270206177284877728665471921040112050666339083079469771062677802480404028878533923171518064317683934353688866182335147051033769455241615484131509917910274795637978284326893508361377025227932018139306710151224142570846962418114959993493285864420251115473304259988069121336227950544425694191104963106549977758755144955947371154248817644905021880286477956617474964217215463018532531521609748576277375569438940756696407856261369936,3564116889931763839739558838601352869550036405860966758209954305820965544153537494977426477883875656812195901889156271274520142627698864394016024780026029037046830572918923018995213056076978211229506726157009257860570092190050030510580140370764310632644891993962094517529802459103702264608745203084766437984014792212565447769622369588073607598074801162904592322079128684642888274768019129379615617380005872965718434313670736,824601343669526480864857820694920845840719469575830290128371426403651823814487111998820410772692443362350353918585787395578384867756691335567495311347295955314706951752722081799894961216078547598289313452139896174638912252637978682001162284673804111227723679228812179588798399598113414686443655860294643239682098010436539468863887142373072325108880779862011616421991887114421633102401535311545367764157843096211536,44985479617681096310487640581858144620701341739893524729079338236813604958969466200203341155071999641949125293160548901712387929505326517968365746607479252411791715827174978156163913821580442192958439110570078528952453746270409299512565124738626584536047129507616225220221908591604306673954980205853219953813090106962672348368047292942428124996150551495181402507251729308285002483491678907797584,10407932198617684997213699557124400840466871571730027555109196948926708610902090950973689473507202856735704871672172183468865529191892635368304818038070201816090445735614205957636079294156597234107245312550567361909223595137561625142479126697627795973303194455846971502135330372830669059320772623521606785578645282276473429497339626056048486341512372280422733213855717781639281287106640,567796578768084571271994514115598672079421519976647397564779962265914186877786825378666871437169998657070710966688344902046887940121296342585404185534559837360961373964240880860630776708573651605773216577474542305533919678693119893835959498914413789212605902551553919970545237228639578859927512598732445745047367366557985653763436425432374806386937558514029053349968,131366573050887401947620441102147969393720127555912842522621957819932799975855366658534379360959474511802255024590147785560296897286877580508172693673939683671802737943192201501888361482670923268227119175206582939873073533243981724585529733078637533031223871361420856369323793721991961861139177313378534061000401574619520497263744704288493436067537797255248,7166600369734155631844795388774385258364609142471491853462984101596611629852055370082841659631491644094261910695491605550942234087425431648751865241241573240744877495418920965839565490221924874544749375494715974847651535945040441571081080124950859879638980764448967293367214314411771920982443294748745043533576942915136698147227903006033,388512493201572101227375696545267113240055852352973752417177508884433507674686921334595929383462558978224479382910656418273431830906259469753552757867189755659586255834005989487546736384070882356077400863337576049859577653284781959607584207117235061043417838262157240967337810353982285327048110512127836011110900308566,34141243510911951961770114873072982384264868577071590904710833358814113496308060971335703580815918502245229926205222219605797432570091421072744716723787024739841037806020441959968913877679454489156106082641413088830070215134108186446493498168288165961266879926820858286392360585125387281544007785050,1850800570010643445263201022847051226024182305731801251004142554388192451839587476151646645085524290825451144945930676905643279014513541006993572169636615183022868669828062523139739328797980088859558075730574236378421401892316666017588730286837156717195847737370110041199493388890,100332099942147478483780706430498944776405083401745788484331344989716868819744958539396768129526403507125954955018500035553000815263429832156072509120229821064376088998013843066032580499757074573333624178645206543546793140796629253836351453540674783111402101338,5439014036365452495581490406559738595237064579941007870876733183251944958134689371897318705906357812267919896981906594499901844657637023835681037193661378563667719971270252315919668988388821028850902035794549805243849956080849394906179705434,294849541720328800638131007290962363795101471023412242032790750177269781166543685698994464344322834813810171817546744574187593713575166432537203386223458537788884028445040182965485246273856775915433676598822768792940976730,15983825684548359707741409955459039024977499965254818658995151702597875523505131147766576229580886219307906016461474429241042384550717781149536296833736482851830545149823294310310625810386369800145082970,883147825047134630139366405260460139021855143362928088391765786493903517548014165151637535756793047275940159439435421245416281153802097645400172802651805452118716025593905714256812634,47875553256955792925089449538951446802067412977757133797894683236096584756283439809864388225813095476984129403246685606093005927646455544544785053484324918956792410,2656548954098290531336951839066297554832136639801531745063782053434870275556600876617377401808077958456376543158054716488312998309942344818760282,144011847702878415106752033314711583246903504626065696687832174728103818624143242702546322969892472644890050193592139208596058,4978240839320379903285920281575271523657967234218066984509746175650218584983322034245441253659920014645850,269015367604242779192106291925405990944364443251381949094257853979568736691106386418266,0,0,0,0],
[1966028764701697194088728374941121983698198919565044859063154573785290087775267196207077248287095916309446860194015309980560969316313818217851999271628688695025125532579343615578890364616372218546430601094060058038826943038940493689358422729510009912820985550128459536484627303987625376777938227647862140643805333497799686695657191711607280793896027948724498394198765225778920814504585649958193805496077669638197580914202771366067381977773359894759464337385984000,455970607542222881155333306417132209944583704675235729108804749060821062630709485758977446429187225240607966710371920668714975390953529040364406550175920594383201470368737260815903496160833199974865976965856859506998147181842634256793016906696382737214112097220422498972697431036900694650333625669824747644260087172423299485778345008136773835251231697969887178310717195710684031794277533519632824441988359895601059764287733331695002449315125033698332752,15307765481378157363276790369260552956073160598782561467835607019926728536643006258266428263759390335504547283841843767772564610389770940864554026964499713391052449449144153177909864225214724651715648562778642439972450337792110585918050241076985096900127820523372480363536684364414119454729839460352191581824887431385562447886430640448499672348347799973534551638259937419614397389273013323137391201143480395588459119046489899942285392,3541635803298272867120534135574517026194547746938658088147564618741441794435925254623229699407387613251697016394271396848252485622203069694234083477323855661099563885654979984175148482349434573232940870421556837320071161160074764659030185167697991546519707793555602479384985603305599572149803708406330226193866635638907861273989643782342509205136093028563084026808717691928324030801981981088948098994163565468355746564411472,193211163752814892010970678111283142057150587356162427233563977467716658254628323551021664972652942599310458306950908989126002123496560051162455839926189115146107104857072553946024259800838487022501552951164979964297107076462197301518953681022357066320986736954390834823680351493483356039136829972872445837160062827036113580066003808702497913651614681076974285841041329208987474876265881875413481313800272,44701728412048333470262690721018985413400126772012586490372838604463247802125184810559280623465797889273546788991782918925827842860845289373890717454096061309721716202137823282109492410017853960488532364842293862386191790987231889733619641026749581956313489866477289498818744445803465366580671951139357852486713664670155592154720524537753392340607782406092003355652178667743866573389910319829072,2438667736589611202175397558817906660042143742898311256264239979368218308050298944519078422718538748400537589605790918902334043350396432387110610929901536172070294766071916459406133786479828372498800153840075716961684516114871966816226543907506764339353706733658581625824477301877545350821350231678071591231748749683024541656982186161544688175281851591186981686231628302520400,564215135041156335143436499554819723898836895629594070061059449008102832814008542289832194653424901053027184435604038266132919851672958373826070813966844866906059969484984906479495752368291782509904616656907418956983022835600939645828281863473971064214468375862979627053063944997904358327364238998459185311465146266014435621677132668991819227804106254570167011905616,30780314211509706652947612342597590207180506710737662122953941062925388334627835132886984150660876592061932842581494608103229948749252257142797682683893122977548331240635558781774102792253925234070727579790415369145771175908507516290289984692763304076509070600936694704421213899031192147725974979211008511364877754896506223697527929991302413815888,1668648452388174510557580076567142434950368483069426914978178349285391358949345334171014190076697627594132005946230071512609484943018215711565254522595039436018089232085503518591929580413452883534169209241702756374117409838146960857192543514843839746588422682771317634586738535308618133256833189536718021250778876101682925999441,146635524324139052811325685650011650361601715540260538386424081613012450809875338613060958929563651292487398932310522906646379580524104758250219812288705692488969504522953647798245981357335674582212794202302153831370655866014478881049217976811508300784015951766120111119284559422786924115214599657479468620374,7949127919613871969322214505401833825810567108259959720234679431619187869205083248202502277190444737704375975878177560604458527596226068495052161654627598591989683508740652409015977864194514045546429010776920857418015619697085168590589189885535499028880610060940129781467048940135496948314,430923087990526912096701800554769864777169865658650590845936535158527407880326722949350938966160381050304373419771447988789621938390001384232275166585056824477607181759202799549102699613275946348004123285574533443561930223780913727976405998359639861121741059623921532506,23360387408674573172764085799111821136852173737886606414694159869385428715949669006406076810828638468024602919333180146703523559776626342394948651522425993187610259897737506322535820668789660465733186322362213978283568746095008401373576807169623211610,1266369138929399777107676606878220908866815263047047229856954364306905757258755685990389360043428329554331520039634397309760940021664784975395844226789832261796555636965351472058501310787172544443620710215760246146476100075837603418,68650008580100017475193473783625389279866089486629467340402628249507771639493234366210315023427599128481683519124946084908568615765605090577349317867760456666772752256604799316845763253991083539448746291618528858,3793091026110972894957634632754758659014878251927224091009326505748713155596752608764684036176551565954091187357478169400093789522517516212571085923521996166492562326246815490657575831137566298,205623935516531415131007363645462494280604133634996803197858935866499644081047632429949337259920366446712054439933078650982579237461599193546930614913482211990927409424514650,11409790878075163001837032173380981385657030748333323395571776976086314846211753102376346418940148833394174253347249042091349023019123629446680633973554778,618526176175893232327656171277073740562520776839830913321180383332382842473219432209879683134976615592638440103581726312496691475791450,34302950156870279826761654095095188992874750912137398160084419393129108931447096487302782347773560358622003910819418,1155412205981640607474245825175447602628517439269933378164574304235926478077264649823155985989210,0,0,0,0],
[106578632892928635628308698038626513971153929726683968769388560130628582153402249060646027349917147928945138047230782660395685490393331179746544026193382853836293064515001474656317188665948014462916883731187113494772829933669185168893749609918937207602665157085548784171484196312019466058013411637737398269946473061350611740634593342983787175886572484366580535646558773088517355515904806650256877352798320871321698106255823285791482930166501376,24718216164340669059776577467956208621014253751064220871337236848636513207605593499899344219123029067710152067471750457652411201171952265436319349881442855890309195138586083676819946551270960713478644678637840512841643453704654071834103144675070310821199745240462844289743007119951231066427379052707248858830476688737111579334838343092104928549331330503364575899519759518486443350354606275796422460940230265177714459649118671310164048,829835629540440589128890735702904143731583935641926429629023352929473080572843934848332117589083091442123643992445667065005206327263958223541320366884968615564502773261903294954733400070404333453481129900170976553574810508090875086384171552364067341952040531275255222654968119390293175841578013240972649479424795971453006516399121390181068473750525172441807363567968244063687563464411349377434145839032013304107088,191992461604421604626080445175739202145654584648048107076523720204135850652062592417878991908759931720790968133346124978845324448608205283776954716325140337331997145547121196895503838486217157456458982587924144644097145990823433801116491293094483132056113480320655053994149952424803894489443594428310472328327745204286145412641035407419135374909075811189825652432493961531343114952922220184782002734501968,10473998174462722686698576570921145524061597357479279099283637863061327492974232468025663472791308386941007104752418391796129429267953571400980626936334464280868318230398867683279235730284613957891774616230765079593284163048539622945776361946556874548080385295801958391442873133900517406245620517534391951555795766378023895939075973673173143230230861643838696840394071499760854700658768,2423285552909990073464275234640669273321254079167271860667783056601584125808894520457503623181623089790842519926349796597548000453780882462961340993099806077769326677553996976451636323849240268096226901680739918009483714383177002233859416751592671314630833137456307648027197261411943931933090504287327490874296227094355994394958245932375484455324742700030272836542404353855568,132200442899038216860963617012742597628250140691326790853585107779576173850664692233475989834649732906074470198365688702355524264918180455010571549347540505239117904628504458341353851361610749205375255079489224116240100052512266020852751096363562863253432690507275161171897088503146021713023629852341400043439203402369433668733604068844716103235597159632976,7166790531528222619985613153757052706285640017932318297293448563836020857248437542671953786511150541679725184284558752826149005549709479747465129927303418097991907139276620167026916877768773461273678772256730796512053475959789956638065642697016950720498964170123545518240241707090537578477359154027721248550432432178469095511538204151888,629794781403989735181060678271576540322065942422913983689044040914723404269223293180022847498036116606425653268738100810015087025818660590324814041449809605096611240868356605842603039445119232005504366380263878283145514085165317254333207971015207574000273848079163060068365992628628482188052716470182086356938618377553,34141244446462097056170026586997691620282946421189818464685257603848280224315758067987199509354376399536165625374310380800630673147153233410350267131072364953679372161486933451698344522358684927574069403809036055352025882325710794221745786406493689689684156791031281665307066335698143556971479571030,1850800570010643445263201022847051226024286900440617787174374392997429392365662386870913337847030876772386444412941621026168204465186728709024724300636046786430401921630840107139370832690816802955653848680277255359289007884467249544218336370833614129571435576744768320326344843099,100332099942147478483780706430523297629781626590733050707535230481206047953943101964538849535094664794773198847165898746307502262069246710911177603696719792176116080158668882492568584860528434217046966707161980833009028129372941450215552445790237451788568436575,5439014036365452495587160497086207458246367974460705161603013752862630311778556591184788604032245184118511352423644520476142748491461419875719939556267712428085689945694365922589209272673503277986156540860471710838949034289251936732146777951,294849541721648971464984461173304427272293845604482991496948371111429001181973929870667971106690809735827208157836824095781145085631511581252922398316373684685012759283332904451870979230874508230515702341396171404202688351,16291201907897710650585484053198658828841717669453496338616757925652242693187232268421384998304232761246376519291532301686047084139440738547839499779113800646593942184610658500211783766697686649635028831,883148078318315295344276182392440751730810888238075095628529648100509516010927085107180427825505817156703349433161842367529737545663073433212450872853162341470331211684735094909517663,49004678675531948522759241106610719824072171822803247416724831096028982951709747452679626274566565369051114559437366477942783822563563051527636380179303635462602591,2656549698395395776490800138334568130917115418293789424934057750126640340790442163716984959144866560846646328982105904909390503428582041511214943,147330049093064827543800610731477925107194199621053143605542245347506703913694705222263772831920433131916636462273521594089311,7986672976257807907374034638265781682408648699765853314276180626214941513217720422274456198201364285701983,278766799906930071510862292061738135793372908485798608939606333363652610957441929002847,0,0,0,0],
[5777639266152413451458914213551343599936938571976764070301292072904640593166252440687054918949853420071543295924377314320567001299635416801183351896946418690931554274805077997204647264150581979721536489066203463718046181135591024074937968792812343732350082862534237068267430640408994214756095558897959651889186949379207213104618360372400057920024337807753878301216951643107535008026020436866037154879489080910875731627610112,1339977183267223294554252529173276330479682282235878898172546944689098309916449458647794331588716969180002679306617025328861748303648484215997195030311924743592348528849226970729695499139097346161602572144470386973464783600865149028352271821748395464542362510240141947143297251364556182301911855034827354066308957100386063759588254863712937186373895661877895727036300874400294021700534307717647342612196293872717904,44985479617681096310487640581858144620701341739894484280359483357746772383240924382559429916155710831662743525514876016433937589098985232609455057794295549580110823412936040615008428167690092796436050255234102529000606068110695590164640618824650448372151044858141068404022283827141847041985513375485914056420332214118577944593270033923831912125834555577647139361882277405393631208625160787595344,10407932198617684997213699557124400840466871571730027555109248966305835840251696489571484218522499688502065951929466412742766154677862026758285570746735407869675208572444210721922612087980499919113898398466115519323045242686882037663910401304600060948177171517328149017776021285344587209006753668821651272643067569271296206575142592190993917042865188164194829229170357293596375119827024,567796578768084571271994514115598672079421519976647397564782782133687024087456634821941658117103851423195085042760132151196541859221928437233003677670713242558201806590928119142368459984830293310813850641441764723911043459663698681093842361069204283156017302482498898077624737969189229721363942152405603913179299619048365825757722665801282984397575827276784387231824,30781130950196173053845644485893960902845117511448160628337919762072113895102502636365577125965283957058688352980533888976801848265281915840245164674778657961211886318895506764231421753134318977533750898096101109422656822306302528654028777385570857833399528059348379045942798534812453413878710782107639493594812415154243758503290275497656068345936,2704947989321604876522356251767999047044098529861834560965521589232425358019357392509424365422703492408529306444834401831909120092487274890254214483301759378213791371508239179966888059694708541094132753360376481507586718895928982484523810782694556261751613108888280428395016744024192269468021442171925396962629441052129161646160,146635528342296329759828139206605584336608505145530511714000112341863687309279755320614346158841188932317269464398181487443289816219167223709494935187608880114062072846982970167470049810002026144727943192915552136378355197498159503835650359126810850598135879331522898300692794414959942759650812066099633657169,7949127919613871969322214505401833825811016339113661385949826267183810652279672024987872636553241863353307983651041977570900213358497942107736033336950605027400551585940256670112126763652970783077869603902466103726792616672446785910854532396787932106460860203884161433329876123708508740182,430923087990526912096701800554874459485986401828882429455173475684602318599593415432388269770704306654995121529193669326490422696408035349207117157498146150543967960351068999064657199819105736536714383647175455888627587934261742272560412869172441021575188129764175978331,23360387408674573172788438652488364325839435961090491906183339003583572141345020622244654051997094845144353586044614878808165024696223065938969109360808212175361199762648530929068197821693603008743309744189178489021523675551659507635172844456921472863,1266369138935069867634145469887524303386512553773327799467639340613498713406512599736680587598516535427789244840936982290686185153408077025922784341482695821361355001351052849464356264283462700504840557640005795943299080539269447519,69970179406953471357535537260817763860936838950768105639964907501468474189376115419619684381604336725072973607120302576658268045387655890285325025361956709102587936148677102205305338865174905840582346441098215263,3793092113902410871320247264167264066301488317181078977690919193652653242200098426966478053219445779830983345012802354272544581208780781083317674951696825725605260126418676233468103840669581151,210473492262398314308406452234671927517496883590924284942833475900711933525464037392935862978876668745993510088109725963034791193931460739758748952263022613201320856950619999,11409794074806888537004520730373316648320745096548008165872330022988731702762133142940790728423913108732535173180027665107808198277561843411826787865280351,632777742572789871755937385938368628720427411891911777204332434706510954166573261020546235357008394515876349561090676827576299266457439,34302959554100804904926583713365686601330084245916952649774368347707035091368886135661130739129001554542555587100511,1867919140710118237388220017892379487515530757382627600042457013180880739533318079023073671987039,64905453451660012712437261841664588030747349487105060587545468789445523095391,0,0,0],
[313206452210000111446316690226378764112159323828924387811612236595434248757281370196173368407986172287017306854814398032537043470673055562953114144101415095170651057914742109258574761726348784894414399726720561469692465026716555156937139012220439295071279672568941903453283034085253189895844936853979629950874515334665162627352178878535445358950659999218970973496444195559151988177160640551665549639159808,72640308658966520815488523172874661209212062071059772621985255218354658361833579819407483265775527803967202362132493043007461290693311965326592936730786765198964064505178407005382316179332977241264180482395971376539900595538094668524046496112310103190465354000914722801658730657364781800833841481493313050076245980154796854656612811204345071584468212083786772588982903623241301236775237786275920,2438667736589611202175397558817906660042143742898363273643367208717823846648093689534375254484899828657831653785127485323179062740277398891884428060297204534469349467795415540466117850366126531909104509364519433654969436019963111698669425382365744308567554174087454294711674959713799126889087637612305744834350111785457802749780568535506014664925606326778330908593881516871760,132203950764985968050623490098957295401622413064949575365838356872813224190309508766998735032656762826234961751141737620752600174685640684494708614758606608652770546867905456031427221096978316745437916328913113985522893109408237237248059668592380636712642154917703718299274555608981215371833506267714310029970832128980821040158533924048984619596411401408592,11617663151517250170897638314204698086413568655558411703247669415781791498945162492240339462487646412243119861515327990871511942972678211703527621789567063571206951278712557024747810860381758359569817277529045449350976258069322513198484892743306158942454351951541896258898542523623394512711467694352129874386639328186374798158717311258704,629794798661843829859293392472906371896703385155501268381777799645887077663133181302763071295710648736241574056114863784071183526151434428235016429837767431893051479205262166098546402447286628291104499494928866649893059700299863911133914816476147102944074189949078371275899645490678342763828962907106346497838945407056,34141244446462097056170026586997691620284875853014821279472537714436255213358685947770842768121178978532856320435733890945046408886472917376047689584963912224072649450844278736005179660872608145193544533412672902369490227038726675898818258165953404292471714905662126555050880865994872864610471712081,1850800570010643445263201022847500456877988566155764622738997176072018169151032438857359300930911677884158005626067695839673777981486352598011186893824872908010872057715251942232307272073707287459352987507657448030030245704764722562041727995060853308206248475239584682693105424982,100332099942147478483885301139339833800013465199969991233610141200472669149933553024986297310321573436315748855025344689023565921273043132487817541288942877241256879998396548096811826394390599038692819831486332615525826392938608284928448250615565432219060084571,5439014036389805348963703686073469681450253465949884295801157178257981912521283963365781726069971448435670307467584045158230568479422402761582209982466603417029169564288959201244730048821199023354605567255568144622462558604701423464395775839,300519632248117834474287855693001717998574415215167967803540424620670929857236832649971699081054621482479642409637606886059203481024151400169452332678165858995207929172347582639016539709726482071409458724601853385163874143,16291206579926361627875326342231871838560867998418809272615796278048303841357112576129458269749788231631225610549671736675219063280929149468787086774562116211132303360227147298423291645044923653515329375,903976765941909810480134570223302045976931618530516887529902640634550047593404642447213862653844929180301427902222263597332546882597282071033744843220578867068518851347660254876745567,49004692405390163781951702341107437193652148245223016731032834703870822481784330021546417637387497612627401263116389987547585020251323019923756763199709936330162015,2717759709986839398671787103128802942140499650483036537661503086634225901195373413632785592787383924431367687482946531994817118230498457908363103,147330089440874150676992270712683858185818678899299103232907701183117868342787324881066933609825591980420788068884837897813855,8022756609627794482347217049097331557053595628540166076830357304723720893202750622303608793801672722693983,434908815824919901180132296376949988192769409479253832260738650861167536517656363351903,15111978503796274939653757457077640115923096772074946339137407369055,0,0,0],
[16978955796127972112901851775523698985697095813301114723541250506335040712626171415367024313587629234747496882762789781531856753944939909706035615152788130703819742469965777879760510979311598791977131596882297132636105312245171966325864288761633577545420523427116961534050027680879950034856855142576774884916096180015818044488274517815327760891800029956892689259335753866649552282456064,920446104204389087334348657599559362154348325620465837792204646683899997926247420209271182920790221659346524115891015246197731654719575720588663784373794412268830248114568813173842513760529777638775953006734107690535724176855030782756831819364829780114159531781376641294876814714343261700739420710301031509814440935757492820436215668157822001658953251224318993502288,49897483291710882263855767523145750530702879174046247541193790946259306136315092378048307562637087066948237687842572206451672984731775843094534860051954198147848891262686771640198409335756507624847869856470338700062398182781352395408522423612782817999010902621898750398150019743639814304589341529461155728870184224077961734940383670453875642470480,2704948063443523812305053402340025433366507394793605828632833335308856535948695559799387762044222887428272785312510755427627134011088304381746596302100640634153962929562352910914478663475939727238319799116449735863708861952287043974376267792274019515639246799848168224596137958565179217657811930632601886411189549373970665443408,146635528342296329759828139206605584336616791992121172195875994593436698103927518378274941844369794935697006827187640537701513146110494756795681389830215821852049701174748842673739041905791202430632628683327216147282820362937918873654567854398103268357805659006221450630368454958133339978213431215476989497424,7949127919613871969322214505403763257636019153900941496537801256226738532063288982754114257199039608632357438469208463512890454430482070141336625668455305436666598778013407391185022354819027548067406526034782739313946761549605630436620639151044203670073329046268575552602761227243596617041,430923087990526912097151031408576125201133237393505212529762252469972370586040797617455460419669575272413327919589193328724738245858991860265652391579929580260317197771506559431181440075812195920644890496081757000288313083104496265027903637048909733964160908796161038934,23360387408779167881604974822720202935076376487165402625449960199574006538640742261528402516883558286083235903646639589381537200506140984763023753733064218842126322708809201928668467090749377517355956608611607188114306297722976178507053148580094091099,1290721992311613056621407693091409794875691687971471224862987076759734849314738786633866456951632713529573303203127822377527458092628867034380958361797255937956350158481590788520981838005076903082473433595029720924859112833977098079,69970199473163733279993848605213193195482319758581765537146413027659534079989609149650551690168995547208060171830035557058932414119665483905259414403984990494941624276705186015033987455860220124874382599578918751,3882550646064349271793736036788097704600809672017893192064193496849726437278000805958980636617577420899468748171891351656993530236817991739242040452804349684981737308258851045566415891955924831,210473551231690327563566236606583079169110003831385727448681562312010475645174912700559743848170187361653682344071675136116156677649312735930033902756534540262801752547344223,11672689072779919807699631445812789848809492519181610355000686061032668716333111775338746306643930290517671765153748335305157885012535950029399736425856863,632777915865309402809458513278811987677968258202398038976338548771797119002054029570989967179079765495965454126539070570379294994808671,34457477262119321022995960979114458785204318613992599005016424846268194838687618817629579617233442350102052264165215,1867943585297976267175600598409505804206972869330604504994117891725083473413485689589952879214431,101260099527723023360531706413535686305941086979699441555646733169571332570975,0,0,0],
[214308058890604667210566964372941938949858628055313103473850944068365663043051288274502056988209716630399031580660748109793432355990250616740530247833008032008024463061370312372031065253209372241169766051854104356833375705844465975677319731521850984087607109470441112554493888028952418221306777422204831563675415425868497844494657866564228158731094802305024,11617663469868467916847446738586758975889557100422091521150084943024941857525691562513209681154871288865310641624763695909462562976797236968546544667490932318533613992167632246132127551410501460088544860437836372473491080506010347942817324033909775201692817822367208034941365634380430423394342563228358979999542901824481961931685109960784,629794798661843829859293392473059237234974983337173967741403059326809875814175596981759138140599895873824039164250626442830534821139462738184360598405479262328450296897875639093869375853843992543499446362537912835553674257261087918132325482997701133998500793027938564180616582742172260283343477435405072251736759996496,34141244446462097056170026587005978466875536334890703531045548509084018271019281633299422470419458897865699245418508311096347500260686905055990328147539431148064765697296496842668254274267329201983002997316472612331296336408183613664195073704426090667041510811860303400007511143810737079817602076752,1850800570010643445265130454672503271665268676743739611781925055855635126917267907026416258775376371687000299437204405524642956488961167041303496510772369679265932853905154512760500544948322076982876122278680859885004553867705136845021557840497852941396888534583443876703473309009,100332099942596709337586966854486669364636248274558768018980193186918625553815636388929199848578555624352045530676743446431517160594824199076538119603155449661096920734343589932650429808445508248170630455801536004644638728751683719028554298202378226244714633814,5543608745206341519195542295310410207525164185216505491791591575553780481434495669209753754219427159923913181328573167189465499772585714701069390421888598454373826411207897897641807237517250608099645254981066035637521102042756062587702419291,300519718431834664090840390840565879882326298309323298324001713431704810094566246056612652714188723365687364641228067534239050237812587671465855019328582257550785559559392072041934689633455608443102003075348904837354823519,16675428049910051233875511535661532523313146276437337586736757801585272009376939113077889619332144743958710682019282540496210638524341491536247541643745604323354458020314292210596181097091318223875284831,903977019213090475685044347355072343338306319882237462463834990524610301147239349240344368186220931075695928103070426735307042843399009530010119871014096544901669887886795329696120671,50133817823966319379572526051019128539210441318432297612734073487826273729322897482533870509813959516507634862506687305144522299210330444320796524483550709077196639,2717760454272543425987914834001279667732671414722229633237283376935570841209513862424473267131424524415243939601429256697637710880401603480731487,147993737943466103443493021333423537295849984776537864270148165677234007973906921394465682514490666211349119732751016193376095,8022756609627818926935080779560849912990216966948643854729718405267020848788515928551063821165157247041375,434914507274046067113927186892600946307649128666836478172373101590928184018923436326751,0,0,0,0],
[2704948063443523812307873270112862643036316838068392508566686101433191991946132484590235688489212285539780452368629140436192839095348821415451962282030805140266076629519968604696745426104665393885010750463523476509907898036132873823327733092134954745523096155170888913955693315506224790122587362639928265764974825905745778708480,146635528342296329759981004544877182518289491351746431876798792744479113782923585223164188980918075244499579224757257187429202973053076387218013716176187043459167508596298076009249831041801470585023672894547981859804198643945072475611691506722862856091399068387734824027409766938831790268413408620265920794704,7949127919613871969330501351994423739511901405473952291185564313887334217591868684410287743218204595583110690741713231904854221519472864652950381624304157787569695546568491301995765213950339504494940679408879732771452230712460800044143950570947118353253527979458767160524564183833577001040,430923087992456343922153846195856235789108226436433092313379210236207838755096329677437410301867010543996038198822999518153196397295739552563562910533187105220727617351098702984698363822434465599663382704327946270104727139561568487985716800944929589367591555375432013137,23809618262480833596751810387342986009665153272535454611895916603455756376144293134928893486354070548599844269177040017086398833197551948380328999989264208072084831260443852379937160537969770446743312433345771090361727001844312559683259293019884100182,1290722362467858287549305051816088404228055779639283658192438971037154085087920544309079743543914363343119684776778838499217199264142425552351383993346834066540903344986344190717189659401398479663038574354764597478039399213670801243,71620418121164725791179769380937019912870320824162540328350147750450959019083429463894388583186585423832508357667131157584115203332911527688047281080765214066176897144377819146659088356650013909978000646570188639,3882551733855787248156348668199699814352109107925300054735749591199063379674624562278102599848389060085686265946030896038028166472362746548814638005709178281863698133965321877361238370391367519,215323107977557226740755009849235184546329099124446724717487099157968305310193094685064522013522958539048495265900090401422343050889062314867415140519599366011460409668616031,11672692269462677485357890703268764995061570347255621369922399848972876862709636763111658528890407129384494355673002867532885902853745169942065648433577823,635628264479981211174355510631284404402311969285627314004559051194394606176004510494824278616165783582813086713891679049476633383616351,34457477262119321022995985463332035618257427882708929446047250579385353803021488691587978331038621782486242457239391,1867943585297981967851738373829000928770004986212660439720101289350265037690689727374454098444127,0,0,0,0],
[34141244446614962394441624768678677826500796015813501682087964188080085115908528769847702779222031295379252624836771621112402665931004547955488199842192938878123120413883633898097062550562319509873661820603269863084156847903144381167390391735190686088571850648035484337037886580406960366615432007680,1850800570018930291855790936548385523238279471391502669442520741384214828573441392989517975416703107032978603077153489167160401088110623305661470242757359706629251044208551122251821258574685137756623711572108611043840955918649545446881994257230237439155652856124153973058495844432,102261531767599524124867077442461658407564128058175725785215661355974157578988926772846220210096255958011528442057526183528130171734725526438299457695395531674264994096855566282081067273583649079750725998434151390638586645788867242117174413320726213221219112273,5543610335015309196186829185077685102804404544461140327466923966195944470071775303705327802378726749977981354009091881989839823212102862811041369657198230935860614024328029948360949408143291079672667574418716936044374719703035376798453602902,307607353556248262701924834747946666361478797428805877298544986665374513173050363058827930113472226118946497063109923608578595137922211637631071049378505055924555096651045146288178014091646900268214694259750040959889383259,16675432721938702211165353824690865899659580047162898146078029965702826041625031518833381534549486610143325774528845542488548229344501248870555941088547964805960416107162963709322407408059953764657733471,924805706836684990819999437650623008239008077592640919528644508786853249073130466773674538908010945165945068059295576415307645410690412423854972422678450745559717423896216890572218207,50133831553614219292207659426081785952099046147866257286285017580140038453523131242227438217843672365366310930240807497390630092415211550185251090353614523667005279,2730002608354757748688326672038746831382768334871125804642203238639300342581023842712830115680775634224505241224793263827368310686973943286284127,147993737943466103443493021504302500169522793265313376299664528887608881474840745025728848796653628821817115715516006861324127,8022756609627818966720939692343781285420796921540307513696516117756762393120862659801180021893810131779423,0,0,0,0,0],
[439209934583116825798036097768867030436871284097028777841958911892381324718198046318764145644806118210639006439024458524584938497130443270880991194428025935488183910059052688962155308620590524604947332856985141987033553338450046166489506076484522786642081716394961932288,23809625090658356656980920416913743577739888629844702637525452317035904208079633102105333252819489484332443537857253063057498740572561230983922923043609136313342820498271803453377948454646975828818160045987802779317717298220327079893572494427094848849,1321163523533195584761583761492712180421409087817286242445316019111276956266372257707666329754996827977554415985104931525203456502152518040246997733353085458795320886052950115318940289932441045162730276972931226791413703752464079446,71620438187374987713638080725315786348959513835658785123056794039557093457863626708148434459407680321613299841510306750584568724820724433642661357217368134834268288500313798082865300751663441941465559128025800539,3972010266017725648625957807447816894411678244740223159646895903222241918283310837753132520313122861270084254269060601247869525774756346552524404492881983382467411159036724003956560449127784287,215323166945945942460604164875727400085537625757880355226515859991796116429030457802032860740122662089727164368607655859489384249627486052482796488619689637859952897250238303,11725271920878380896618949953370935285612616456215861705639947899489377830565679405184138116641899186665459789663187378607463077570658184006908984359337823,635628264479981211174355511365203961519134853001090002398400647785247596752012981803254309255480941587513609844314368025644876794117983,34457477262119321193874948337004842209859164376273098717109608818847881047486741466460784973287222224049192254259039,0,0,0,0,0],
[5674354126273642567989353054584436183881130518600719795279072551757152911992973832059417901796347924851397922330596716892590780578948637874540518721068072405551044948435659163676137795590289043609745699199210132881065644205401088401626961157,307607439739965092318554215142073600304460466667690473717357592546705206497053630379368650871263748903204417684748242704574409459381108146186322018286489240614832799520468913818647848104678595216345032932407053980985334358,17059654191922391817148876119664238788094443222706567120820612580221832060763094471544178867276138760753650471591767870112044675596288051012643346487992008672204699995056764662452760910873219206838427483,924805960103986022652192656542641087578491705207583339978748290690079148512803713427355042736528420405200899111779125021393688365605260166335724431910859543029024174582923726298226527,50359659436879745544409547023588892008638607004438541942182354979450772889815321544145191839460275200246220151163979739122728201805891880844064447635444104377081695,2730002608354757748688326675190907327094326671853449012653692344942853259754211770190852099732834977979781927794319948766178313932432206223851359,147993737943466104177412578621125383884985479761981197354565325524304837521799479278246093294063995984020409150482209400897375,0,0,0,0,0,0],
[73270656835452825471386773560269399211076780799590876984553171485452744766100763711469470974184110180197290174209784182032334782693796278662932584796807823580937523007284021952864720832864964610651241379419265546,3972011353792500726532282642542003901688118341269251104369095243386258904712368252197967494525271699622334937759075524995075286414573129116672804959353504481678173400823131289477085009725562715,216293090319096283398040720096488431725978566567060064483597537505003821603680217519976118545460870629739305535998490095936145548256005358880207301517918226935088444266717023,11725271920878380896618949966909361526436907762751087214151098795175105739571332551669697637903888302897517754198562246069217475952145608512644254430863199,635628264479981214326516007076762298501458061012579106804779789422483330290722450593842356623959714649750138814904975729901098860756831,0,0,0,0,0,0],
[928971749271292741469732644363332413100814544968403967681170242208474115790216277708348571357625758937313722053401243647860952137741328340625277898001329888064739380827373762844237583,50359659436879745544409547081735989952287158248384446573222717727742081744800766368561581549447370443385925499298047614489419662586478209095908622108178669027401567,2730002608354757762226752916015198633629552180364599908339420252051332630703819097513528700703421646128358881748784211024643692644636564175920991,0,0,0,0,0,0,0],
[11725271920878380954766047910557912770382812393791449962442407650160550562090548486120840687078568165443732116949743169034551892977223642344728475530632975,0,0,0,0,0,0,0]]
def selectors (b c d h : ℕ) :=
  ((((nhX3[d]?.getD [])[c]?.getD 0) >>> (32*b+8*h)) % 256)
def firstPlan (b c d h : ℕ) := atPlan (selectors b c d h % 4)
def otherPlan (b c d h : ℕ) := atPlan (selectors b c d h / 4)
end Aster71.Contact.LinearFlex19
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15400
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.LinearFlex19
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71 Mix Mix.FlexQuota
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def planA(b c d h:ℕ):=(firstPlan b c d h).window b c d h
def planB(b c d h:ℕ):=(otherPlan b c d h).window b c d h
def cutoff(u:Band)(n:ℕ):=if u.lo<u.hi then u.lo else n
def paid(b c d h:ℕ):=
 let u:=planA b c d h
 let v:=planB b c d h
 let n:=(side 158).count 0 b c d
 n-(u.hi-u.lo+(min v.hi (cutoff u n)-v.lo))
def paidRow(b c d:ℕ):=loop (paid b c d) 4
def dropSlots(b c d h:ℕ):=
 let u:=planA b c d h
 let v:=planB b c d h
 let n:=(side 158).count 0 b c d
 Ico u.lo u.hi ∪ Ico v.lo (min v.hi (cutoff u n))
def localFees(x:Shape):=
 (range 4).filter fun h=>x 0∉dropSlots (x 1) (x 2) (x 3) h
theorem drop_slots{a b c d h:ℕ}(ha:a∈dropSlots b c d h):
  ∃x:Pass,x.Ok∧(x.window b c d h).Has a:=by
 simp only[dropSlots,mem_union,mem_Ico,lt_min_iff] at ha
 rcases ha with h₀|h₁
 · exact⟨firstPlan b c d h,plan_ok _,h₀⟩
 exact⟨otherPlan b c d h,plan_ok _,h₁.1,h₁.2.1⟩
theorem paid_eq(b c d h:ℕ):paid b c d h =
  ∑a∈range ((side 158).count 0 b c d),if a∉dropSlots b c d h then 1 else 0:=by
 let n:=(side 158).count 0 b c d
 let u:=planA b c d h
 let v:=planB b c d h
 let l:=min v.hi (cutoff u n)
 have hu:u.hi≤n:=window_le ..
 have hv:v.hi≤n:=window_le ..
 have hl:l≤n:=(min_le_left ..).trans hv
 have hs:dropSlots b c d h⊆range n:=by
  intro a ha
  obtain⟨x,_,hx⟩:=drop_slots ha
  exact mem_range.mpr (window_valid hx).2.1
 have hd:Disjoint (Ico u.lo u.hi) (Ico v.lo l):=by
  apply disjoint_left.mpr
  intro a ha he
  rw[mem_Ico] at ha he
  unfold l cutoff at he
  split at he<;>omega
 have he:(range n).filter (fun a=>a∉dropSlots b c d h) =
   range n \ dropSlots b c d h:=by ext;simp
 rw[←sum_filter,sum_const,smul_eq_mul,mul_one,he,card_sdiff_of_subset hs,
  card_range,show dropSlots b c d h=Ico u.lo u.hi ∪ Ico v.lo l from rfl,
  card_union_of_disjoint hd,Nat.card_Ico,Nat.card_Ico]
 rfl
theorem row_price(b c d:ℕ):
  paidRow b c d= ∑a∈range ((side 158).count 0 b c d),(localFees (vec a b c d)).card:=by
 rw[paidRow,loop_eq]
 simp only[paid_eq]
 rw[sum_comm]
 refine sum_congr rfl fun a _=> ?_
 rw[←sum_filter,sum_const,smul_eq_mul,mul_one]
 rfl
def pairCost:= ∑x∈(side 158).tiles 0,(localFees x).card
theorem paid_cost:
  rows 90 25 ((side 158).clipped 0 paidRow)=pairCost:=
 (side 158).form 0 _ _ (fun b c d _=>row_price b c d)
end Aster71.Contact.LinearFlex19
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 15400
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.LinearFlex19
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71 Mix Mix.FlexQuota
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{V:Submodule k (Mix.Stream k)}
def Closed(α:k)(V:Submodule k (Mix.Stream k)):=
 ∀{n g e p r:ℕ} {x:Mix.Stream k},n≤213→n+g≤268→FitsPair base p r →
  Pack α n g 95 e p r 1 x→x∈V
def Kill(α:k)(V:Submodule k (Mix.Stream k)):=
 ∀x:Mix.Stream k,(∀y:Form k,lineX α^158∣x (lineX α^5*y))→x∈V
theorem pass_mem{x:Pass}(hx:x.Ok)
  (hw:(x.window b c d h).Has a)
  (killed:Kill α V)(closed:Closed α V)
  (ht:(side 158).Ok 0 a b c d)
  (late:∀h' a' b' c' d',(side 158).Ok 0 a' b' c' d' →
   b+2*c+3*d≤b'+2*c'+3*d' →
   (b+2*c+3*d=b'+2*c'+3*d'→c+2*d<c'+2*d') →
   atom α 1 h' a' b' c' d'∈V):
  atom α 1 h a b c d∈V:=by
 obtain⟨hcat,hwF,hFG,hwG,hGG⟩:=hx
 obtain⟨hbox,_,hr,hu⟩:=window_valid hw
 obtain⟨hi,hj,hk,hz,htw,htl,htp,htr⟩:=hbox
 obtain⟨hn,hb,hL,hc⟩:=(supports_side 158).mp ht
 clear hw ht hb hc
 let T:=Line.room (266-2*(b+c+d)) a
 let o:=a-T
 let step:=h-(4-x.u.z)
 let a₀:=T-x.u.q
 let b₀:=b-x.u.i
 let c₀:=c-x.u.j
 let d₀:=d-x.u.k
 have hT:T≤a∧a+T+2*(b+c+d)≤266:=by clear * - hL;unfold T Line.room;omega
 have ha:x.u.q+o+a₀=a:=by change x.u.q≤T at hr;clear * - hT hr;unfold o a₀;omega
 have hb':x.u.i+b₀=b:=Nat.add_sub_of_le hi
 have hc':x.u.j+c₀=c:=Nat.add_sub_of_le hj
 have hd':x.u.k+d₀=d:=Nat.add_sub_of_le hk
 have hh:4-x.u.z+step=h:=Nat.add_sub_of_le hz
 let γ:=(x.line b c d).gain a₀ 0
 have hγ:γ=Tickets.Fourth.capGain a₀ b₀ c₀ (x.w-(b₀+2*c₀+3*d₀))
   (x.l-d₀) (x.p-(c₀+d₀)) (x.r-(c₀+2*d₀)):=by rfl
 have he:158≤x.u.order+o+(a₀+γ+step):=by
  change 158≤a+γ+x.u.ell+h at hu
  clear * - hu hh ha
  unfold Rule.order
  omega
 rw[←hh,←ha,←hb',←hc',←hd']
 refine advance (catalog_good α hcat) htw htl htp htr hγ he killed ?_ ?_
 · intro y hy
   have h₁:x.u.degree+o+(a₀+b₀+c₀+d₀)≤213:=by clear * - hn ha hb' hc' hd';unfold Rule.degree;omega
   have h₂:x.u.degree+o+(a₀+b₀+c₀+d₀)+(x.u.degree+(a₀+b₀+c₀+d₀))≤268:=by
    clear * - hT ha hb' hc' hd'
    unfold Rule.degree;unfold o at *;omega
   exact closed h₁ h₂ hFG (hy.mono le_rfl le_rfl ((Nat.add_comm ..).le.trans hwF) le_rfl (by clear * -;omega) (by clear * -;omega) le_rfl)
 intro h' a' b' c' d' ha' hu' hw' hcmp hd₁ hc₁ hr₁
 change a'+b'+c'+d'=a₀+b₀+c₀+d₀ at ha'
 change b₀+2*c₀+3*d₀≤b'+2*c'+3*d' at hu'
 change b₀+2*c₀+3*d₀=b'+2*c'+3*d'→c₀+2*d₀<c'+2*d' at hcmp
 clear killed closed hcat hFG hwF hr hu hi hj hk hz htw htl htp htr hγ he hh
 refine late _ _ _ _ _ ((supports_side 158).mpr ?_) (by omega) (by omega)
 refine⟨by omega,by omega,?_,choices_fit hGG (by omega) (by omega)⟩
 clear * - hT ha hb' hc' hd' ha'
 unfold o at *
 omega
end Aster71.Contact.LinearFlex19
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15400
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.LinearFlex19
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71 Mix Mix.FlexQuota
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def cells(T:FlexQuota)(f:Shape→ℕ):=
 (T.tiles 0).sigma fun x=>range (f x)
def paidCells:=((side 158).tiles 0).sigma localFees
abbrev BaseKeys:= ↥(cells base (base.charge 0))
abbrev LowKeys:= ↥paidCells
abbrev HighKeys:= ↥(cells (side 148) ((side 148).charge 0))
abbrev Tags:=BaseKeys ⊕ LowKeys ⊕ HighKeys
theorem tag_card:Fintype.card Tags=base.bill 0+(pairCost+(side 148).bill 0):=by
 have hb:Fintype.card BaseKeys=base.bill 0:=by
  simp[BaseKeys,cells,card_sigma,FlexQuota.bill]
 have hh:Fintype.card HighKeys=(side 148).bill 0:=by
  simp[HighKeys,cells,card_sigma,FlexQuota.bill]
 have hl:Fintype.card LowKeys=pairCost:=by
  simp[LowKeys,paidCells,card_sigma,pairCost]
 rw[Fintype.card_sum,Fintype.card_sum,hb,hh,hl]
def lowOp(α:k):Form k →ₗ[k] FlexQuota.Output α 158:=
 LinearMap.pi fun y=>(project α 158).comp (LinearMap.mulLeft k (xx 3+lineX α^6*y))
def highOp(α:k):Form k →ₗ[k] FlexQuota.Output α 158:=
 LinearMap.pi fun y=>(project α 158).comp (LinearMap.mulLeft k (lineX α^10*y))
def fromKey(α:k)(j:Σ _:Shape,ℕ):=
 (unitJet α).raw j.2 (j.1 0) (j.1 1) (j.1 2) (j.1 3)
def column(α:k):Tags→FlexQuota.Output α 158:=
 Sum.elim (fun j=>stamp α 158 0 (fromKey α j.val))
  (Sum.elim (fun j=>lowOp α (fromKey α j.val)) (fun j=>highOp α (fromKey α j.val)))
def pairPool(α:k):Submodule k (FlexQuota.Output α 158):=
 Submodule.span k (Set.range (column α))
instance finite_pairPool:Module.Finite k (pairPool α):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem bound_pair(α:k):finrank k (pairPool α)≤Fintype.card Tags:=by
 rw[pairPool]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem base_raw(α:k)(h:ℕ)(ht:base.Ok 0 a b c d):
  stamp α 158 0 ((unitJet α).raw h a b c d)∈pairPool α:=by
 refine raw_reduce (T:=base) rfl ?_ ?_ ht
 · intro x hx
   ext1 y
   change project α 158 ((peak α y)^0*x)=0
   rw[pow_zero,one_mul]
   exact project_zero.mpr hx
 intro j a b c d ht hj
 have hc:(⟨vec a b c d,j⟩:Σ _:Shape,ℕ)∈cells base (base.charge 0):=
  mem_sigma.mpr ⟨tile.mpr ht,mem_range.mpr hj⟩
 exact Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inl ⟨_,hc⟩,rfl⟩)
theorem high_raw(α:k)(h:ℕ)(ht:(side 148).Ok 0 a b c d):
  highOp α ((unitJet α).raw h a b c d)∈pairPool α:=by
 refine raw_reduce (T:=side 148) rfl ?_ ?_ ht
 · intro x hx
   ext1 y
   change project α 158 ((lineX α^10*y)*x)=0
   rw[project_zero,show 158=10+148 by decide,pow_add]
   exact mul_dvd_mul (dvd_mul_right _ _) hx
 intro j a b c d ht hj
 have hc:(⟨vec a b c d,j⟩:Σ _:Shape,ℕ)∈cells (side 148) ((side 148).charge 0):=
  mem_sigma.mpr ⟨tile.mpr ht,mem_range.mpr hj⟩
 exact Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inr (Sum.inr ⟨_,hc⟩),rfl⟩)
theorem shift_choices(hc:(side 158).choices 0 c d≠[])
  (hp:a+b≤c+d+1)(hr:a+2*b≤c+2*d+2):base.choices 0 a b≠[]:=by
 obtain⟨x,hx⟩:=List.exists_mem_of_ne_nil _ hc
 obtain⟨hs,h₁,h₂⟩:=choices_ok.mp hx
 simp only[side,supports,show ¬(90:ℕ)=95 by decide,if_false,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact choices_fit (p:=43) (r:=47) (by decide) (by dsimp only at *;omega) (by dsimp only at *;omega)
 · exact choices_fit (p:=41) (r:=49) (by decide) (by dsimp only at *;omega) (by dsimp only at *;omega)
 · exact choices_fit (p:=39) (r:=51) (by decide) (by dsimp only at *;omega) (by dsimp only at *;omega)
 · exact choices_fit (p:=37) (r:=56) (by decide) (by dsimp only at *;omega) (by dsimp only at *;omega)
theorem absorb_four(α:k)(h:ℕ)(ht:(side 158).Ok 0 a b c d):
  stamp α 158 0 (lineX α^4*xx 3*(unitJet α).raw h a b c d)∈pairPool α:=by
 obtain⟨hd,hw,hL,hs⟩:=(supports_side _).mp ht
 have hv:
   lineX α^4*xx 3*(unitJet α).raw h a b c d =
   (unitJet α).raw h (a+1) b c d -
   (unitJet α).raw (h+1) a (b+1) c d +
   (unitJet α).raw (h+2) a b (c+1) d -
   (unitJet α).raw (h+3) a b c (d+1):=by
  simp only[unitJet,Jet.raw,pow_add,pow_one]
  rw[show lineX α^4*xx 3=lead α-lineX α*xx 0-lineX α^2*xx 1 -
     lineX α^3*xx 2 by unfold lead;ring]
  ring
 rw[hv,map_sub,map_add,map_sub]
 exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
  (base_raw _ _ (supports_base.mpr ⟨by omega,by omega,by omega,shift_choices hs (by omega) (by omega)⟩))
  (base_raw _ _ (supports_base.mpr ⟨by omega,by omega,by omega,shift_choices hs (by omega) (by omega)⟩)))
  (base_raw _ _ (supports_base.mpr ⟨by omega,by omega,by omega,shift_choices hs (by omega) (by omega)⟩)))
  (base_raw _ _ (supports_base.mpr ⟨by omega,by omega,by omega,shift_choices hs (by omega) (by omega)⟩))
theorem step_four(α:k)(arg:Form k):
  lowOp α (lineX α^4*arg)=stamp α 158 0 (lineX α^4*xx 3*arg)+highOp α arg:=by
 ext1 y
 change project α 158 ((xx 3+lineX α^6*y)*(lineX α^4*arg)) =
  project α 158 (peak α y^0*(lineX α^4*xx 3*arg))+project α 158 ((lineX α^10*y)*arg)
 rw[←map_add,pow_zero,one_mul]
 apply congrArg (project α 158)
 ring
theorem after_four(α:k)(h:ℕ)(ht:(side 158).Ok 0 a b c d):
  lowOp α ((unitJet α).raw (h+4) a b c d)∈pairPool α:=by
 have ok:(side 148).Ok 0 a b c d:=(supports_side 148).mpr ((supports_side _).mp ht)
 have hl:(unitJet α).raw (h+4) a b c d=lineX α^4*(unitJet α).raw h a b c d:=by
  simp only[unitJet,Jet.raw,pow_add]
  ring
 rw[hl,step_four]
 exact Submodule.add_mem _ (absorb_four α h ht) (high_raw α h ok)
def compress(α:k):Mix.Stream k →ₗ[k] FlexQuota.Output α 158:=
 LinearMap.pi fun y=>(project α 158).comp (LinearMap.proj (lineX α^5*y))
def stage(α:k):=(pairPool α).comap (compress α)
theorem at_stage(α:k)(h a b c d:ℕ):
  atom α 1 h a b c d∈stage α↔lowOp α ((unitJet α).raw h a b c d)∈pairPool α:=by
 change compress α (atom α 1 h a b c d)∈pairPool α↔_
 have he:compress α (atom α 1 h a b c d)=lowOp α ((unitJet α).raw h a b c d):=by
  ext1 y
  change project α 158 (peak α (lineX α^5*y)^1*_)=project α 158 ((xx 3+lineX α^6*y)*_)
  rw[pow_one,peak,←mul_assoc,←pow_succ']
 rw[he]
theorem stage_kill(α:k):Kill α (stage α):=by
 intro x hx
 change compress α x∈pairPool α
 have he:compress α x=0:=by
  ext1 y
  exact project_zero.mpr (hx y)
 rw[he]
 exact Submodule.zero_mem _
theorem stage_closed(α:k):Closed α (stage α):=by
 intro n g e p r x hn hg hs hx
 induction hx with
 | zero=>exact Submodule.zero_mem _
 | add _ _ h₁ h₂=>exact Submodule.add_mem _ h₁ h₂
 | sub _ _ h₁ h₂=>exact Submodule.sub_mem _ h₁ h₂
 | base i h a b c d ht hu hv _ hp hr hi=>
  have hi0:i=0:=by omega
  subst i
  have hc:=choices_fit (c:=c) (d:=d) hs (by omega) (by omega)
  have hq:base.Ok 0 a b c d:=supports_base.mpr ⟨by omega,by omega,by omega,hc⟩
  change compress α (atom α 0 h a b c d)∈pairPool α
  have he:compress α (atom α 0 h a b c d) =
    stamp α 158 0 ((unitJet α).raw h a b c d):=by
   ext1 y
   change project α 158 (peak α _^0*_)=project α 158 (peak α _^0*_)
   rw[pow_zero,pow_zero]
  rw[he]
  exact base_raw α h hq
theorem low_raw(α:k)(h:ℕ)(ht:(side 158).Ok 0 a b c d):
  lowOp α ((unitJet α).raw h a b c d)∈pairPool α:=by
 rw[←at_stage]
 suffices ∀u v h a b c d,(side 158).Ok 0 a b c d →
   90-(b+2*c+3*d)<u→50-(c+2*d)<v→atom α 1 h a b c d∈stage α from
  this 91 51 _ _ _ _ _ ht (by omega) (by omega)
 clear ht h
 intro u
 induction u with
 | zero=>intros;omega
 | succ u hu=>
  intro v
  induction v with
  | zero=>intros;omega
  | succ v hv=>
   intro h a b c d ht he hf
   by_cases h4:h<4
   · by_cases hi:a∈dropSlots b c d h
     · obtain⟨x,hx,hb⟩:=drop_slots hi
       refine pass_mem hx hb (stage_kill α) (stage_closed α) ht ?_
       intro h' a' b' c' d' ht' hw hr
       have hw':b'+2*c'+3*d'≤90:=((supports_side 158).mp ht').2.1
       have hr':c'+2*d'≤50:=by have hh:2*0+c'+2*d'≤50:=ht'.2.2.2.2.2.1;omega
       by_cases hm:b+2*c+3*d=b'+2*c'+3*d'
       · exact hv _ _ _ _ _ ht' (by omega) (by omega)
       exact hu 51 _ _ _ _ _ ht' (by omega) (by omega)
     rw[at_stage]
     have hc:(⟨vec a b c d,h⟩:Σ _:Shape,ℕ)∈paidCells:=
      mem_sigma.mpr ⟨tile.mpr ht,mem_filter.mpr ⟨mem_range.mpr h4,hi⟩⟩
     exact Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inr (Sum.inl ⟨_,hc⟩),rfl⟩)
   rw[at_stage,show h=h-4+4 by omega]
   exact after_four α _ ht
theorem base_mem(α β:k){D YB:ℕ}(hF:F∈layer k base D YB):
  stamp α 158 0 (tube α β F)∈pairPool α:=by
 simpa only[map_one,one_mul] using
  capture (fun h _ _ _ _ ht=>base_raw α h ht) β hF 1
theorem low_mem(α β:k){D YB:ℕ}(hF:F∈layer k (side 158) D YB):
  lowOp α (tube α β F)∈pairPool α:=by
 simpa only[map_one,one_mul] using
  capture (fun h _ _ _ _ ht=>low_raw α h ht) β hF 1
theorem side_mem(α β:k){D YB:ℕ}(hF:F∈layer k (side 158) D YB)(j:ℕ):
  stamp α 158 0 (lineX α^j*tube α β F)∈FlexQuota.pool α (side 158):=by
 have hm:=capture (T:=side 158) (fun h _ _ _ _ ht=>FlexQuota.raw_tile α h ht)
  β hF (localX α^j)
 rw[map_pow cc] at hm
 exact hm
end Aster71.Contact.LinearFlex19
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15400
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.LinearFlex19
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71 Mix Mix.FlexQuota
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
abbrev CoreSpace(k:Type) [Field k] (A D:ℕ):= ↥(layer k base D (158*A))
abbrev SideSpace(k:Type) [Field k] (A D:ℕ):= ↥(layer k (side 158) D (158*A-D))
abbrev Candidates(k:Type) [Field k] (A D:ℕ):=
 CoreSpace k A D×(Fin 6→ SideSpace k A D)
abbrev At(α:k):=
 ↥(pairPool α)×(Fin 5→ ↥(FlexQuota.pool α (side 158)))
def capacity(A D:ℕ):=
 spanSize base D (158*A)+6*spanSize (side 158) D (158*A-D)
def debit:=Fintype.card Tags+5*(side 158).bill 0
theorem product_dim(k M N:Type)[Field k][AddCommGroup M][Module k M]
  [Module.Finite k M][AddCommGroup N][Module k N][Module.Finite k N](n:ℕ):
  finrank k (M×(Fin n→N))=finrank k M+n*finrank k N:=by
 letI:Module.Free k M:=Module.Free.of_divisionRing k M
 letI:Module.Free k N:=Module.Free.of_divisionRing k N
 letI:Module.Free k (Fin n→N):=Module.Free.of_divisionRing k (Fin n→N)
 rw[Module.finrank_prod,Module.finrank_pi_fintype]
 simp only[sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
theorem candidates_dim(k:Type)[Field k](A D:ℕ):
  finrank k (Candidates k A D)=capacity A D:=by
 exact(product_dim k (CoreSpace k A D) (SideSpace k A D) 6).trans
  (congrArg₂ Nat.add (dim_layer k base D (158*A))
   (congrArg (6 * ·) (dim_layer k (side 158) D (158*A-D))))
theorem at_dim(α:k):
  finrank k (At α)≤debit:=by
 exact(product_dim k (pairPool α) (FlexQuota.pool α (side 158)) 5).le.trans
  (Nat.add_le_add (bound_pair α) (Nat.mul_le_mul_left _ (single_bound α (side 158) rfl)))
variable{A D:ℕ}
def left(α β:k):Candidates k A D →ₗ[k] Form k:=
 (transfer α β).comp ((layer k base D (158*A)).subtype.comp (LinearMap.fst ..))
def right(α β:k)(i:Fin 6):Candidates k A D →ₗ[k] Form k:=
 (transfer α β).comp ((layer k (side 158) D (158*A-D)).subtype.comp
  ((LinearMap.proj i:(Fin 6→ SideSpace k A D) →ₗ[k] SideSpace k A D).comp (LinearMap.snd ..)))
def first(α β:k):Candidates k A D →ₗ[k] FlexQuota.Output α 158:=
 (stamp α 158 0).comp (left α β)+(lowOp α).comp (right α β 0)
def later(α β:k)(i:Fin 5):Candidates k A D →ₗ[k] FlexQuota.Output α 158:=
 (stamp α 158 0).comp
  (right α β i.succ-(LinearMap.mulLeft k (lineX α^(i.val+1))).comp (right α β 0))
theorem first_mem(α β:k)(x:Candidates k A D):
  first α β x∈pairPool α:=
 Submodule.add_mem _ (base_mem α β x.1.property) (low_mem α β (x.2 0).property)
theorem later_mem(α β:k)(i:Fin 5)(x:Candidates k A D):
  later α β i x∈FlexQuota.pool α (side 158):=by
 change stamp α 158 0 (tube α β (x.2 i.succ).val -
  lineX α^(i.val+1)*tube α β (x.2 0).val)∈_
 rw[map_sub]
 have h:=side_mem α β (x.2 i.succ).property 0
 rw[pow_zero,one_mul] at h
 exact Submodule.sub_mem _ h (side_mem α β (x.2 0).property _)
def collect(α β:k):Candidates k A D →ₗ[k] At α:=
 ((first α β).codRestrict (pairPool α) (first_mem α β)).prod
  (LinearMap.pi fun i=>(later α β i).codRestrict _ (later_mem α β i))
structure Matches(α β:k) (F:Form k) (G:Fin 6→Form k):Prop where
 main:∀y:Form k,lineX α^158∣tube α β F+(xx 3+lineX α^6*y)*tube α β (G 0)
 tail:∀i:Fin 5,lineX α^158∣tube α β (G i.succ)-lineX α^(i.val+1)*tube α β (G 0)
theorem first_val(α β:k)(x:Candidates k A D)(y:Form k):
  first α β x y=project α 158
   (tube α β x.1.val+(xx 3+lineX α^6*y)*tube α β (x.2 0).val):=by
 simp only[first,LinearMap.add_apply,Pi.add_apply,LinearMap.comp_apply,lowOp,
  FlexQuota.stamp,LinearMap.pi_apply,LinearMap.mulLeft_apply,pow_zero,one_mul,map_add]
<;>rfl
theorem later_val(α β:k)(i:Fin 5)(x:Candidates k A D):
  later α β i x 0=project α 158
   (tube α β (x.2 i.succ).val-lineX α^(i.val+1)*tube α β (x.2 0).val):=by
 simp only[later,LinearMap.sub_apply,LinearMap.comp_apply,FlexQuota.stamp,
  LinearMap.pi_apply,LinearMap.mulLeft_apply,pow_zero,one_mul]
<;>rfl
theorem matched(α β:k)(x:Candidates k A D)(hx:collect α β x=0):
  Matches α β x.1.val (fun i=>(x.2 i).val):=by
 constructor
 · intro y
   have h:first α β x=0:=congrArg (fun z:At α=>z.1.val) hx
   exact project_zero.mp ((first_val α β x y).symm.trans (congrFun h y))
 · intro i
   have h:later α β i x=0:=congrArg (fun z:At α=>(z.2 i).val) hx
   exact project_zero.mp ((later_val α β i x).symm.trans (congrFun h 0))
theorem interpolate{ι:Type} [Fintype ι](pin msg:ι→k)
  (hn:Fintype.card ι=262144)
  (surplus:262144*debit<capacity A D):
  ∃(F:Form k) (G:Fin 6→Form k),F∈layer k base D (158*A) ∧
   (∀j,G j∈layer k (side 158) D (158*A-D))∧(F≠0∨ ∃j,G j≠0) ∧
   ∀i,Matches (pin i) (msg i) F G:=by
 by_contra he
 have hk (x:Candidates k A D) (_:x∈(⊤ : Submodule k (Candidates k A D)))
   (hx:∀i,collect (pin i) (msg i) x=0):
   x∈(⊥ : Submodule k (Candidates k A D)):=by
  refine(Submodule.mem_bot k).mpr ?_
  by_contra h₀
  apply he
  refine⟨x.1.val,fun j=>(x.2 j).val,x.1.property,
   fun j=>(x.2 j).property,?_,fun i=>matched _ _ x (hx i)⟩
  by_contra! h
  exact h₀ (Prod.ext (Subtype.ext h.1) (funext fun j=>Subtype.ext (h.2 j)))
 letI:∀i:ι,AddCommGroup (At (pin i)):=
  fun i=>inferInstanceAs (AddCommGroup (At (pin i)))
 let:∀i:ι,Module k (At (pin i)):=
  fun i=>inferInstanceAs (Module k (At (pin i)))
 have H:=simultaneous (k:=k) (M:=Candidates k A D) (V:=⊤) (W:=⊥) (I:=ι)
  (P:=fun i=>At (pin i)) (fun i=>collect (pin i) (msg i)) hk
 simp only[finrank_bot,Nat.add_zero,finrank_top,candidates_dim] at H
 have ht:=H.trans (sum_le_sum (fun i _=>
  (Submodule.finrank_le _).trans (at_dim (pin i))))
 rw[sum_const,card_univ,hn,smul_eq_mul] at ht
 exact surplus.not_ge ht
end Aster71.Contact.LinearFlex19
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15400
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.LinearFlex19
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71 Mix Mix.FlexQuota
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem area_rows(T:FlexQuota)(YB:ℕ)(f:ℕ→ℕ)
  (ht:∀d:ℕ,d<T.W/3+1→T.subrow 0 (valueAt T 132178 YB) d=f d):
  spanSize T 132178 YB=loop f (T.W/3+1):=by
 rw[←value_eq T _ _ (by decide)]
 unfold rows
 rw[loop_eq,loop_eq]
 exact sum_congr rfl fun d hd=>ht _ (mem_range.mp hd)
def route0:List (List ℕ):=[
[9756576024357147624421876744283658158866431,609786001522321726526367296517728634929151,38111625095145107907897956032358039683071,2381976568446569244243622252022377480191,148873535527910577765226390751398592511,9304595970494411110326649421962412031,581537248155900694395415588872650751,36346078009743793399713474304540671,2271629875608987087482092144033791,136906264824648775361643946180607,8457606348397718038110816698367,429178337369750274054090129407,6628137293673806888522394282,25891161303413308158290602,101137348841458234993322,393530540239137101141,1537228672809129301,6004799503160661,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[609786001522321726526367296517728634929151,38111625095145107907897956032358039683071,2381976568446569244243622252022377480191,148873535527910577765226390751398592511,9304595970494411110326649421962412031,581537248155900694395415588872650751,36346078009743793399713474304540671,2271629875608987087482092144033791,141976867225561692967630759002111,8556641551540548460102746636287,528600396774857377381926043647,26823646085609392128380633087,414258580854612930532649642,1618197581463331759893162,6321084302591139687082,24595658764946068821,96076792050570581,375299968947541,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[38111625095145107907897956032358039683071,2381976568446569244243622252022377480191,148873535527910577765226390751398592511,9304595970494411110326649421962412031,581537248155900694395415588872650751,36346078009743793399713474304540671,2271629875608987087482092144033791,141976867225561692967630759002111,8873554201597605810476922437631,534790096971284278756421664767,33037524798428586086370377727,1676477880350587008023789567,25891161303413308158290602,101137348841458234993322,395067768911946230442,1537228672809129301,6004799503160661,23456248059221,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[2381976568446569244243622252022377480191,148873535527910577765226390751398592511,9304595970494411110326649421962412031,581537248155900694395415588872650751,36346078009743793399713474304540671,2271629875608987087482092144033791,141976867225561692967630759002111,8873554201597605810476922437631,554597137599850363154807652351,33424381060705267422276354047,2064845299901786630398148607,104779867521911688001486847,1618197581463331759893162,6321084302591139687082,24691735556996639402,96076792050570581,375299968947541,1466015503701,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[148873535527910577765226390751398592511,9304595970494411110326649421962412031,581537248155900694395415588872650751,36346078009743793399713474304540671,2271629875608987087482092144033791,141976867225561692967630759002111,8873554201597605810476922437631,554597137599850363154807652351,34662321099990647697175478271,2089023816294079213892272127,129052831243861664399884287,6548741720119480500092927,101137348841458234993322,395067768911946230442,1543233472312289962,6004799503160661,23456248059221,91625968981,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[9304595970494411110326649421962412031,581537248155900694395415588872650751,36346078009743793399713474304540671,2271629875608987087482092144033791,141976867225561692967630759002111,8873554201597605810476922437631,554597137599850363154807652351,34662321099990647697175478271,2166395068749415481073467391,130563988518379950868267007,8065801952741354024992767,409296357507467531255807,6321084302591139687082,24691735556996639402,96452092019518122,375299968947541,1466015503701,5726623061,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[581537248155900694395415588872650751,36346078009743793399713474304540671,2271629875608987087482092144033791,141976867225561692967630759002111,8873554201597605810476922437631,554597137599850363154807652351,34662321099990647697175478271,2166395068749415481073467391,135399691796838467567091711,8160249282398746929266687,504112622046334626562047,25581022344216720703487,395067768911946230442,1543233472312289962,6028255751219882,23456248059221,91625968981,357913941,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[36346078009743793399713474304540671,2271629875608987087482092144033791,141976867225561692967630759002111,8873554201597605810476922437631,554597137599850363154807652351,34662321099990647697175478271,2166395068749415481073467391,135399691796838467567091711,8462480737302404222943231,510015580149921683079167,31507038877895914160127,1598813896513545043967,24691735556996639402,96452092019518122,376765984451242,1466015503701,5726623061,89478485,89478485,89478485,89478485,89478485,89478485,89478485,89478485,89478485,89478485,89478485,22369621,5592405,1398101,349525,87381,21845,5461,0,0,0],
[2271629875608987087482092144033791,141976867225561692967630759002111,8873554201597605810476922437631,554597137599850363154807652351,34662321099990647697175478271,2166395068749415481073467391,135399691796838467567091711,8462480737302404222943231,528905046081400263933951,31875973759370105192447,1969189929868494635007,99925868532096565247,1543233472312289962,6028255751219882,23547874028202,91625968981,1431655765,1431655765,1431655765,1431655765,1431655765,1431655765,1431655765,1431655765,1431655765,357913941,89478485,22369621,5592405,1398101,349525,87381,21845,1365,0,0],
[141976867225561692967630759002111,8873554201597605810476922437631,554597137599850363154807652351,34662321099990647697175478271,2166395068749415481073467391,135399691796838467567091711,8462480737302404222943231,528905046081400263933951,33056565380087516495871,1992248359960631574527,123074370616780914687,6245366783256035327,96452092019518122,376765984451242,1471742126762,22906492245,22906492245,22906492245,22906492245,22906492245,22906492245,22906492245,5726623061,1431655765,357913941,89478485,22369621,5592405,1398101,349525,87381,5461,0,0,0],
[8873554201597605810476922437631,554597137599850363154807652351,34662321099990647697175478271,2166395068749415481073467391,135399691796838467567091711,8462480737302404222943231,528905046081400263933951,33056565380087516495871,2066035336255469780991,124515522497539473407,7692148163548807167,390335423953502207,6028255751219882,23547874028202,366861789866,366503875925,366503875925,366503875925,366503875925,91625968981,22906492245,5726623061,1431655765,357913941,89478485,22369621,5592405,1398101,349525,21845,0,0,0],
[554597137599850363154807652351,34662321099990647697175478271,2166395068749415481073467391,135399691796838467567091711,8462480737302404222943231,528905046081400263933951,33056565380087516495871,2066035336255469780991,129127208515966861311,7782220156096217087,480759260221800447,24395963997093887,376765984451242,5869788637866,5864151493290,5864151493290,1466104982186,366593354410,91715447466,22995970730,5816101546,1521134250,380283562,95070890,23767722,5941930,1485482,109226,10922,0,0,0],
[34662321099990647697175478271,2166395068749415481073467391,135399691796838467567091711,8462480737302404222943231,528905046081400263933951,33056565380087516495871,2066035336255469780991,129127208515966861311,8070450532247928831,486388759756013567,30047453763862527,1524747749818367,93916618205866,23457679714986,5865493670570,1467447159466,367935531690,93057624746,24338148010,6084537002,1521134250,380283562,95070890,23767722,5941930,436906,43690,2730,0,0],
[2166395068749415481073467391,135399691796838467567091711,8462480737302404222943231,528905046081400263933951,33056565380087516495871,2066035336255469780991,129127208515966861311,8070450532247928831,504403158265495551,30399297484750847,1877965860241407,95296734363647,23479154551466,5886968507050,1488921995946,389410368170,97352592042,24338148010,6084537002,1521134250,380283562,95070890,23767722,1747626,174762,10922,0,0,0],
[135399691796838467567091711,8462480737302404222943231,528905046081400263933951,33056565380087516495871,2066035336255469780991,129127208515966861311,8070450532247928831,504403158265495551,31525197391593471,1899956092796927,117372866265087,23823109849087,6230565890730,1557641472682,389410368170,97352592042,24338148010,6084537002,1521134250,380283562,95070890,6990506,699050,43690,0,0,0],
[8462480737302404222943231,528905046081400263933951,33056565380087516495871,2066035336255469780991,129127208515966861311,8070450532247928831,504403158265495551,31525197391593471,1970324836974591,118747255799807,24927990185983,6230655369215,1557730951167,389499846655,97442070527,24427626495,6106906623,1526726655,381681663,28311551,2883583,196607,16383,0,0,0],
[528905046081400263933951,33056565380087516495871,2066035336255469780991,129127208515966861311,8070450532247928831,504403158265495551,31525197391593471,1970324836974591,123145302310911,25013889531903,6231997546495,1559073128447,390842023935,97710505983,24427626495,6106906623,1526726655,113246207,11534335,786431,65535,4095,0,0],
[33056565380087516495871,2066035336255469780991,129127208515966861311,8070450532247928831,504403158265495551,31525197391593471,1970324836974591,123145302310911,25288767438847,6253472382975,1563368095743,390842023935,97710505983,24427626495,6106906623,452984831,46137343,3145727,262143,16383,1023,0,0],
[2066035336255469780991,129127208515966861311,8070450532247928831,504403158265495551,31525197391593471,1970324836974591,123145302310911,25288767438847,6253472382975,1563368095743,390842023935,97710505983,24427626495,1811939327,184549375,12582911,1048575,65535,4095,255,0],
[129127208515966861311,8070450532247928831,504403158265495551,31525197391593471,1970324836974591,123145302310911,25288767438847,6253472382975,1563368095743,390842023935,97710505983,7247757311,738197503,50331647,4194303,262143,16383,1023,63,0],
[8070450532247928831,504403158265495551,31525197391593471,1970324836974591,123145302310911,25288767438847,6253472382975,1563368095743,390842023935,28991029247,2952790015,201326591,16777215,1048575,65535,4095,255,0],
[504403158265495551,31525197391593471,1970324836974591,123145302310911,25288767438847,6253472382975,1563368095743,115964116991,11811160063,805306367,67108863,4194303,262143,16383,1023,0,0],
[31525197391593471,1970324836974591,123145302310911,25288767438847,6253472382975,463856467967,47244640255,3221225471,268435455,16777215,1048575,65535,4095,0,0],
[1970324836974591,123145302310911,25288767438847,1855425871871,188978561023,12884901887,1073741823,67108863,4194303,262143,16383,0,0,0],
[123145302310911,7696581394431,755914244095,51539607551,4294967295,268435455,16777215,1048575,65535,0,0,0],
[3298534883327,206158430207,17179869183,1073741823,67108863,4194303,262143,0,0,0,0],
[68719476735,4294967295,268435455,16777215,1048575,0,0,0,0],
[1073741823,67108863,4194303,0,0,0,0,0],
[16777215,0,0,0,0,0],
[0,0,0,0,0],
[0,0,0],
[0,0]]
def route1:List (List ℕ):=[
[152446500380580431631591824129432158732287,9527906273786276976974489008089509920767,595494142111642311060905563005594370047,37218383881977644441306597687849648127,2326148992623602777581662355490603007,145384312038975173598853897218162687,9086519502435948349928368576135167,567907468902246771870523036008447,35494216806390423241907689750527,2218388550399401452619230609407,132459584203535689414206291967,7014993555950488224428370602,414258580854612930532649642,1618197581463331759893162,6296488643826193618261,24595658764946068821,96076792050570581,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[9527906273786276976974489008089509920767,595494142111642311060905563005594370047,37218383881977644441306597687849648127,2326148992623602777581662355490603007,145384312038975173598853897218162687,9086519502435948349928368576135167,567907468902246771870523036008447,35494216806390423241907689750527,2218388550399401452619230609407,138649284399962590788701913087,8278724012720980588387893247,438437097246905514026773162,25891161303413308158290602,101137348841458234993322,393530540239137101141,1537228672809129301,6004799503160661,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[595494142111642311060905563005594370047,37218383881977644441306597687849648127,2326148992623602777581662355490603007,145384312038975173598853897218162687,9086519502435948349928368576135167,567907468902246771870523036008447,35494216806390423241907689750527,2218388550399401452619230609407,138649284399962590788701913087,8665580274997661924293869567,517420250795061286774243327,27402318577931594626673322,1618197581463331759893162,6321084302591139687082,24595658764946068821,96076792050570581,375299968947541,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[37218383881977644441306597687849648127,2326148992623602777581662355490603007,145384312038975173598853897218162687,9086519502435948349928368576135167,567907468902246771870523036008447,35494216806390423241907689750527,2218388550399401452619230609407,138649284399962590788701913087,8665580274997661924293869567,541598767187353870268366847,32338765674691330423390207,1712644911120724664167082,101137348841458234993322,395067768911946230442,1537228672809129301,6004799503160661,23456248059221,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[2326148992623602777581662355490603007,145384312038975173598853897218162687,9086519502435948349928368576135167,567907468902246771870523036008447,35494216806390423241907689750527,2218388550399401452619230609407,138649284399962590788701913087,8665580274997661924293869567,541598767187353870268366847,33849922949209616891772927,2021172854668208151461887,107040306945045291510442,6321084302591139687082,24691735556996639402,96076792050570581,375299968947541,1466015503701,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[145384312038975173598853897218162687,9086519502435948349928368576135167,567907468902246771870523036008447,35494216806390423241907689750527,2218388550399401452619230609407,138649284399962590788701913087,8665580274997661924293869567,541598767187353870268366847,33849922949209616891772927,2115620184325601055735807,126323303416763009466367,6690019184065330719402,395067768911946230442,1543233472312289962,6004799503160661,23456248059221,91625968981,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[9086519502435948349928368576135167,567907468902246771870523036008447,35494216806390423241907689750527,2218388550399401452619230609407,138649284399962590788701913087,8665580274997661924293869567,541598767187353870268366847,33849922949209616891772927,2115620184325601055735807,132226261520350065983487,7895206463547688091647,418126199004083169962,24691735556996639402,96452092019518122,375299968947541,1466015503701,22906492245,22906492245,22906492245,22906492245,22906492245,22906492245,22906492245,22906492245,5726623061,1431655765,357913941,89478485,22369621,5592405,1398101,349525,87381,0,0,0,0],
[567907468902246771870523036008447,35494216806390423241907689750527,2218388550399401452619230609407,138649284399962590788701913087,8665580274997661924293869567,541598767187353870268366847,33849922949209616891772927,2115620184325601055735807,132226261520350065983487,8264141345021879123967,493450403971730505727,26132887437755198122,1543233472312289962,6028255751219882,23456248059221,366503875925,366503875925,366503875925,366503875925,366503875925,366503875925,91625968981,22906492245,5726623061,1431655765,357913941,89478485,22369621,5592405,1398101,349525,21845,0,0,0],
[35494216806390423241907689750527,2218388550399401452619230609407,138649284399962590788701913087,8665580274997661924293869567,541598767187353870268366847,33849922949209616891772927,2115620184325601055735807,132226261520350065983487,8264141345021879123967,516508834063867445247,30840650248233156607,1633305464859699882,96452092019518122,376765984451242,5864062014805,5864062014805,5864062014805,5864062014805,1466015503701,366503875925,91625968981,22906492245,5726623061,1431655765,357913941,89478485,22369621,5592405,1398101,87381,0,0,0,0],
[2218388550399401452619230609407,138649284399962590788701913087,8665580274997661924293869567,541598767187353870268366847,33849922949209616891772927,2115620184325601055735807,132226261520350065983487,8264141345021879123967,516508834063867445247,32281802128991715327,1927540640514572287,102081591553731242,6028255751219882,93916618205866,93824992236885,23456248059221,5864062014805,1466015503701,366503875925,91625968981,22906492245,5726623061,1431655765,357913941,89478485,22369621,5592405,349525,0,0,0,0],
[138649284399962590788701913087,8665580274997661924293869567,541598767187353870268366847,33849922949209616891772927,2115620184325601055735807,132226261520350065983487,8264141345021879123967,516508834063867445247,32281802128991715327,2017612633061982207,120471290032160767,6380099472108202,376765984451242,93847898729130,23479154551466,5886968507050,1488921995946,389410368170,97352592042,24338148010,6084537002,1521134250,380283562,95070890,23767722,1747626,174762,0,0,0,0],
[8665580274997661924293869567,541598767187353870268366847,33849922949209616891772927,2115620184325601055735807,132226261520350065983487,8264141345021879123967,516508834063867445247,32281802128991715327,2017612633061982207,126100789566373887,7529455627010047,398756217006762,94191496112810,23822751935146,6230565890730,1557641472682,389410368170,97352592042,24338148010,6084537002,1521134250,380283562,95070890,6990506,699050,43690,0,0,0],
[541598767187353870268366847,33849922949209616891772927,2115620184325601055735807,132226261520350065983487,8264141345021879123967,516508834063867445247,32281802128991715327,2017612633061982207,126100789566373887,7881299347898367,470590976688127,99689054251690,24922263562922,6230565890730,1557641472682,389410368170,97352592042,24338148010,6084537002,1521134250,380283562,27962026,2796202,174762,0,0,0,0],
[33849922949209616891772927,2115620184325601055735807,132226261520350065983487,8264141345021879123967,516508834063867445247,32281802128991715327,2017612633061982207,126100789566373887,7881299347898367,492581209243647,99780680220671,24922263562922,6230565890730,1557641472682,389410368170,97352592042,24338148010,6084537002,1521134250,111848106,11184810,699050,0,0,0,0],
[2115620184325601055735807,132226261520350065983487,8264141345021879123967,516508834063867445247,32281802128991715327,2017612633061982207,126100789566373887,7881299347898367,492581209243647,101155069755391,24945170055167,6253472382975,1563368095743,390842023935,97710505983,24427626495,6106906623,452984831,46137343,3145727,262143,0,0,0,0],
[132226261520350065983487,8264141345021879123967,516508834063867445247,32281802128991715327,2017612633061982207,126100789566373887,7881299347898367,492581209243647,101155069755391,25013889531903,6253472382975,1563368095743,390842023935,97710505983,24427626495,1811939327,184549375,12582911,1048575,65535,0,0,0],
[8264141345021879123967,516508834063867445247,32281802128991715327,2017612633061982207,126100789566373887,7881299347898367,492581209243647,101155069755391,25013889531903,6253472382975,1563368095743,390842023935,97710505983,7247757311,738197503,50331647,4194303,262143,16383,0,0,0],
[516508834063867445247,32281802128991715327,2017612633061982207,126100789566373887,7881299347898367,492581209243647,101155069755391,25013889531903,6253472382975,1563368095743,390842023935,28991029247,2952790015,201326591,16777215,1048575,65535,0,0,0],
[32281802128991715327,2017612633061982207,126100789566373887,7881299347898367,492581209243647,101155069755391,25013889531903,6253472382975,1563368095743,115964116991,11811160063,805306367,67108863,4194303,262143,0,0,0,0],
[2017612633061982207,126100789566373887,7881299347898367,492581209243647,101155069755391,25013889531903,6253472382975,463856467967,47244640255,3221225471,268435455,16777215,1048575,0,0,0,0],
[126100789566373887,7881299347898367,492581209243647,101155069755391,25013889531903,1855425871871,188978561023,12884901887,1073741823,67108863,4194303,0,0,0,0,0],
[7881299347898367,492581209243647,101155069755391,7421703487487,755914244095,51539607551,4294967295,268435455,16777215,0,0,0,0,0],
[492581209243647,30786325577727,3023656976383,206158430207,17179869183,1073741823,67108863,0,0,0,0,0,0],
[13194139533311,824633720831,68719476735,4294967295,268435455,0,0,0,0,0,0],
[274877906943,17179869183,1073741823,0,0,0,0,0,0,0],
[4294967295,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0],
[0,0,0,0,0],
[0,0,0,0],
[0,0],
[0]]
theorem bestRow_min{z:Shelf18}(f:Shelf18→ℕ){xs:List Shelf18}(hx:z∈xs):
  f (bestRow f xs)≤f z:=by
 induction xs with
 | nil=>simp at hx
 | cons a xs ih=>
  rw[bestRow]
  rw[List.mem_cons] at hx
  rcases hx with rfl|hx
  · split
    · exact le_rfl
    · omega
  · have hn:=List.ne_nil_of_mem hx
    have h:=ih hx
    split
    · rename_i he;exact(he.resolve_left hn).trans h
    · exact h
def shortPick(T:FlexQuota)(b c d:ℕ):=
 let u:=if T.W=95 then route0 else route1
 let z:=(((u[d]?.getD [])[c]?.getD 0) >>> (2*b))%4
 T.supports[z]?.getD (0,0)
def rapid(T:FlexQuota)(b c d:ℕ):=
 let x:=shortPick T b c d
 if x∈T.choices 0 c d then T.rowcost 0 b c d x else T.cost 0 b c d
theorem rapid_le(T:FlexQuota)(b c d:ℕ):
  T.cost 0 b c d≤rapid T b c d:=by
 unfold rapid
 dsimp only
 split
 · exact bestRow_min _ ‹_›
 · exact le_rfl
theorem bill_rows(T:FlexQuota)(f:ℕ→ℕ)
  (ht:∀d:ℕ,d<T.W/3+1→T.subrow 0 (rapid T) d=f d):
  T.bill 0≤loop f (T.W/3+1):=by
 rw[←FlexQuota.cost_eq]
 unfold rows
 rw[loop_eq,loop_eq]
 refine sum_le_sum fun d hd=> ?_
 rw[←ht d (mem_range.mp hd),FlexQuota.subrow]
 simp only[Nat.sub_zero,Nat.mul_zero]
 split
 · rw[loop_eq,loop_eq]
   refine sum_le_sum fun c _=> ?_
   rw[loop_eq,loop_eq]
   refine sum_le_sum fun b _=> ?_
   unfold FlexQuota.clipped
   split
   · exact rapid_le ..
   · exact le_rfl
 · exact le_rfl
theorem low_rows(f:ℕ→ℕ)
  (ht:∀d:ℕ,d<31→(side 158).subrow 0 paidRow d=f d):
  pairCost=loop f 31:=by
 rw[←paid_cost]
 unfold rows
 rw[loop_eq,loop_eq]
 exact sum_congr rfl fun d hd=>ht _ (mem_range.mp hd)
theorem inequality
  (hf:spanSize base 132178 (158*178286)=50349504109930∧base.bill 0≤192618437)
  (hg:spanSize (side 158) 132178 (158*178286-132178)=42938878718870 ∧
   (side 158).bill 0≤166158143∧(side 148).bill 0≤141654813 ∧
   pairCost=9796953):
  262144*debit<capacity 178286 132178:=by
 unfold debit capacity
 rw[tag_card,hf.1,hg.1,hg.2.2.2]
 omega
end Aster71.Contact.LinearFlex19
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15400
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.LinearFlex19
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71 Mix Mix.FlexQuota
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem tail_div{R:Type} [CommRing R](v:R)(n N:ℕ)(f:ℕ→R):
  v^n∣ -∑i∈range N,f i*(-v)^(n+i):=by
 rw[dvd_neg]
 refine Finset.dvd_sum ?_
 intro i hi
 rw[neg_pow,pow_add v]
 exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
section
open Polynomial
set_option maxHeartbeats 250000
theorem taylor_dvd(α:k)(P:Polynomial k)(n:ℕ):
  localX α^n∣(∑j∈range n,hasseDeriv j P*(-localX α)^j)-Polynomial.C (P.eval α):=by
 let U:=taylor (Polynomial.X:Polynomial k) (P.map Polynomial.C)
 have hc (i:ℕ):U.coeff i=hasseDeriv i P:=by
  dsimp[U]
  rw[taylor_coeff,hasseDeriv_map,Polynomial.eval_map,Polynomial.eval₂_C_X]
 have he:U.eval (-localX α)=Polynomial.C (P.eval α):=by
  have h: -localX α+Polynomial.X=Polynomial.C α:=by unfold localX;ring
  dsimp[U]
  rw[taylor_eval,h,eval_map_apply]
 have hs:U.natDegree<n+(U.natDegree+1):=by omega
 rw[←he,eval_eq_sum_range' hs,Finset.sum_range_add]
 simp_rw [hc]
 rw[←sub_sub,sub_self,zero_sub]
 exact tail_div (localX α) n (U.natDegree+1) (fun i=>hasseDeriv (n+i) P)
end
def signed(P:Polynomial k)(i:ℕ):Polynomial k:=
 -((-1)^(4+i))*Polynomial.hasseDeriv (4+i) P
theorem signed_degree(P:Polynomial k)(i:ℕ):
  (signed P i).natDegree≤P.natDegree:=by
 apply Polynomial.natDegree_mul_le.trans
 rw[Polynomial.natDegree_neg]
 have he:((-1:Polynomial k)^(4+i)).natDegree≤0:=by
  simpa using Polynomial.natDegree_pow_le (p:=(-1:Polynomial k)) (n:=4+i)
 exact(Nat.add_le_add he (Polynomial.natDegree_hasseDeriv_le P (4+i))).trans
  (by rw[Nat.zero_add];exact Nat.sub_le _ _)
theorem initial_derivatives(P:Polynomial k):
  2*Polynomial.hasseDeriv 2 P=state P 2 ∧
  6*Polynomial.hasseDeriv 3 P=state P 3:=by
 have he (j:ℕ):=congrFun (@Polynomial.factorial_smul_hasseDeriv k _ j) P
 constructor
 · simpa[state,LinearMap.smul_apply,nsmul_eq_mul,Function.iterate_succ_apply',
    Nat.factorial] using he 2
 simpa[state,LinearMap.smul_apply,nsmul_eq_mul,Function.iterate_succ_apply',
  Nat.factorial] using he 3
variable[CharP k 2130706433]
theorem lift_tail(α:k)(P:Polynomial k)(y:Coord→ Polynomial k)
  (h₁:state P 0=Polynomial.C (P.eval α) +
   (localX α*y 0+localX α^2*y 1+localX α^3*y 2+localX α^4*y 3))
  (h₂:state P 1=y 0)(h₃:state P 2= -2*y 1)(h₄:state P 3=6*y 2):
  localX α^6∣y 3 - ∑i:Fin 6,localX α^i.val*signed P i.val:=by
 obtain⟨hD,hE⟩:=initial_derivatives P
 have h6:(6:Polynomial k)≠0:=(six_unit (RingHom.id (Polynomial k))).ne_zero
 have h₂':Polynomial.hasseDeriv 1 P=y 0:=by rw[Polynomial.hasseDeriv_one'];exact h₂
 have h₃':Polynomial.hasseDeriv 2 P= -y 1:=by
  apply mul_left_cancel₀ h6
  linear_combination 3*hD+3*h₃
 have h₄':Polynomial.hasseDeriv 3 P=y 2:=mul_left_cancel₀ h6 (hE.trans h₄)
 change P=_ at h₁
 have h:=taylor_dvd α P (4+6)
 rw[Finset.sum_range_add] at h
 have hj: ∑j∈range 6,Polynomial.hasseDeriv (4+j) P*(-localX α)^(4+j) =
   -(localX α^4) * ∑i:Fin 6,localX α^i.val*signed P i.val:=by
  rw[←Fin.sum_univ_eq_sum_range (fun j=>Polynomial.hasseDeriv (4+j) P*(-localX α)^(4+j)),mul_sum]
  refine sum_congr rfl fun i _=> ?_
  rw[signed,neg_pow,pow_add (localX α)]
  ring
 rw[hj] at h
 have hi: ∑j∈range 4,Polynomial.hasseDeriv j P*(-localX α)^j =
   Polynomial.C (P.eval α)+localX α^4*y 3:=by
  rw[Finset.sum_range_succ _ 3,Finset.sum_range_succ _ 2,
   Finset.sum_range_succ _ 1,Finset.sum_range_one,Polynomial.hasseDeriv_zero',h₂',h₃',h₄']
  linear_combination h₁
 rw[hi,pow_add (localX α)] at h
 apply(mul_dvd_mul_iff_left (pow_ne_zero 4 (show localX α≠0 from Polynomial.X_sub_C_ne_zero α))).mp
 convert h using 1
 ring
end Aster71.Contact.LinearFlex19
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15400
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.LinearFlex19
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71 Mix Mix.FlexQuota
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem combine{R:Type} [CommRing R](t F z:R)(G W:Fin 6→R)
  (hm:t^158∣F+z*G 0)
  (hh:t^158∣t^6*G 0)
  (hz:t^6∣z - ∑i:Fin 6,t^i.val*W i)
  (ht:∀i:Fin 6,t^158∣G i-t^i.val*G 0):
  t^158∣F + ∑i:Fin 6,W i*G i:=by
 have adj:t^158∣(z - ∑i:Fin 6,t^i.val*W i)*G 0:=
  hh.trans (mul_dvd_mul hz (dvd_refl _))
 have hs:t^158∣ ∑i:Fin 6,W i*(G i-t^i.val*G 0):=
  Finset.dvd_sum fun i _=>dvd_mul_of_dvd_right (ht i) (W i)
 have he: ∑i:Fin 6,W i*(G i-t^i.val*G 0) =
   (∑i:Fin 6,W i*G i)-(∑i:Fin 6,t^i.val*W i)*G 0:=by
  rw[Finset.sum_mul,←Finset.sum_sub_distrib]
  exact sum_congr rfl fun i _=>by ring
 rw[he] at hs
 convert dvd_add (dvd_sub hm adj) hs using 1
 ring
variable{Gv:Fin 6→Form k}{P:Polynomial k}
def expression(P:Polynomial k)(F:Form k)(Gv:Fin 6→Form k):Polynomial k:=
 eval (state P) F + ∑i:Fin 6,signed P i.val*eval (state P) (Gv i)
variable[CharP k 2130706433]
theorem read(hp:P.eval α=β)(hs:Matches α β F Gv):
  localX α^158∣expression P F Gv:=by
 subst β
 obtain⟨y,h₁,h₂,h₃,h₄⟩:=
  (state_moves α P).output (six_unit (RingHom.id (Polynomial k)))
 have ht (U:Form k):eval y (tube α (P.eval α) U)=eval (state P) U:=by
  induction U using MvPolynomial.induction_on with
  | C p=>rw[tube_C,eval_C,eval_C]
  | add U V h k=>rw[map_add,map_add,map_add,h,k]
  | mul_X U i ih=>
   rw[map_mul,map_mul,map_mul,ih,tube_X,eval_X]
   congr 1
   fin_cases i<;>simp[lead,lineX,eval_C,eval_X,h₁,h₂,h₃,h₄]
 have tail (i:Fin 6):
   localX α^158∣eval (state P) (Gv i)-localX α^i.val*eval (state P) (Gv 0):=by
  cases i using Fin.cases with
  | zero=>simp
  | succ i=>
   have h:=map_dvd (eval y) (hs.tail i)
   simp only[map_pow,lineX,eval_C,map_sub,map_mul,ht] at h
   exact h
 have main (x:Form k):
   localX α^158∣eval (state P) F +
   (y 3+localX α^6*eval y x)*eval (state P) (Gv 0):=by
  have h:=map_dvd (eval y) (hs.main x)
  simp only[map_pow,lineX,eval_C,map_add,map_mul,eval_X,ht] at h
  exact h
 have hz:=main 0
 have ho:=main 1
 rw[map_zero,mul_zero,add_zero] at hz
 rw[map_one,mul_one,add_mul,←add_assoc] at ho
 have hh:=dvd_sub ho hz
 rw[add_sub_cancel_left] at hh
 exact combine (localX α) (eval (state P) F) (y 3) (fun i=>eval (state P) (Gv i))
  (fun i=>signed P i.val) hz hh (lift_tail α P y h₁ h₂ h₃ h₄) tail
end Aster71.Contact.LinearFlex19
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15400
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.LinearFlex19
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71 Mix Mix.FlexQuota
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open ProximityPrize.Benchmark Koala73.Protocol
variable{Gv:Fin 6→Form k}{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433]
theorem vanishing(ρ:K →+* k)(fam:Family)(fit:Fits fam 132178)
  (hF:altitude 132178 F<158*178286)
  (hG:∀j,altitude 132178 (Gv j)<158*178286-132178)
  (h:∀i,Matches (grid ρ i) (word ρ fam i) F Gv)
  (hz:z∈fam.labels):
  expression ((fam.g z).map ρ) F Gv=0:=by
 let P:=(fam.g z).map ρ
 have hd:P.natDegree≤132178:=(Polynomial.natDegree_map_le ..).trans (fit z hz)
 by_contra hn
 obtain⟨s,hs,hq⟩:=chosen ρ fam hz
 have hb:=roots_bound (J:=s) (μ:=fun _=>158) (grid_inj ρ) hn
  (fun i hi=>LinearFlex19.read (hq i hi) (h i))
 rw[sum_const,smul_eq_mul] at hb
 have ha:(expression P F Gv).natDegree≤158*178286-1:=by
  unfold expression
  apply(Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · exact(read_degree hd F).trans (by omega)
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  have:=hG i
  exact Polynomial.natDegree_mul_le.trans
   ((Nat.add_le_add ((signed_degree P i.val).trans hd) (read_degree hd (Gv i))).trans (by omega))
 have hc:=hb.trans ha
 omega
structure Result(ρ:K →+* k) (fam:Family) (F:Form k) (Gv:Fin 6→Form k):Prop where
 live:F≠0∨ ∃j,Gv j≠0
 main:F.totalDegree≤213∧Raw.index F≤95
 bounds:∀j,(Gv j).totalDegree≤212∧Raw.index (Gv j)≤90
 fh:altitude 132178 F<158*178286
 gh:∀j,altitude 132178 (Gv j)<158*178286-132178
 hits:∀z∈fam.labels,expression ((fam.g z).map ρ) F Gv=0
theorem from_capacity(ρ:K →+* k)(fam:Family)(fit:Fits fam 132178)
  (hs:262144*debit<capacity 178286 132178):
  ∃F Gv,Result ρ fam F Gv:=by
 obtain⟨F,Gv,hF,hG,ne,hit⟩:=
  interpolate (grid ρ) (word ρ fam) IRSProfile.card_index hs
 have hf:=(physical_iff (by decide:0<158*178286)).mp
  (layer_physical (T:=base) hF)
 have hg (i:Fin 6):=(physical_iff (by decide:0<158*178286-132178)).mp
  (layer_physical (T:=side 158) (hG i))
 have height (i:Fin 6):=(hg i).2
 exact⟨F,Gv,ne,full_box.mp (box_mono le_rfl le_rfl (by decide:28≤95) hf.1),
  fun j=>full_box.mp (box_mono le_rfl le_rfl (by decide:25≤90) (hg j).1),
  hf.2,height,fun _ hz=>vanishing ρ fam fit hf.2 height hit hz⟩
end Aster71.Contact.LinearFlex19
end
end
section
/- The ordinary basis, projection and row accounting use the mixed interpolation
   code adapted from espitau's submission #1015 in MixModel18 and MixRows18. -/
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15400
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.LinearFlex19
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71 Mix Mix.FlexQuota
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open ProximityPrize.Benchmark Koala73.Protocol
variable{Gv:Fin 6→Form k}{fam:Family}{ρ:K →+* k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {δ:Derivation ℤ E E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "jets" => fieldJet E ρ fam
def scale(E:Type)[Field E](i:ℕ):E:=
 -((-1)^(4+i))/(Nat.factorial (4+i):E)
variable[CharP E 2130706433]
theorem fac_ne(E:Type)[Field E][CharP E 2130706433](i:Fin 6):
  (Nat.factorial (4+i.val):E)≠0:=by
 apply(CharP.cast_eq_zero_iff E 2130706433 _).not.mpr
 exact Nat.not_dvd_of_pos_of_lt (Nat.factorial_pos _) (by fin_cases i<;>decide)
theorem scale_ne(E:Type)[Field E][CharP E 2130706433](i:Fin 6):
  scale E i.val≠0:=
 div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) (fac_ne E i)
theorem iterate_field(hd:NaturalDeriv k δ)(P:Polynomial k)(i:ℕ):
  (δ:E→E)^[i+1] (point E P 3) =
   ν ((Polynomial.derivative:Polynomial k→ Polynomial k)^[4+i] P):=by
 induction i with
 | zero=>
  change δ (ν (state P 3))=_
  rw[hd]
  rfl
 | succ i ih=>
  rw[Function.iterate_succ_apply',ih,hd,Nat.add_succ,Function.iterate_succ_apply']
theorem scaled_field(hd:NaturalDeriv k δ)(P:Polynomial k)(i:Fin 6):
  ν (signed P i.val)=(δ:E→E)^[i.val+1] (point E P 3)*scale E i.val:=by
 rw[iterate_field hd,←Polynomial.factorial_smul_hasseDeriv]
 rw[LinearMap.smul_apply,nsmul_eq_mul,signed,scale,map_mul,map_neg,map_pow,map_neg,
  map_one,map_mul,map_natCast]
 have h:=fac_ne E i
 field_simp
<;>ring
def toCoeff(E:Type)[Field E][Algebra (Polynomial k) E](Gv:Fin 6→Form k)(j:ℕ):
  MvPolynomial Coord E:=
 if h:j<6 then MvPolynomial.C (scale E j)*MvPolynomial.map (algebraMap (Polynomial k) E) (Gv ⟨j,h⟩) else 0
structure LinearData(k E:Type) [Field k] [Field E] [Algebra (Polynomial k) E] (jets₀:K→ Coord→E)
  (labels:Finset K)(P:MvPolynomial Coord E)(Q:ℕ→MvPolynomial Coord E):Prop where
 live:P≠0∨ ∃j,j<6∧Q j≠0
 lhs:P.totalDegree≤213∧WeightCap Fin.val 95 P
 rhs:∀j,(Q j).totalDegree≤212∧WeightCap Fin.val 90 (Q j)
 stop:∀j,6≤j→Q j=0
 hits:∀(d:Derivation ℤ E E),NaturalDeriv k d →
  ∀z∈labels,eval (jets₀ z) P + ∑i∈range 6,
   (d:E→E)^[i+1] (jets₀ z 3)*eval (jets₀ z) (Q i)=0
theorem cap_of_index(P:Form k)(h:Raw.index P≤u):
  WeightCap Fin.val u (toE P):=by
 rw[←base_index (E:=E)] at h
 exact fun a ha=>(Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans h
theorem Result.toField(h:Result ρ fam F Gv):
  LinearData k E jets fam.labels (toE F) (toCoeff E Gv):=by
 refine⟨?_,?_,?_,?_,?_⟩
 · have nz (H:Form k) (hn:H≠0):toE H≠0:=
    (map_ne_zero_iff _ (MvPolynomial.map_injective _
     (IsFractionRing.injective (Polynomial k) E))).mpr hn
   rcases h.live with hf|⟨i,hi⟩
   · exact Or.inl (nz F hf)
   right
   refine⟨i.val,i.isLt,?_⟩
   rw[toCoeff,dif_pos i.isLt]
   exact mul_ne_zero (C_ne_zero.mpr (scale_ne E i)) (nz _ hi)
 · rw[base_degree]
   exact⟨h.main.1,cap_of_index F h.main.2⟩
 · intro j
   by_cases hj:j<6
   · rw[toCoeff,dif_pos hj]
     constructor
     · refine(totalDegree_mul ..).trans ?_
       rw[totalDegree_C,zero_add,base_degree]
       exact(h.bounds ⟨j,hj⟩).1
     exact((WeightCap.const (w:=(Fin.val:Coord→ℕ)) (scale E j)).mul
      (cap_of_index (E:=E) _ (h.bounds ⟨j,hj⟩).2)).mono (by omega)
   rw[toCoeff,dif_neg hj]
   constructor
   · rw[totalDegree_zero];omega
   intro _ ha
   simp at ha
 · intro j hj
   rw[toCoeff,dif_neg (not_lt.mpr hj)]
 intro δ hd z hz
 let P:=(fam.g z).map ρ
 have he:=congrArg ν (h.hits z hz)
 rw[map_zero,expression,map_add,map_sum] at he
 rw[←he,←Fin.sum_univ_eq_sum_range]
 congr 1
 · exact read_field _ _
 refine sum_congr rfl fun i _=> ?_
 rw[toCoeff,dif_pos i.isLt,map_mul,eval_C,map_mul,scaled_field hd]
 change (δ:E→E)^[i.val+1] (point E P 3) *
   (scale E i.val*eval (point E P) (toE (Gv i))) =
  ((δ:E→E)^[i.val+1] (point E P 3)*scale E i.val)*ν (eval (state P) (Gv i))
 rw[read_field,mul_assoc]
end Aster71.Contact.LinearFlex19
end
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 28000
noncomputable section
namespace Aster71.Contact.LinearFlex19
def tabF0(d:ℕ):=([4298756015260,4064922588156,3835745439554,3611342157354,3391830329456,3167931981900,2949048497666,2748607989106,2553573596626,2354443416172,2160841967750,1986513350790,1818107097824,1645894731144,1479726551342,1333666345910,1194046338522,1060984910146,934600441750,815011314302,698236171320,588446441840,485760842268,390300010584,302186699616,221545777040,148504225380,83191142008,25737739144,0,0,0]:List ℕ)[d]?.getD 0
def tabF1(d:ℕ):=([14422054,13834271,13248474,12664111,12080750,11459179,10836449,10268333,9701459,9094427,8487248,7940311,7396976,6813295,6232599,5720397,5216277,4721463,4237299,3765249,3286475,2822106,2373932,1943860,1533920,1146275,783226,447212,140810,0,0,0]:List ℕ)[d]?.getD 0
def matchF(d:ℕ):Prop:=
 base.subrow 0 (valueAt base 132178 (158*178286)) d=tabF0 d ∧
 base.subrow 0 (rapid base) d=tabF1 d
instance (d:ℕ):Decidable (matchF d):=by unfold matchF;infer_instance
def tabG0(d:ℕ):=([3921886047232,3696264392870,3475583922286,3259962223380,3036205698710,2817585722780,2621537295340,2431062301356,2232651685020,2039890957422,1870623691086,1707446106120,1536529987366,1371778683484,1231449098180,1097727028296,970730854800,838278688886,712649113150,593959715492,482328683606,377876126760,280724269070,190997449500,108822121862,34326854816,0,0,0,0,0]:List ℕ)[d]?.getD 0
def tabG1(d:ℕ):=([13397822,12820096,12244024,11669270,11040962,10411195,9852202,9295135,8681686,8068062,7532504,7001600,6413102,5827833,5330690,4843049,4366230,3842199,3328937,2827986,2341006,1869790,1416269,982512,570726,183256,0,0,0,0,0]:List ℕ)[d]?.getD 0
def tabG2(d:ℕ):=([11364392,10874011,10386684,9901815,9372357,8842340,8373072,7905750,7390311,6874477,6425024,5979125,5483197,4989158,4569900,4157924,3754290,3308804,2871332,2443176,2025771,1620690,1229644,854482,497191,159896,0,0,0,0,0]:List ℕ)[d]?.getD 0
def tabG3(d:ℕ):=([815070,779837,744436,708278,668212,627743,592032,556000,516400,476875,442616,408550,371256,334515,303406,273133,243875,212384,182068,152998,125242,98888,74024,50739,29124,9252,0,0,0,0,0]:List ℕ)[d]?.getD 0
def matchG(d:ℕ):Prop:=
 (side 158).subrow 0 (valueAt (side 158) 132178 (158*178286-132178)) d=tabG0 d ∧
 (side 158).subrow 0 (rapid (side 158)) d=tabG1 d ∧
 (side 148).subrow 0 (rapid (side 148)) d=tabG2 d ∧
 (side 158).subrow 0 paidRow d=tabG3 d
instance (d:ℕ):Decidable (matchG d):=by unfold matchG;infer_instance
end Aster71.Contact.LinearFlex19
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 28000
noncomputable section
namespace Aster71.Contact.LinearFlex19.Sea19
open Mix Mix.FlexQuota JointSeed
local infixl:65 " +% " => Nat.add
local infixl:65 " -% " => Nat.sub
local infixl:70 " *% " => Nat.mul
local infixl:70 " /% " => Nat.div

def lo(x y : ℕ) := x -% (x -% y)
def hi(x y : ℕ) := y +% (x -% y)

theorem lo_eq (x y : ℕ) : lo x y = min x y := by change x-(x-y)=min x y;omega
theorem hi_eq (x y : ℕ) : hi x y = max x y := by change y+(x-y)=max x y;omega
def calcT(c e v : ℕ) := lo (2 *% v) (v +% lo e c)
def limits(b c s r : ℕ) :=
 lo (lo (lo (3 *% s) (2 *% s +% r)) (lo (s +% b +% c) (s +% b +% r)))
   (lo ((6 *% s +% 3 *% b) /% 4) ((4 *% s +% 2 *% b +% r) /% 3))
def last(b c s r f t : ℕ) :=
 lo (lo (limits b c s r) (lo (s +% f +% r) ((2 *% s +% b +% f +% r) /% 2)))
      (lo (s +% t) (s +% (b +% t) /% 2))

def cover(B n z u e t j : ℕ) : Band :=
  let a := hi z (hi ((u +% 3 *% z +% 3) /% 4) (hi ((u +% 2 *% z +% 2 -% e) /% 3)
    (hi ((u +% z +% 1 -% t) /% 2) (u -% j))))
  let b := B -% z
  let w := lo n (lo (b +% 1) (lo ((3 *% b +% 2 -% u) /% 2)
    (lo (2 *% b +% e +% 1 -% u) (if Nat.ble u (b +% t) then n else 0))))
  ⟨a,w⟩

def calcBand(B n z u b c s e f v : ℕ) :=
 let t := calcT c e v
 let r := lo e f
 let h := lo (f +% r) t
 cover B n z u (lo r (h /% 2)) h (last b c s r f t)

theorem cb_eq(B n z u : ℕ) (L : Line) :
    calcBand B n z u L.b L.c L.s L.e L.f L.r = band L B n z u := by
  have e : L.middle + L.small = lo (L.f +% lo L.e L.f) (calcT L.c L.e L.r) := by
    simp only [Line.middle, Line.small, reduceF, reduceR, Line.t₀, calcT, lo_eq]
    change _ = min (L.f + min L.e L.f) (min (2*L.r) (L.r + min L.e L.c))
    omega
  simp only [band,e]
  simp only [calcBand,cover,Nat.ble_eq,calcT,last,limits,lo_eq,hi_eq,
    Line.small,Line.last,Line.t₀,reduceR,reduceU,Tickets.limit]
  rfl

def wid (b c d : ℕ) :=
 let g := b +% c +% d
 lo (213 -% g) (267 -% 2 *% g)

theorem wid_eq (m b c d : ℕ) : wid b c d = (side m).count 0 b c d := by
 simp only [wid,lo_eq,count,Nat.zero_add]
 rfl

def test (x : Pass) (b c d h : ℕ) : Bool :=
 let i := b -% x.u.i
 let j := c -% x.u.j
 let k := d -% x.u.k
 Nat.ble x.u.i b && Nat.ble x.u.j c && Nat.ble x.u.k d && Nat.ble (4 -% x.u.z) h &&
 Nat.ble (i +% 2 *% j +% 3 *% k) x.w && Nat.ble k x.l &&
 Nat.ble (j +% k) x.p && Nat.ble (j +% 2 *% k) x.r

def win (x : Pass) (b c d h : ℕ) :=
 let i := b -% x.u.i
 let j := c -% x.u.j
 let k := d -% x.u.k
 if test x b c d h then
   calcBand (266 -% 2 *% (b +% c +% d)) (wid b c d) x.u.q (158 -% (x.u.ell +% h))
     i j (x.w -% (i +% 2 *% j +% 3 *% k)) (x.l -% k) (x.p -% (j +% k)) (x.r -% (j +% 2 *% k))
 else ⟨0,0⟩

theorem win_eq (x : Pass) (b c d h : ℕ) : win x b c d h = x.window b c d h := by
 have e : test x b c d h = true ↔ x.inBox b c d h := by
   simp only [test,Pass.inBox,Bool.and_eq_true,Nat.ble_eq,and_assoc]; rfl
 rw [win,Pass.window]
 simp only [e,wid_eq 158]
 split
 · exact cb_eq _ _ _ _ (x.line b c d)
 · rfl

def force {α : Type} (f : ℕ → α) (n : ℕ) : α :=
 Nat.casesOn n (f 0) fun j => f (Nat.succ j)

theorem force_eq {α : Type} (f : ℕ → α) (n : ℕ) : force f n = f n := by cases n <;> rfl

def access (b c d h i : ℕ) := force (fun k => win (atPlan k) b c d h) i
def single (b c d h : ℕ) :=
 let k := selectors b c d h
 let u := access b c d h (Nat.mod k 4)
 let v := access b c d h (k /% 4)
 let n := wid b c d
 n -% ((u.hi -% u.lo) +% (lo v.hi (if Nat.ble (u.lo +% 1) u.hi then u.lo else n) -% v.lo))

theorem single_eq (b c d h : ℕ) : single b c d h = paid b c d h := by
 simp only [single,access,force_eq,win_eq,lo_eq,wid_eq 158,Nat.ble_eq,
   paid,planA,planB,firstPlan,otherPlan,cutoff]
 rfl

def batch (b c d : ℕ) :=
 single b c d 0 +% single b c d 1 +% single b c d 2 +% single b c d 3

theorem batch_eq (b c d : ℕ) : batch b c d = paidRow b c d := by
 simp only [batch,single_eq,paidRow,loop,Nat.zero_add]
 rfl

def step(m s n:ℕ):=
 let j:=lo n (m /% s +% 1)
 (2 *% j *% m -% j *% (j -% 1) *% s) /% 2
def west(m n r f u:ℕ):=
 let l:=lo n (lo r (u /% 3) +% 1)
 let h:=lo n (hi l (lo f ((u -% r) /% 2) +% 1))
 let j:=lo n (hi h (u -% (f +% r) +% 1))
 step m 4 l +% step (m -% r -% 3 *% l) 3 (h -% l) +%
 step (m -% (f +% r) -% 2 *% h) 2 (j -% h) +% step (m -% u -% j) 1 (n -% j)
def east(m z n r f u:ℕ):=
 let l:=lo n (lo r (u /% 3) +% 1)
 let h:=lo n (hi l (lo f ((u -% r) /% 2) +% 1))
 let j:=lo n (hi h (u -% (f +% r) +% 1))
 step (m -% z) 2 l +% step (m -% z -% r -% l) 1 (h -% l) +%
  (j -% h) *% (m -% z -% (f +% r)) +% step (m +% n -% 1 -% z -% u) 1 (n -% j)

theorem step_eq (m s n : ℕ) : step m s n = ramp m s n := by
  simp only [step,ramp,lo_eq];rfl

def rate(L:Line)(m B n:ℕ):=
 let x:=lo n (B /% 2 +% 1)
 let y:=B +% 1 -% x
 let t:=calcT L.c L.e L.r
 let w:=lo L.e L.f
 let r:=lo w (lo (L.f +% w) t /% 2)
 let j:=lo (L.f +% w) t -% r
 let u:=last L.b L.c L.s w L.f t
 west m x r j u +% (east m B y r j u -% east m B (y -% (n -% x)) r j u)

theorem rate_eq(L:Line)(m B n:ℕ) : rate L m B n = L.sum m B n 0 := by
  have hb : L.bonus m B n 0 = 0 := rfl
  simp only [rate,calcT,last,limits,west,east,step_eq,lo_eq,hi_eq,
    Line.sum,Line.left,Line.right,Line.small,Line.middle,Line.last,Line.t₀,
    clippedRamp,reverseRamp,reduceR,reduceF,reduceU,Tickets.limit,hb,Nat.sub_zero]
  rfl

def fee(m b c d : ℕ) :=
 let T:=side m
 let x:=shortPick T b c d
 if x∈T.choices 0 c d then
   rate (T.slab 0 b c d x) m (266 -% 2 *% (b +% c +% d)) (wid b c d)
 else T.cost 0 b c d

theorem fee_eq (m b c d : ℕ) : fee m b c d = rapid (side m) b c d := by
  simp only [fee,rapid,rate_eq,wid_eq m,rowcost]
  rfl

def mass(b c d : ℕ) := step (158 *% 178286 -% 132178 -% (b +% c +% d) *% 132178) 132178 (wid b c d)

theorem mass_eq (b c d : ℕ) :
    mass b c d = valueAt (side 158) 132178 (158*178286-132178) b c d := by
  simp only [mass,valueAt,wid_eq 158,step_eq]
  rfl

def row (f:ℕ→ℕ→ℕ→ℕ) (d : ℕ) :=
 let w := 90 -% 3 *% d
 if Nat.ble d 25 then
  loop (fun c => if (side 158).choices 0 c d = [] then 0
    else loop (fun b => f b c d) (w -% 2 *% c +% 1))
    (w /% 2 +% 1)
 else 0

theorem row_eq (m : ℕ) (f:ℕ→ℕ→ℕ→ℕ) (d : ℕ) : row f d = (side m).subrow 0 f d := by
  by_cases hd : d ≤ 25
  · have e : d ≤ (side m).H - 0 := hd
    have e' : Nat.ble d 25 = true := Nat.ble_eq.mpr hd
    rw [row,subrow]
    simp only [ite_eq_left e,ite_eq_left e',loop_eq]
    refine Finset.sum_congr rfl ?_
    intro c hc
    change c ∈ Finset.range ((90-3*d)/2+1) at hc
    have hc' := Finset.mem_range.mp hc
    by_cases ha : (side 158).choices 0 c d = []
    · have hd' : (side m).choices 0 c d = [] := ha
      rw [ite_eq_left ha]
      refine (Finset.sum_eq_zero fun b hb => ?_).symm
      exact ite_eq_right (fun e : (side m).Ok 0 0 b c d => e.2.2.2.2.2.2.2 hd')
    · rw [ite_eq_right ha]
      refine Finset.sum_congr rfl ?_
      intro b hb
      change b ∈ Finset.range (90-3*d-2*c+1) at hb
      have hb' := Finset.mem_range.mp hb
      refine (ite_eq_left (show (side m).Ok 0 0 b c d from ?_)).symm
      have hchoices : (side m).choices 0 c d ≠ [] := ha
      obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ hchoices
      obtain ⟨hp,h₁,h₂⟩ := choices_ok.mp hq
      have hq : q.1 ≤ 40 ∧ q.2 ≤ 50 := by
        change q ∈ ([(40,43),(38,45),(36,47),(34,50)]:List Shelf18) at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl <;> decide
      exact ⟨le_rfl,by change 0+0+b+c+d≤212;omega,by change 4*0+b+2*c+3*d≤90;omega,
         by change 0+d≤25;omega,by change 0+c+d≤40;omega,by change 2*0+c+2*d≤50;omega,
         by change 2*0+0+b+c+d+(b+c+d)≤266;omega,hchoices⟩
  · have e : ¬(d ≤ (side m).H - 0) := hd
    simp only [row,subrow, Nat.ble_eq,ite_eq_right e,ite_eq_right hd]

def provesG (d:ℕ) : Prop :=
 row mass d = tabG0 d ∧ row (fee 158) d = tabG1 d ∧ row (fee 148) d = tabG2 d ∧
 row batch d = tabG3 d
instance (d:ℕ) : Decidable (provesG d) := by unfold provesG;infer_instance

theorem collect {d:ℕ} (h:provesG d) : matchG d := by
  have hm := funext fun b => funext fun c => funext (mass_eq b c)
  have hb := funext fun b => funext fun c => funext (batch_eq b c)
  have hq := fun m => funext fun b => funext fun c => funext (fee_eq m b c)
  unfold provesG at h
  rw [row_eq 158 mass, row_eq 158 (fee 158), row_eq 148 (fee 148),row_eq 158 batch,hm,hb,hq,hq] at h
  exact h

end Aster71.Contact.LinearFlex19.Sea19
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 28000
section
noncomputable section
namespace Aster71.Contact.LinearFlex19
theorem rowG_6:matchG 6:=Sea19.collect (by decide+kernel)
end Aster71.Contact.LinearFlex19
end
end
section
noncomputable section
namespace Aster71.Contact.LinearFlex19
theorem rowG_7:matchG 7:=Sea19.collect (by decide+kernel)
end Aster71.Contact.LinearFlex19
end
end
section
noncomputable section
namespace Aster71.Contact.LinearFlex19
theorem rowG_8:matchG 8:=Sea19.collect (by decide+kernel)
end Aster71.Contact.LinearFlex19
end
end
section
noncomputable section
namespace Aster71.Contact.LinearFlex19
theorem rowG_9:matchG 9:=Sea19.collect (by decide+kernel)
end Aster71.Contact.LinearFlex19
end
end
section
noncomputable section
namespace Aster71.Contact.LinearFlex19
theorem nz5Z:matchG 12:=Sea19.collect (by decide+kernel)
theorem nz50:matchG 13:=Sea19.collect (by decide+kernel)
end Aster71.Contact.LinearFlex19
end
end
section
noncomputable section
namespace Aster71.Contact.LinearFlex19
theorem nz51:matchG 14:=Sea19.collect (by decide+kernel)
theorem nz52:matchG 15:=Sea19.collect (by decide+kernel)
theorem nz53:matchG 16:=Sea19.collect (by decide+kernel)
end Aster71.Contact.LinearFlex19
end
end
section
noncomputable section
namespace Aster71.Contact.LinearFlex19
theorem nz54:matchG 17:=Sea19.collect (by decide+kernel)
theorem nz55:matchG 18:=Sea19.collect (by decide+kernel)
theorem nz56:matchG 19:=Sea19.collect (by decide+kernel)
theorem nz57:matchG 20:=Sea19.collect (by decide+kernel)
end Aster71.Contact.LinearFlex19
end
end
section
noncomputable section
namespace Aster71.Contact.LinearFlex19
theorem nz58:matchG 21 :=Sea19.collect (by decide+kernel)
theorem nz59:matchG 22 :=Sea19.collect (by decide+kernel)
theorem nz6a:matchG 23 :=Sea19.collect (by decide+kernel)
theorem nz6b:matchG 24 :=Sea19.collect (by decide+kernel)
theorem nz6c:matchG 25 :=Sea19.collect (by decide+kernel)
theorem nz6d:matchG 26 :=Sea19.collect (by decide+kernel)
theorem nz6e:matchG 27 :=Sea19.collect (by decide+kernel)
theorem nz6f:matchG 28 :=Sea19.collect (by decide+kernel)
theorem nz6g:matchG 29 :=Sea19.collect (by decide+kernel)
theorem nz6h:matchG 30 :=Sea19.collect (by decide+kernel)
end Aster71.Contact.LinearFlex19
end
end
end
section
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole.Cluster
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:Driver E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
open Aster71.Integral19
variable{K₀:Type} [Field K₀]{φ:Poly E →+* K₀}{P:Polynomial (Poly E)}
 {u:K₀}{p:ℕ}
/-- The pole is minus the fourth derivative. The sign can be put into
each coefficient without changing its level. -/
theorem signed_slots(hx:x∈level B l Q m)(i:ℕ):
  (-1:Ext E ⧸ Q)^i*x∈level B l Q m:=by
 induction i with
 | zero=>rwa[pow_zero,one_mul]
 | succ i ih=>
  rw[show(-1:Ext E ⧸ Q)^(i+1)*x= -((-1:Ext E ⧸ Q)^i*x) by ring]
  exact Submodule.neg_mem _ ih
theorem signed_image(ψ:(Ext E ⧸ Q) →+* K₀)
  (hu:∀f,ψ (up Q f)=φ f)(hz:ψ (pole Q)= -u)(i:ℕ)(f:Poly E):
  ψ (pole Q^i*((-1:Ext E ⧸ Q)^i*up Q f))=φ f*u^i:=by
 rw[map_mul,map_mul,map_pow,map_pow,map_neg,map_one,hz,hu,←mul_assoc,←mul_pow,
  neg_mul_neg,mul_one,mul_comm]
/-- Euler elimination at the specialized degree q, followed by a change
of sign and transport along the graph embedding. -/
theorem jump_of_root[CharP E p][Q.IsPrime](hP:Bidegree P n w)(hs:Speeds B l s v)
  (hn:500*n≤r*s*δ)(hw:500*w≤r*v*δ)
  (hr:0<r)(hp:r≤p)(hR:P.map φ≠0)
  (hroot:(Polynomial.X-Polynomial.C u)^r∣P.map φ)
  (ψ:(Ext E ⧸ Q) →+* K₀)(hi:Function.Injective ψ)
  (hu:∀f,ψ (up Q f)=φ f)(hz:ψ (pole Q)= -u):
  Nonempty (Jump B l Q (P.map φ).natDegree r δ):=by
 obtain⟨hrq,hqn,hqw,hlead,hcost,g,hg,hh⟩:=hP.gap hr hp hR hroot
 let q:=(P.map φ).natDegree
 let a:=P.coeff q
 have step (f:Poly E) (h:Costs f n w):up Q f∈level B l Q (r*δ):=
  level_of_cap hs h.1 h.2 (by rwa[Nat.mul_right_comm]) (by rwa[Nat.mul_right_comm])
 have hne:up Q a≠0:=by
  intro he
  apply hlead
  rw[←hu]
  exact(congrArg ψ he).trans (map_zero _)
 refine⟨⟨hr,hrq,(-1)^q*up Q a,
  signed_slots (step _ (hcost.mono (Nat.sub_le _ _) (Nat.sub_le _ _))) _,
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hne,
  fun i=>(-1)^i*up Q (g i),?_,?_⟩⟩
 · intro i hi
   apply signed_slots
   exact step _ ((hh i hi).mono (by omega) (by omega))
 apply hi
 rw[signed_image ψ hu hz,map_sum]
 exact hg.trans (sum_congr rfl (fun i _=>(signed_image ψ hu hz i (g i)).symm))
end Aster71.Pole.Cluster
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole.Cluster
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:Driver E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
open Aster71.Integral19
variable{K₀:Type} [Field K₀]{φ:Poly E →+* K₀}{P:Polynomial (Poly E)}
 {u:K₀}{p:ℕ}{ι:Type}{T:Finset ι}{j₀:ι→J→E}{price:ℚ}
/-- The numerator is for minus the fourth derivative. -/
theorem regular_minus{x₀:J→E}(h:(mover d R).Regular d x₀):
  eval x₀ (-num d R)=eval x₀ (sep R)*d (x₀ 3):=by
 have hn:=h.unit
 change eval x₀ (sep R*sep R)≠0 at hn
 rw[map_mul] at hn
 have hv:=h.velocity 3
 change eval x₀ (sep R*field d R 3)=eval x₀ (sep R*sep R)*d (x₀ 3) at hv
 simp only[field,after,lt_self_iff_false,dite_false,ite_true,mul_zero,zero_sub,map_mul] at hv
 apply mul_left_cancel₀ (left_ne_zero_of_mul hn)
 rw[←mul_assoc]
 exact hv
/-- The same graph equation holds on the sample points and in its
fraction field.  No extra derivation of the latter is needed. -/
theorem point_root[CharP E p](o:Origin d T j₀ P n w r)
  (hh:Heavy B (base Q) T j₀ s v l price m)(hs:Speeds B l s v)
  (hdata:Data R (s/2) ((v+1)/2))
  (hreg:∀z∈T,(mover d R).Regular d (j₀ z))
  (ha:n+P.natDegree*(s/2)≤ m*s)(hb:w+P.natDegree*((v+1)/2-1)≤ m*v)
  (hk:RingHom.ker φ=base Q)(hu:φ (sep R)≠0)
  (hx:φ (-num d R)=φ (sep R)*u)(hp:p≠0)(hr:r≤p):
  (Polynomial.X-Polynomial.C u)^r∣P.map φ:=by
 letI:CharP K₀ p:=field_char hp φ
 have h₁:Costs (sep R) (s/2) ((v+1)/2-1):=hdata.sep_bounds
 have h₂:Costs (-num d R) (s/2+1) ((v+1)/2-1+4):=
  Costs.neg (Costs.mono (hdata.num_bounds d) le_rfl (by omega))
 apply root_power hr
 intro i hi
 let a:=([]:List (Fin 5)) ++ List.replicate i 4
 have hlen:a.length<r:=by simp[a,hi]
 rw[Polynomial.iterate_derivative_map,Polynomial.eval_map]
 have he:=o.hits a hlen
 unfold a at he
 rw[Fifth.fourths] at he
 exact(o.degree.partial_cost i).transfer hh hs h₁ h₂
  ((Nat.add_le_add (Nat.sub_le n i) (Nat.mul_le_mul_right _ (derivative_degree P i))).trans ha)
  ((Nat.add_le_add (Nat.sub_le w (4*i)) (Nat.mul_le_mul_right _ (derivative_degree P i))).trans hb)
  hk hu hx (fun z=>d (j₀ z 3)) (fun z hz=>regular_minus (hreg z hz)) he
end Aster71.Pole.Cluster
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole.Cluster
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:Driver E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
open Aster71.Integral19
variable{K₀:Type} [Field K₀]{φ:Poly E →+* K₀}{P:Polynomial (Poly E)}
 {u:K₀}{p:ℕ}{ι:Type}{T:Finset ι}{j₀:ι→J→E}{price:ℚ}
/-- A live coefficient and the actual sample vanishing data suffice
for a jump. The reduced degree q can be smaller than the formal degree. -/
theorem activate[Q.IsPrime][CharP E p](o:Origin d T j₀ P n w r)
  (hh:Heavy B (base Q) T j₀ s v l price m)(hs:Speeds B l s v)
  (hdata:Data R (s/2) ((v+1)/2))
  (hreg:∀z∈T,(mover d R).Regular d (j₀ z))
  (hroom:Room B l Q (sep R) (num d R) (last R))
  (ha:n+P.natDegree*(s/2)≤ m*s)(hb:w+P.natDegree*((v+1)/2-1)≤ m*v)
  (hn:500*n≤r*s*δ)(hw:500*w≤r*v*δ)
  (hp:p≠0)(hr:0<r)(hrp:r≤p)
  (hlive:∃i,P.coeff i∉base Q):
  ∃q,Nonempty (Jump B l Q q r δ):=by
 let ψ:=algebraMap (Ext E ⧸ Q) (FractionRing (Ext E ⧸ Q))
 let φ:=ψ.comp ((Ideal.Quotient.mk Q).comp (inc E).toRingHom)
 let y:= -(ψ (pole Q))
 have hi:Function.Injective ψ:=IsFractionRing.injective _ _
 have hφ (f:Poly E):ψ (up Q f)=φ f:=rfl
 have hk:RingHom.ker φ=base Q:=by
  ext f
  rw[RingHom.mem_ker,←hφ,←map_zero ψ,hi.eq_iff]
  exact Ideal.Quotient.eq_zero_iff_mem
 have hu:φ (sep R)≠0:=by
  rw[←hφ,←map_zero ψ,ne_eq,hi.eq_iff]
  exact hroom.nonzero
 have hy:φ (-num d R)=φ (sep R)*y:=by
  unfold y
  rw[map_neg,←hφ,←hφ,←hroom.graph,map_mul,mul_neg,mul_comm]
 obtain⟨i,hi'⟩:=hlive
 have hR:P.map φ≠0:=by
  intro ht
  apply hi'
  rw[←hk,RingHom.mem_ker,←Polynomial.coeff_map,ht,Polynomial.coeff_zero]
 have hroot:=point_root o hh hs hdata hreg ha hb hk hu hy hp hrp
 exact⟨_,jump_of_root o.degree hs hn hw hr hrp hR hroot ψ hi hφ (neg_neg _).symm⟩
end Aster71.Pole.Cluster
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard
open MvPolynomial Finset Koala73.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable {E F : Type} [Field E] [Field F] {φ : Poly E →+* F}
    {H P G Q : Poly E} {q : Base E} {d : Derivation ℤ E E} {δ : Derivation ℤ F F}
    {M : Motion E J} {m n p w : ℕ}

open Koala73.Loom
variable {ι : Type} [Fintype ι] {t : ι → ℕ} {m n w : ℕ}
    {P Q : Polynomial (MvPolynomial ι F)}

def pack (P : Polynomial (MvPolynomial ι F)) : MvPolynomial (Option ι) F :=
  (optionEquivLeft F ι).symm P

def assign (w : ℕ) (t : ι → ℕ) (i : Option ι) := i.elim w t

def scale (w : ℕ) (t : ι → ℕ) (P : Polynomial (MvPolynomial ι F)) : ℕ :=
  weightedTotalDegree (assign w t) (pack P)

theorem packed (P : Polynomial (MvPolynomial ι F)) (i : ℕ) (a : ι →₀ ℕ) :
    (pack P).coeff (a.optionElim i) = (P.coeff i).coeff a := by
  rw [←optionEquivLeft_coeff_coeff,pack,AlgEquiv.apply_symm_apply]

theorem assign_value (t : ι → ℕ) (w i : ℕ) (a : ι →₀ ℕ) :
    Finsupp.weight (assign w t) (a.optionElim i) = i*w + Finsupp.weight t a := by
  rw [Finsupp.weight_eq_sum,Fintype.sum_option,Finsupp.weight_eq_sum]
  simp only [assign,Finsupp.optionElim_apply_none,Finsupp.optionElim_apply_some,
    Option.elim_none,Option.elim_some,smul_eq_mul]

theorem scale_iff :
    scale w t P ≤ n ↔ ∀ i, P.coeff i ≠ 0 → i*w + weightedTotalDegree t (P.coeff i) ≤ n := by
  unfold scale
  rw [cap_equiv]
  constructor
  · intro h i hi
    obtain ⟨a,ha,he⟩ := (P.coeff i).support.exists_mem_eq_sup (support_nonempty.mpr hi)
      (Finsupp.weight t)
    have hg := h (a.optionElim i) (mem_support_iff.mpr (by rw [packed];exact mem_support_iff.mp ha))
    rwa [assign_value,←he] at hg
  intro h a ha
  rw [mem_support_iff,←Finsupp.optionElim_some a,packed] at ha
  have he := h (a none) (fun hz => ha (by rw [hz,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]))
  rw [←Finsupp.optionElim_some a,assign_value]
  exact (Nat.add_le_add_left (le_weightedTotalDegree t (mem_support_iff.mpr ha)) _).trans he

theorem scale_mul (w : ℕ) (t : ι → ℕ) (hp : P ≠ 0) (hq : Q ≠ 0) :
    scale w t (P*Q) = scale w t P + scale w t Q := by
  unfold scale pack
  rw [map_mul,weight_mul _ ((map_ne_zero_iff _ (AlgEquiv.injective _)).mpr hp)
    ((map_ne_zero_iff _ (AlgEquiv.injective _)).mpr hq)]



end Aster71.Orchard
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard
open MvPolynomial Finset Koala73.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable {E F : Type} [Field E] [Field F] {φ : Poly E →+* F}
    {H P G Q : Poly E} {q : Base E} {d : Derivation ℤ E E} {δ : Derivation ℤ F F}
    {M : Motion E J} {m n p w : ℕ}

open Contact Koala73.Loom
variable {k : Type} [Field k] {R S : Polynomial (Form k)} {r s t : ℕ}

private abbrev fibre (k : Type) [Field k] := FractionRing (Polynomial k)
private def fibreMap (k : Type) [Field k] : Form k →+* Poly (fibre k) :=
  MvPolynomial.map (algebraMap (Polynomial k) _)

def ordinary (R : Polynomial (Form k)) : ℕ :=
  scale 1 1 (R.map (fibreMap k))
def index (R : Polynomial (Form k)) : ℕ :=
  scale 4 Fin.val (R.map (fibreMap k))
def vertical (R : Polynomial (Form k)) : ℕ :=
  scale 0 (Raw.weight 0) (R.map Raw.wide)

theorem ordinary_iff : ordinary R ≤ n ↔ ∀ i, R.coeff i ≠ 0 →
    i+(R.coeff i).totalDegree ≤ n := by
  have hi : Function.Injective (fibreMap k) := Raw.base_inj
  unfold ordinary
  rw [scale_iff]
  simp only [Polynomial.coeff_map,map_ne_zero_iff _ hi,mul_one,weightedTotalDegree_one]
  simp only [fibreMap,Raw.base_degree]

theorem index_iff : index R ≤ w ↔ ∀ i, R.coeff i ≠ 0 →
    i*4 + Raw.index (R.coeff i) ≤ w := by
  have hi : Function.Injective (fibreMap k) := Raw.base_inj
  unfold index
  rw [scale_iff]
  simp only [Polynomial.coeff_map,map_ne_zero_iff _ hi]
  exact forall_congr' fun i => imp_congr_right fun _ => by
    change i*4 + Census.idx (fibreMap k (R.coeff i)) ≤ w ↔ _
    rw [fibreMap,Raw.base_index]

theorem vertical_iff : vertical R ≤ m ↔ ∀ i, R.coeff i ≠ 0 →
    Raw.altitude 0 (R.coeff i) ≤ m := by
  unfold vertical
  rw [scale_iff]
  have hi : Function.Injective (Raw.wide (k:=k)) :=
    (injective_iff_map_eq_zero _).mpr fun _ h => by by_contra hn; exact Raw.wide_ne hn h
  simp only [Polynomial.coeff_map,map_ne_zero_iff _ hi,mul_zero,zero_add]
  rfl

private theorem f_ne (h : R ≠ 0) : R.map (fibreMap k) ≠ 0 := by
  intro he
  exact h (Polynomial.map_injective (fibreMap k) Raw.base_inj (he.trans (Polynomial.map_zero _).symm))

theorem ordinary_mul (h : R ≠ 0) (g : S ≠ 0) :
    ordinary (R*S) = ordinary R + ordinary S := by
  unfold ordinary
  rw [Polynomial.map_mul,scale_mul _ _ (f_ne h) (f_ne g)]

theorem index_mul (h : R ≠ 0) (g : S ≠ 0) : index (R*S) = index R + index S := by
  unfold index
  rw [Polynomial.map_mul,scale_mul _ _ (f_ne h) (f_ne g)]

theorem vertical_mul (h : R ≠ 0) (g : S ≠ 0) : vertical (R*S) = vertical R + vertical S := by
  have hi : Function.Injective (Raw.wide (k:=k)) :=
    (injective_iff_map_eq_zero _).mpr fun _ h => by by_contra hn; exact Raw.wide_ne hn h
  have hn (P : Polynomial (Form k)) (hp : P ≠ 0) : P.map Raw.wide ≠ 0 := by
    intro he
    exact hp (Polynomial.map_injective _ hi (he.trans (Polynomial.map_zero _).symm))
  unfold vertical
  rw [Polynomial.map_mul,scale_mul _ _ (hn R h) (hn S g)]

theorem size (R : Polynomial (Form k)) : index R ≤ 3*ordinary R + R.natDegree := by
  apply index_iff.mpr
  intro i hi
  have hw := Raw.index_le_degree (R.coeff i)
  have hn := ordinary_iff.mp (le_rfl : ordinary R ≤ ordinary R) i hi
  have ht := Polynomial.le_natDegree_of_ne_zero hi
  omega

theorem piece (R : Polynomial (Form k)) (i : ℕ) (hi : R.coeff i ≠ 0) :
    i ≤ ordinary R ∧ 4*i ≤ index R ∧
    R.coeff i ∈ box k (ordinary R-i) (index R-4*i) (index R-4*i) := by
  have hn := ordinary_iff.mp (le_rfl : ordinary R ≤ ordinary R) i hi
  have hw := index_iff.mp (le_rfl : index R ≤ index R) i hi
  rw [full_box]
  omega

theorem split_costs (hn : R ≠ 0) (h : S ∣ R) :
    ordinary S ≤ ordinary R ∧ index S ≤ index R ∧ vertical S ≤ vertical R := by
  obtain ⟨G,rfl⟩ := h
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp hn
  rw [ordinary_mul a b,index_mul a b,vertical_mul a b]
  omega


end Aster71.Orchard
end
end
section
/- Convert the output of Orchard.Offer.get, keeping the bound in the
   coefficient variable separate from both bounds on the four variables. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Blossom
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Contact Integral19 Orchard
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E:Type} [Field E]{k:Type} [Field k][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E]{d:Derivation ℤ E E}{ι:Type}
  {T:Finset ι}{j:ι→J→E}{n w r L:ℕ}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
theorem origin(offer:∃R:Polynomial (Form k),
  R≠0∧Orchard.ordinary R≤n∧Orchard.index R≤w∧Orchard.vertical R≤L ∧
  Origin d T j (R.map toE) n w r)
  (hL:L≤1100000000):
  ∃P,Origin d T j P n w r∧ ∀i,PolyBox k 1100000000 (P.coeff i):=by
 obtain⟨R,_,_,_,hv,h⟩:=offer
 refine⟨R.map toE,h,?_⟩
 intro i
 rw[Polynomial.coeff_map]
 by_cases hi:R.coeff i=0
 · rw[hi,map_zero];exact PolyBox.zero
 exact polyBox_map (Raw.altitude_iff.mp ((Orchard.vertical_iff.mp hv i hi).trans hL))
end Aster71.Blossom
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole.Cluster
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:Driver E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
open Aster71.Integral19 Koala73.Protocol
variable{P:Polynomial (Poly E)}{ι:Type}{T:Finset K}{j₀:K→J→E}
 {G:Ideal (Poly E)}{fee:ℚ}
/-- If the relation specializes nontrivially, the multiplicity calculation
applies on every regular heavy restriction of the sample. -/
theorem Offer.live[CharP E 2130706433](o:Origin d T j₀ P n w r)(hs:Speeds B l s v)
  (hb:n≤184)(hc:w≤94)(hr:0<r)(hr':r≤3)
  (hn:500*n≤r*s*δ)(hw:500*w≤r*v*δ)
  (hlive:∃i,P.coeff i∉G):
  Offer B G T j₀ l s v δ d fee:=by
 intro T' hT hh R hdata hreg Q hQ hbase hroom
 have hp:P.natDegree≤23:=o.degree.limit.2.trans (by omega)
 have ha:n+P.natDegree*(s/2)≤18000*s:=by
  have:=hs.ordinary
  have:=Nat.mul_le_mul_right (s/2) hp
  omega
 have hv:w+P.natDegree*((v+1)/2-1)≤18000*v:=by
  have:=hs.index
  have:=Nat.mul_le_mul_right ((v+1)/2-1) hp
  omega
 rw[←hbase] at hh hlive
 obtain⟨q,h⟩:=activate (o.restrict hT) hh hs hdata hreg hroom ha hv hn hw
  (by decide:2130706433≠0) hr (by omega) hlive
 exact⟨q,r,h⟩
end Aster71.Pole.Cluster
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole.Cluster
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:Driver E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
open Aster71.Integral19 Koala73.Protocol
variable{T T₀:Finset K}{j₀:K→J→E}{G:Ideal (Poly E)}
 {k₀:Type} [Field k₀][Algebra (Polynomial k₀) E][CharP E 2130706433]
def Packet(k:Type)[Field k][Algebra (Polynomial k) E]
  (d:Derivation ℤ E E)(T:Finset K)(j₀:K→J→E)(n w r:ℕ):Prop:=
 ∃P,Origin d T j₀ P n w r∧ ∀i,PolyBox k 1100000000 (P.coeff i)
/-- The short equations are needed only when the relation disappears
coefficient by coefficient at the generic point. -/
theorem Options.build(h:Packet k₀ d T₀ j₀ n w r)(hT:T⊆T₀)
  (hb:n≤184)(hc:w≤94)(hr:0<r)(hr':r≤3)
  (recover:∀F:Poly E,F≠0→F∈G→ Costs F n w →
   PolyBox k₀ 1100000000 F→ Separate k₀ G n (w+1)):
  Options k₀ G T j₀ d n w r:=by
 obtain⟨P,hP,hbox⟩:=h
 by_cases hlive:∃i,P.coeff i∉G
 · exact Or.inl fun _ _ _ _ _ _ hs hn hw=>
    Offer.live (hP.restrict hT) hs hb hc hr hr' hn hw hlive
 push Not at hlive
 let i:=P.natDegree
 have hn:P.coeff i≠0:=by
  unfold i
  rw[Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr hP.live
 exact Or.inr (recover _ hn (hlive i)
  ((hP.degree _ hn).2.2.mono (Nat.sub_le _ _) (Nat.sub_le _ _)) (hbox i))
theorem Harvest.build(h₁:Packet k₀ d T₀ j₀ 97 50 1)
  (h₂:Packet k₀ d T₀ j₀ 141 74 2)(h₃:Packet k₀ d T₀ j₀ 184 94 3)
  (hT:T⊆T₀)
  (recover:∀{n w:ℕ}{P:Poly E},P≠0→ P∈G→ Costs P n w →
   PolyBox k₀ 1100000000 P→n≤303→3≤w→ Separate k₀ G n (w+1)):
  Harvest k₀ G T j₀ d:=by
 constructor
 · exact Options.build h₁ hT Dp Dp Dp Dp
    (fun _ hp hm hc hx=>recover hp hm hc hx Dp Dp)
 · exact Options.build h₂ hT Dp Dp Dp Dp
    (fun _ hp hm hc hx=>recover hp hm hc hx Dp Dp)
 exact Options.build h₃ hT Dp Dp Dp Dp
  (fun _ hp hm hc hx=>recover hp hm hc hx Dp Dp)
end Aster71.Pole.Cluster
end
end
section
/- A coefficient that vanishes on the base surface yields a short
   equation with a separating last partial on the same surface. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Blossom
open MvPolynomial Koala73.Geometry Integral19
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  [CharP E 2130706433][Infinite E]
  {d:Derivation ℤ E E}{δ:Derivation ℤ F F}{M:Motion E J}
  {I:Ideal (Poly E)}{P:Poly E}{n w:ℕ}
theorem Site.recover(h:Site φ M d δ)(hd:NaturalDeriv k d)
  (hk:RingHom.ker φ=I)(hp:P≠0)(hm:P∈I)
  (hc:Costs P n w)(hx:PolyBox k 1100000000 P)(hn:n≤303)(hw:3≤w):
  ∃R,Law R 3 n (w+1)∧R∈I∧pderiv 3 R∉I∧ShortEq k R:=by
 subst I
 obtain⟨R,hr,hder,he,hs⟩:=h.separateLaw hp (RingHom.mem_ker.mp hm) hc hn hw
 exact⟨R,hr,RingHom.mem_ker.mpr he,fun ht=>hs (RingHom.mem_ker.mp ht),
  chart_short (hder.polyBox hd hx) le_rfl (hr.ordinary.trans hn)⟩
end Aster71.Blossom
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Blossom
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol Koala73.Loom Integral19 Contact
open Aster71.Pole.Cluster
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Infinite E][Field F][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:Poly E →+* F}{M:Motion E J}{δ:Derivation ℤ F F}
  {d:Derivation ℤ E E}{T T₀:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{p:MidRate}{s v l f r a:ℕ}{R:Poly E}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
variable{P:Polynomial (Poly E)}{Z₀ H:Poly E}{A:ℕ→ Poly E}
 {S V m n w t:ℕ}{u:ℚ}
/-- The polynomial P is fixed once for the full sample, before selecting a
prime surface inside the hypersurface or choosing either ambient chart. -/
structure Triple(k:Type) [Field k] [Algebra (Polynomial k) E]
  (d:Derivation ℤ E E)(T:Finset K)(j:K→J→E)
  (P:Polynomial (Poly E)):Prop where
 origin:Origin d T j P 184 94 3
 boxed:∀i,PolyBox k 1100000000 (P.coeff i)
theorem Triple.nr68(offer:∃R:Polynomial (Form k),R≠0 ∧
  Orchard.ordinary R≤184∧Orchard.index R≤94 ∧
  Orchard.vertical R≤137*178286-2*46108∧Origin d T j (R.map toE) 184 94 3):
  ∃P,Triple k d T j P:=by
 obtain⟨P,hP,hb⟩:=Blossom.origin offer (by decide)
 exact⟨P,hP,hb⟩
theorem Triple.restrict(h:Triple k d T₀ j P)(ht:T⊆T₀):Triple k d T j P:=
 ⟨h.origin.restrict ht,h.boxed⟩
theorem Triple.specialize(h:Triple k d T j P)
  (ha:φ (P.coeff P.natDegree)≠0):
  P.map φ≠0∧(P.map φ).natDegree=P.natDegree∧P.natDegree≤23:=by
 have hm:(P.map φ).coeff P.natDegree≠0:=by rw[Polynomial.coeff_map];exact ha
 refine⟨fun he=>hm (by rw[he,Polynomial.coeff_zero]),?_,h.origin.degree.limit.2⟩
 exact le_antisymm (Polynomial.natDegree_map_le) (Polynomial.le_natDegree_of_ne_zero hm)
theorem Triple.shut(h:Triple k d T j P)(site:Site φ M d δ)
  (hd:NaturalDeriv k d)(hk:RingHom.ker φ=G)
  (ha:φ (P.coeff P.natDegree)=0)
  (hn:184-P.natDegree≤n)(hw:94-4*P.natDegree≤w)
  (hb:n≤303)(hc:3≤w):
  Separate k G n (w+1):=by
 have he:P.coeff P.natDegree≠0:=by
  rw[Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr h.origin.live
 have hm:P.coeff P.natDegree∈G:=by rw[←hk];exact RingHom.mem_ker.mpr ha
 exact site.recover hd hk he hm ((h.origin.degree _ he).2.2.mono hn hw)
  (h.boxed _) hb hc
/-- The transfer uses the original sample vanishing only on the heavy
restriction. The W-degree here is still the formal degree, at most 23. -/
theorem Triple.root{T':Finset K}(h:Triple k d T j P)
  (ht:T'⊆T)(heavy:Heavy B G T' j s v l u m)(hs:Speeds B l s v)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)
  (hS:184+23*S≤ m*s)(hV:94+23*V≤ m*v)
  (hreg:∀z∈T',M.Regular d (j z))
  (path:Journey φ d δ M)(hy:Coordinates φ δ)(hk:RingHom.ker φ=G):
  (Polynomial.X-Polynomial.C (trajectory φ δ 4))^3∣P.map φ:=by
 have hq:P.natDegree≤23:=h.origin.degree.limit.2
 exact(h.origin.restrict ht).roots heavy hs h₁ h₂
  ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hq) _).trans hS)
  ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hq) _).trans hV)
  hreg path hy hk (by decide:2130706433≠0) (by decide) []
end Aster71.Blossom
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Blossom
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol Koala73.Loom Integral19 Contact
open Aster71.Pole.Cluster
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Infinite E][Field F][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:Poly E →+* F}{M:Motion E J}{δ:Derivation ℤ F F}
  {d:Derivation ℤ E E}{T T₀:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{p:MidRate}{s v l f r a:ℕ}{R:Poly E}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
variable{P:Polynomial (Poly E)}{Z₀ H:Poly E}{A:ℕ→ Poly E}
 {S V m n w t:ℕ}{u:ℚ}
/-- The two lower-order inputs are global. Their coefficients are
examined in each residue field only when a fallback is used. -/
theorem Triple.harvest(h:Triple k d T j P)(site:Site φ M d δ)
  (hd:NaturalDeriv k d)(hk:RingHom.ker φ=G)(hT:T⊆T₀)
  (h₁:∃R:Polynomial (Form k),
   R≠0∧Orchard.ordinary R≤97∧Orchard.index R≤50 ∧
   Orchard.vertical R≤72*178286∧Origin d T₀ j (R.map toE) 97 50 1)
  (h₂:∃R:Polynomial (Form k),
   R≠0∧Orchard.ordinary R≤141∧Orchard.index R≤74 ∧
   Orchard.vertical R≤105*178286-46108∧Origin d T₀ j (R.map toE) 141 74 2):
  Harvest k G T j d:=by
 obtain⟨U,hU,hu⟩:=Blossom.origin h₁ Dp
 obtain⟨V,hV,hv⟩:=Blossom.origin h₂ Dp
 exact Harvest.build ⟨U,hU.restrict hT,hu⟩ ⟨V,hV.restrict hT,hv⟩
  ⟨P,h.origin,h.boxed⟩ (Subset.refl T)
  (fun hp hm hc hx hn hw=>site.recover hd hk hp hm hc hx hn hw)
namespace Triple
theorem first(rules:Rules k G T j d p)(batch:Harvest k G T j d)
  (hs:Speeds B l 282 151)(pay:PayWith B G T j l 282 151 2993578986 172 d p):
  Bound B G T j l 2993578986:=by
 rcases batch.one with h|h
 · exact pay (h _ _ _ _ _ _ hs Dp Dp)
 obtain⟨D,hD,ha,hb⟩:=exact_box (s:=192) (v:=97) Dp Dp
  Dp Dp
 have hr:=rules.law hD (by unfold Affordable;decide+kernel:Affordable 3840504244 269)
  h (by unfold Pole.Cluster.Fits;decide)
 exact Bound.scale (hr (Offer.driver hD.speeds Dp Dp))
  rules.dimension hs hD.speeds ha hb (by decide+kernel)
theorem second(rules:Rules k G T j d p)(batch:Harvest k G T j d)
  (hs:Speeds B l s v)(hn:500*141≤2*s*a)(hw:500*74≤2*v*a)
  (hf:2993578986*282^2≤f*s^2∧2993578986*151^2≤f*v^2)
  (pay:PayWith B G T j l s v f a d p):
  Bound B G T j l f:=by
 rcases batch.two with h|h
 · exact pay (h _ _ _ _ _ _ hs hn hw)
 obtain⟨D,hD,ha,hb⟩:=exact_box (s:=282) (v:=151) Dp Dp
  Dp Dp
 have hr:=rules.law hD (by unfold Affordable;decide+kernel:Affordable 2993578986 172)
  h (by unfold Pole.Cluster.Fits;decide)
 exact Bound.scale (first rules batch hD.speeds hr) rules.dimension hs hD.speeds ha hb hf
theorem narrow(rules:Rules k G T j d p)(batch:Harvest k G T j d)
  (hs:Speeds B l 366 185)(pay:PayWith B G T j l 366 185 2364933434 100 d p):
  Bound B G T j l 2364933434:=
 second rules batch hs Dp Dp (by decide+kernel) pay
end Triple
end Aster71.Blossom
end
end
end
section
section
/- Input to the graph argument. The driver and the separate short equation
   are independent. Uses the pole geometry of Harry0597's QuinticLocal18,
   adapted from espitau #1015, a12a547da9757db47b87bd1545a094bec36fa519. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Blossom
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E:Type} [Field E]
structure SurfaceRide335(B:Box J) (I:Ideal (Poly E)) (T:Finset K)
  (j:K→J→E)(l s v:ℕ)(d:Derivation ℤ E E)(r:MidRate):Prop where
 speeds:Speeds B l s v
 prime:I.IsPrime
 size:dim I=2
 sites:∀z∈T,j z∈zeroLocus E I
 curves:RateCap (B.chart E) I T j (fun _=>1) 1 ((r.c+1:ℚ)/l)
 ready:∃R:Pole.Driver E,Pole.Data R (s/2) ((v+1)/2) ∧
  (Pole.mover d R).Small B.S s∧(Pole.mover d R).Small B.T v ∧
  ∀(P:Poly E) (a w:ℕ),Law P 3 a w→pderiv 3 P∉I →
   a≤335→w≤145 →
   ∃L∉I,Tariff B s v L 2∧ ∀z∈T,eval (j z) L≠0 →
    eval (j z) (pderiv 3 P)≠0∧(Pole.mover d R).Regular d (j z)
end Aster71.Blossom
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
From ClusterTrim19, with a short 335/145 equation and the larger charts. -/
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
 {φ:MvPolynomial Coord E →+* F}{M N:Motion E Coord}
 {T:Finset K}{f:Family}{ι:K →+* E}{u:E}
 {j:K→ Coord→E}{B:Box Coord}
 {s v l n y:ℕ}{a:ℚ}{P Q:Ideal (MvPolynomial Coord E)}
theorem Heavy.nna7(h:Heavy B P T j s v l a 18000)(hs:Speeds B l s v)
  (hu:s≤600)(hM:M.Small B.S s)(hN:N.Small B.S 668)
  (hm:∀z∈T,M.Regular d (j z))(hn:∀z∈T,N.Regular d (j z)):
  Parallel d P M N:=by
 rw[hs.first] at hM hN
 have hh (i:Coord):N.D*M.v i-M.D*N.v i∈P:=by
  refine h.contains (hs.ordinary_charge _) (t:=1) (by decide) ?_ ?_
  · have h₀:=total_of_cap (hN.denom.mul (hM.velocity i))
    have h₁:=total_of_cap (hM.denom.mul (hN.velocity i))
    have h₂:=(totalDegree_sub ..).trans (max_le_max h₀ h₁)
    omega
  intro z hz
  rw[thick_one,aeval_eq_eval,map_sub,map_mul,map_mul,(hm z hz).velocity,(hn z hz).velocity,
   mul_left_comm,sub_self]
 intro A
 unfold Motion.differential
 rw[dr_apply,dr_apply,mul_add,mul_add,mul_sum,mul_sum,mul_left_comm N.D M.D,
  add_sub_add_left_eq_sub,←sum_sub_distrib]
 apply Ideal.sum_mem
 intro i _
 rw[←mul_assoc,←mul_assoc,←sub_mul]
 exact Ideal.mul_mem_right _ _ (hh i)
end Aster71
end
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
theorem Trace.nnc0[CharP E 2130706433]
  {δ₁ g:ℕ}(hplain:118093*18002≤g)
  (hcharge:75521*76061*(64013+380*δ₁)+250000*21000000≤250000*g)
  (hbudget:Pole.Cluster.Supply B₀ G T j₀ l s v₀ δ₁ d)
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75521)(hl:l≤22000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hsv:v₀≤ s)(hs:350≤ s)(hv:165≤v₀)(hs':s≤600)
  (graph:nb6o δ₁ B₀ j₀ l s v₀ d b ι (ν Polynomial.X) n r)
  (hh:Heavy B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 18000)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb':b₀≤335)(hw:w₀≤145)
  {A₀:Pole.Driver E}(hdata:Pole.Data A₀ (s/2) ((v₀+1)/2))
  (h₁:(Pole.mover d A₀).Small B₀.S s)(h₂:(Pole.mover d A₀).Small B₀.T v₀)
  (hm:∀z∈T,(Pole.mover d A₀).Regular d (j₀ z))
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤540)(hVw:WeightCap Fin.val 235 V)
  (hVz:∀z∈T,eval (j₀ z) V=0)
  (hR:R∈G)(hR':pderiv 3 R∉G)(hreg:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  {b₁:ℕ}(hLaw:Law R 3 b₁ w₁)(hb₁:b₁≤335)(ha₁:w₁≤145)
  (hRk:ShortEq k R)(hUk:ShortEq k U∨U∣R)(hVk:ShortEq k V):
  Cap (load G T j₀ (fun _=>1)) 2 (((Trace.reserve19 g)/(l:ℚ)^2)*coeff (B₀.chart E) G 2):=by
 have hc:r.c+1≤118093:=by have:=hr.tight;omega
 let M:=Pole.mover d A₀
 have hM:Normal d M:=Pole.mover_normal d A₀
 have h₀:M.value=0:=rfl
 have hD (z:K) (hz:z∈T):eval (j₀ z) (Pole.sep A₀)≠0:=by
  intro he'
  apply(hm z hz).unit
  change eval _ (Pole.sep A₀*Pole.sep A₀)=0
  rw[map_mul,he',zero_mul]
 have hs₁:(scalarMotion d R).Small B₀.S 668:=by
  rw[he.first];exact hLaw.first (by decide) (by omega)
 have hs₂:(scalarMotion d R).Small B₀.T 285:=by
  rw[he.second];exact hLaw.second (by omega)
 have hreg' (z:K) (hz:z∈T):(scalarMotion d R).Regular d (j₀ z):=
  (hjet.aligned z hz).full_regular (by rw[←aeval_eq_eval];exact hh.sites z hz R hR) (hreg z hz)
 have hmem:V∈G:=hh.contains (he.ordinary_charge V)
  (t:=1) (by decide) (by omega)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact hVz z hz))
 have hdeg:=hu.ordinary.trans hb'
 have ht:=hh.nna1 he (p:=2130706433) (by decide) (by decide)
  hLaw h₁ h₂ hm hR hR' hb₁ hU' hU hdeg ⟨V,hV,hVd,hVz⟩
 have hpar:=hh.nna7 he (by omega) h₁ hs₁ hm hreg'
 have ht₀:T.Nonempty:=by
  by_contra! h
  apply hh.excess
  apply load_unit hh.dim_eq
  rw[h,card_empty,Nat.cast_zero]
  positivity
 obtain⟨y,hy⟩:=ht₀
 have hmG:M.D∉G:=fun h'=>(hm y hy).unit (by rw[←aeval_eq_eval];exact hh.sites y hy _ h')
 have hsG:(scalarMotion d R).D∉G:=fun h'=>(hreg' y hy).unit
  (by rw[←aeval_eq_eval];exact hh.sites y hy _ h')
 have hst:=hpar.tangent hh.prime (le_refl _) hmG ht
 have hsepD:Pole.sep A₀∉G:=fun he'=>hD y hy (by rw[←aeval_eq_eval];exact hh.sites y hy _ he')
 have hcheck:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∉G:=by
  intro h'
  have hstable:GraphStable335 G T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R:=
   ⟨hh,hjet,hR,hR',hreg',hs₂,hst,h'⟩
  exact hstable.closed hι hd' hchar hr hn hn' (by omega) hl h3 he.second
   (by intro i;rwa[he.first,mul_one]) he.vertical hRk
   (fun I hI hi hgen _=>prime_second hU
    (nbe4 hI hi hgen hU' hR hR' hRk hUk) hV (hgen _ hmem hVk))
 obtain⟨hb₂,hx,_⟩:=hr.bounds
 have hnc:M.mid_check d b ι (ν Polynomial.X) n r.x∉G:=fun h'=>
  hcheck ((hpar.coupled_check hh.prime (le_refl _) hmG hsG ht (by rw[show M.differential d M.D=M.D*M.R from hM,sub_self];exact G.zero_mem) (Aster71.scalar_rate d R)
   (show M.value=(scalarMotion d R).value from h₀)
   hjet.char b ι (ν Polynomial.X) (y:=r.x) (by omega) (by omega)).mp h')
 obtain⟨L,hL,hcost,haux,hsep⟩:=Shadow.nnb6 hh.prime hh.dim_eq hR hR' hst he (by omega) hs' (by omega)
  hU hi hu hsv hs hb' hw (by omega) hV hVd hVw hU' hmem
 have hgd:affineDegree G≤180900:=by
  refine(joint_degree hh.dim_eq hU hU' hV hmem).trans ?_
  exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide:335*540≤180900)
 have hpd:=active_partial (hdeg.trans_lt (by decide:335<2130706433)) hi
 let Y₀:=T.filter (fun z=>eval (j₀ z) L≠0)
 have hy:Y₀⊆T:=filter_subset _ _
 have hj:=hjet.sub hy (le_refl 3)
 have hreg₁:=fun z hz=>hreg' z (hy hz)
 refine cap_mono ?_ (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (nbL8 (l:=l) hplain hcharge hc).2.1 (coeff_nonneg hh.dim_eq.le))
 refine hh.curves.discard (d:=2) hh.pos (by decide) le_rfl hh.prime hh.dim_eq hL
  (hcost.allowed he.pos he.horizontal he.vertical) ?_
 by_contra hex
 have hrel:=hbudget A₀ hdata hm
 obtain⟨P,hle,htrace,hstill⟩:=graph A₀ G Y₀ hdata hh.prime hh.dim_eq hsepD hrel
  (fun z hz=>hh.sites z (hy hz)) (fun z hz=>hD z (hy hz)) (fun z hz=>hm z (hy hz)) hj hnc hex
 exact Trace.nm97 hj he hι hd' hchar hr hn hn' hmax hl h3 ha (by omega) (by omega) hs' hh.prime hh.dim_eq hgd
  h₀ ht h₁ h₂ (fun z hz=>hm z (hy hz)) hM hpar hs₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
  (L:=L) (fun z hz=>(mem_filter.mp hz).2) haux hsep hcheck hle htrace hnc hstill
end Aster71
end
end
section
/- The graph argument follows espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup,
as specialized in QuinticSurface18 and ClusterPaid19. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j₀:K→ Coord→E}{G:Ideal (Poly E)}
  {B₀:Box Coord}{r:MidRate}{δ₁ g n l s v₀ b₀ w₀ b₁ w₁:ℕ}
  {U V R L:Poly E}{A₀:Pole.Driver E}
local notation "ν" => algebraMap (Polynomial k) E
/-- Pay the entire sample set on one prime surface. The graph driver,
the scalar reconstruction polynomial and the distinguished prime factor
can be chosen independently. -/
theorem JetData.nna5
  (hplain:118093*18002≤g)
  (hcharge:75521*76061*(64013+380*δ₁)+250000*21000000≤250000*g)
  (hoff:Pole.Cluster.Offer B₀ G T j₀ l s v₀ δ₁ d ((r.c+1:ℚ)/l))
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75521)(hl:l≤22000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hsv:v₀≤ s)(hs:350≤ s)(hv:165≤v₀)(hs':s≤600)
  (hprime:G.IsPrime)(hdim:dim G=2)(hz:∀z∈T,j₀ z∈zeroLocus E G)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb':b₀≤335)(hw:w₀≤145)
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤540)(hVw:WeightCap Fin.val 235 V)
  (hVm:V∈G)(hUk:ShortEq k U∨U∣R)(hVk:ShortEq k V)
  (hcur:RateCap (B₀.chart E) G T j₀ (fun _=>1) 1 ((r.c+1:ℚ)/l))
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hLaw:Law R 3 b₁ w₁)(hb₁:b₁≤335)(ha₁:w₁≤145)(hRk:ShortEq k R)
  (hdata:Pole.Data A₀ (s/2) ((v₀+1)/2))
  (h₁:(Pole.mover d A₀).Small B₀.S s)(h₂:(Pole.mover d A₀).Small B₀.T v₀)
  (hL:L∉G)(hcostL:Tariff B₀ s v₀ L 2)
  (hreg:∀z∈T,eval (j₀ z) L≠0 →
   eval (j₀ z) (pderiv 3 R)≠0∧(Pole.mover d A₀).Regular d (j₀ z)):
  Cap (load G T j₀ (fun _=>1)) 2 (((g:ℚ)/(l:ℚ)^2)*coeff (B₀.chart E) G 2):=by
 have hc:r.c+1≤118093:=by have:=hr.tight;omega
 obtain⟨hcost,_,hend⟩:=Trace.nbL8 (l:=l) hplain hcharge hc
 let C₀:=(r.c+1:ℚ)/l
 let A₁:=C₀*(18000/l)
 let M₀:=coeff (B₀.chart E) G 2
 have hm:0≤M₀:=coeff_nonneg hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 let S₀:=T.filter (fun z=>eval (j₀ z) L≠0)
 have hS:S₀⊆T:=filter_subset _ _
 refine cap_mono ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend hm)
 refine hcur.discard (d:=2) hC (by decide) le_rfl hprime hdim hL
  (hcostL.allowed he.pos he.horizontal he.vertical) ?_
 by_cases hex:Cap (load G S₀ j₀ (fun _=>1)) 2 (A₁*M₀)
 · exact cap_mono hex (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
 have hheavy:Heavy B₀ G S₀ j₀ s v₀ l C₀ 18000:=
  ⟨hprime,hdim,fun z hz'=>hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
   by simpa[A₁,M₀] using hex⟩
 exact Trace.nnc0 hplain hcharge (hoff S₀ hS hheavy) (hjet.sub hS (le_refl 3))
  he hι hd' hchar hr hn hn' hmax hl h3 ha hsv hs hv hs'
  (Pole.nc9j he (by omega) (by omega) hr hmax (by omega))
  hheavy hU hU' hi hu hb' hw hdata h₁ h₂
  (fun z hz=>(hreg z (hS hz) (mem_filter.mp hz).2).2)
  hV hVd hVw (fun z hn=>by rw[←aeval_eq_eval];exact hz z (hS hn) V hVm) hR hR'
  (fun z hz=>(hreg z (hS hz) (mem_filter.mp hz).2).1) hLaw hb₁ ha₁ hRk hUk hVk
end Aster71
end
end
section
/- Pricing for a linear relation independent of the short equation.
   Combines the 71.19 curve-transfer and graph arguments. The original
   graph geometry goes back to espitau #1015, P16Arc015 and
   P17SurfaceSquareGroup, a12a547da9757db47b87bd1545a094bec36fa519. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Blossom
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol Pole.Cluster
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{I:Ideal (Poly E)}
  {B:Box J}{r:MidRate}{δ₁ g n l s v:ℕ}
local notation "ν" => algebraMap (Polynomial k) E
theorem SurfaceRide335.pay335(h:SurfaceRide335 B I T j l s v d r)
  (hsep:Separate k I 335 145)
  (haux:∀U:Poly E,Prime U→ ∃V∈I,V∉Ideal.span {U}∧V.totalDegree≤540 ∧
   WeightCap Fin.val 235 V∧ShortEq k V)
  (hjet:JetData f ι (ν Polynomial.X) d j T 3 n)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75521)(hl:l≤22000)(h3:3∣l)
  (hsv:v≤ s)(hs:350≤ s)(hv:165≤v)(hs':s≤600)
  (cost:Affordable g δ₁):
  PayWith B I T j l s v g δ₁ d r:=by
 intro hoff
 obtain⟨P,hLaw,hP,hpd,hPk⟩:=hsep
 obtain⟨U,hU',hU,hdiv,_,hi,hu⟩:=hLaw.ncY8 h.prime hP hpd
 obtain⟨V,hV',hV,hVd,hVw,hVk⟩:=haux U hU
 obtain⟨R,hdata,h₁,h₂,hreg⟩:=h.ready
 obtain⟨L,hL,hcost,hgood⟩:=hreg P 335 145 hLaw hpd le_rfl le_rfl
 have ha:l*v≤B.a:=(Nat.mul_le_mul_left l hsv).trans h.speeds.horizontal
 exact JetData.nna5 cost.1 cost.2 hoff hjet h.speeds hι hd hchar hr hn hn'
  hmax hl h3 ha hsv hs hv hs' h.prime h.size h.sites hU hU' hi hu le_rfl le_rfl
  hV hVd hVw hV' (Or.inr hdiv) hVk h.curves hP hpd hLaw le_rfl le_rfl hPk
  hdata h₁ h₂ hL hcost hgood
theorem SurfaceRide335.cubic(h:SurfaceRide335 B I T j l 366 185 d r)
  (hsep:Separate k I 335 145)
  (haux:∀U:Poly E,Prime U→ ∃V∈I,V∉Ideal.span {U}∧V.totalDegree≤540 ∧
   WeightCap Fin.val 235 V∧ShortEq k V)
  (hjet:JetData f ι (ν Polynomial.X) d j T 3 n)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75521)(hl:l≤22000)(h3:3∣l):
  PayWith B I T j l 366 185 2364933434 100 d r:=
 h.pay335 hsep haux hjet hι hd hchar hr hn hn' hmax hl h3 Dp Dp
  Dp Dp (by constructor<;>decide)
theorem SurfaceRide335.flex(h:SurfaceRide335 B I T j l 424 187 d r)
  (hsep:Separate k I 335 145)
  (haux:∀U:Poly E,Prime U→ ∃V∈I,V∉Ideal.span {U}∧V.totalDegree≤540 ∧
   WeightCap Fin.val 235 V∧ShortEq k V)
  (hjet:JetData f ι (ν Polynomial.X) d j T 3 n)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75521)(hl:l≤22000)(h3:3∣l):
  PayWith B I T j l 424 187 2225234422 84 d r:=
 h.pay335 hsep haux hjet hι hd hchar hr hn hn' hmax hl h3 Dp Dp
  Dp Dp (by constructor<;>decide)
end Aster71.Blossom
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Integral19
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{I:Ideal (Poly E)}{ι:Type}{T:Finset ι}{j:ι→J→E}
  {M:Motion E J}{d:Derivation ℤ E E}{u:ℚ}
  {l s v S V n m k p b c:ℕ}{H Q U W:Poly E}
namespace Transfer
variable{P:Poly E}{A:ℕ→ Poly E}{δ:Derivation ℤ F F}{a b:ℕ}
/-- Simultaneous lifting applies to the generic point and every sample.
Each term clears exactly the kth power of the motion denominator. -/
def term(M:Motion E J)(d:Derivation ℤ E E)(i:ℕ):Poly E:=
 tower (M.differential d) M.R 0 (MvPolynomial.X 3) i
def bundle(M:Motion E J)(d:Derivation ℤ E E)
  (P:Poly E)(A:ℕ→ Poly E)(k:ℕ):Poly E:=
 M.D^k*P + ∑i∈range k,M.D^(k-(i+1))*term M d (i+1)*A i
theorem term_eq(ht:∀f,φ (M.differential d f)=φ M.D*δ (φ f))
  (hr:δ (φ M.D)=φ M.R)(i:ℕ):
  φ (term M d i)=φ M.D^i*δ^[i] (φ (MvPolynomial.X 3)):=by
 induction i with
 | zero=>simp[term,tower]
 | succ i ih=>
  unfold term at ih ⊢
  rw[tower,next,map_sub,map_mul,map_mul,map_natCast,ht,ih,Derivation.leibniz,
   Derivation.leibniz_pow,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,smul_eq_mul,hr,
   Nat.zero_add,Function.iterate_succ_apply']
  cases i with
  | zero=>simp
  | succ i=>
   simp only[Nat.succ_sub_one,pow_succ,Nat.cast_succ]
   ring
theorem bundle_eq(ht:∀f,φ (M.differential d f)=φ M.D*δ (φ f))
  (hr:δ (φ M.D)=φ M.R)(P:Poly E)(A:ℕ→ Poly E)(k:ℕ):
  φ (bundle M d P A k) =
   φ M.D^k*(φ P + ∑i∈range k,δ^[i+1] (φ (MvPolynomial.X 3))*φ (A i)):=by
 rw[bundle,map_add,map_mul,map_pow,map_sum,mul_add,mul_sum]
 congr 1
 refine sum_congr rfl ?_
 intro i hi
 have hi':i+1≤k:=mem_range.mp hi
 rw[map_mul,map_mul,map_pow,term_eq ht hr,←mul_assoc,←pow_add,Nat.sub_add_cancel hi',
  mul_assoc]
theorem term_cost{w:J→ℕ}(hm:M.Small w S)(d:Derivation ℤ E E)(i:ℕ):
  WeightCap w (w 3+i*S) (term M d i):=by
 induction i with
 | zero=>simpa[term,tower] using (WeightCap.var (w:=w) (A:=E) (3:J))
 | succ i ih=>
  unfold term at ih ⊢
  rw[tower,next,Nat.succ_mul,←Nat.add_assoc]
  refine(dr_cap d _ _ hm.denom hm.velocity ih).sub (ih.mul ?_)
  simpa using hm.rate.scal ((↑(0+i):E))
theorem bundle_cost{w:J→ℕ}(hm:M.Small w S)
  (hP:WeightCap w b P)(hQ:∀i<k,WeightCap w a (A i))(hw:w 3+a≤b)
  (d:Derivation ℤ E E):WeightCap w (k*S+b) (bundle M d P A k):=by
 apply((hm.denom.pow k).mul hP).add
 apply WeightCap.sum
 intro i hi
 have hi':i+1≤k:=mem_range.mp hi
 apply WeightCap.mono (((hm.denom.pow _).mul (term_cost hm d _)).mul (hQ i hi'))
 have hs:(k-(i+1))*S+(i+1)*S=k*S:=by
  rw[←Nat.add_mul,Nat.sub_add_cancel hi']
 omega
theorem send(heavy:Heavy B I T j s v l u m)(hs:Speeds B l s v)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)
  (hreg:∀z∈T,M.Regular d (j z))
  (hP:Costs P (a+1) (b+4))(hQ:∀i<k,Costs (A i) a b)
  (ha:k*S+(a+1)≤ m*s)(hb:k*V+(b+4)≤ m*v)
  (he:∀z∈T,eval (j z) P + ∑i∈range k,d^[i+1] (j z 3)*eval (j z) (A i)=0):
  bundle M d P A k∈I:=by
 refine heavy.contains (k:=m) (t:=1) ⟨?_,?_⟩ (by decide) (by simp) ?_
 · rw[hs.first] at h₁ ⊢
   exact(bundle_cost h₁ hP.1 (fun i hi=>(hQ i hi).1) (by omega) d).mono ha
 · rw[hs.second] at h₂ ⊢
   exact(bundle_cost h₂ hP.2 (fun i hi=>(hQ i hi).2) (by change 3+b≤b+4;omega) d).mono hb
 intro z hz
 rw[thick_one,aeval_eq_eval,bundle_eq (δ:=d)
  (fun f=>dr_eval d M.D M.v (j z) (hreg z hz).velocity f) (hreg z hz).rate.symm,
  eval_X,he z hz,mul_zero]
theorem read(path:Journey φ d δ M)(hy:Coordinates φ δ)
  (hk:RingHom.ker φ=I)(hD:M.D∉I)(hp:bundle M d P A k∈I):
  φ P + ∑i∈range k,δ^[i] (trajectory φ δ 4)*φ (A i)=0:=by
 rw[←hk,RingHom.mem_ker] at hp hD
 rw[bundle_eq path.tangent path.normal] at hp
 have hx (i:ℕ):δ^[i+1] (φ (MvPolynomial.X 3))=δ^[i] (trajectory φ δ 4):=by
  rw[Function.iterate_succ_apply,←trajectory.step _ _ 3,show trajectory φ δ 3=_ from hy 3]
 simp_rw [hx] at hp
 exact(mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hD)
/-- Keep the extra index of P only when it is really needed. For the
(213,95),(212,90) input, j=90 suffices whenever h>0. -/
theorem at_top{h:ℕ}
  (hh:h<k)(hlead:φ (A h)≠0)
  (hstop:∀i,h< i→i<k→φ (A i)=0)
  (he:φ P + ∑i∈range k,δ^[i] (trajectory φ δ 4)*φ (A i)=0)
  (hP:Costs P (a+1) (b+5))(hQ:∀i<k,Costs (A i) a b):
  Equation φ δ (A h) (-P) (fun i=> -A i) a (b+(1-h)) h:=by
 have h₀ (i:ℕ) (hi:i<k):=hQ i hi
 refine⟨hlead,?_,(h₀ _ hh).mono le_rfl (by omega),hP.neg.mono le_rfl (by omega),
  fun i hi=>(h₀ i (by omega)).neg.mono le_rfl (by omega)⟩
 rw[←sum_range_add_sum_Ico _ (show h+1≤k from hh),sum_eq_zero (s:=Ico (h+1) k)
  (fun i hi=>by rw[hstop i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2,mul_zero]),
  add_zero,sum_range_succ] at he
 simp only[map_neg,neg_mul,sum_neg_distrib]
 rw[mul_comm (φ (A h))]
 simp_rw [mul_comm (φ (A _))]
 linear_combination he
theorem top_index(h:∃i<k,φ (A i)≠0):
  ∃t<k,φ (A t)≠0∧ ∀i,t< i→i<k→φ (A i)=0:=by
 let S:=(range k).filter (fun i=>φ (A i)≠0)
 obtain⟨i,hi,hi'⟩:=h
 have hn:S.Nonempty:=⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hi'⟩⟩
 obtain⟨ht,ht'⟩:=mem_filter.mp (S.max'_mem hn)
 refine⟨S.max' hn,mem_range.mp ht,ht',?_⟩
 intro j hj hj'
 by_contra h'
 exact hj.not_ge (S.le_max' j (mem_filter.mpr ⟨mem_range.mpr hj',h'⟩))
/-- If the equation disappears, every individual coefficient vanishes
on the surface. A nonzero coefficient in the ambient polynomial ring
alone does not rule this out. -/
theorem alternative(heavy:Heavy B I T j s v l u m)(hs:Speeds B l s v)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)
  (hreg:∀z∈T,M.Regular d (j z))
  (hP:Costs P (a+1) (b+5))(hQ:∀i<k,Costs (A i) a b)
  (ha:k*S+(a+1)≤ m*s)(hb:k*V+(b+5)≤ m*v)
  (he:∀z∈T,eval (j z) P + ∑i∈range k,d^[i+1] (j z 3)*eval (j z) (A i)=0)
  (path:Journey φ d δ M)(hy:Coordinates φ δ)
  (hk:RingHom.ker φ=I)(hD:M.D∉I):
  (P∈I∧ ∀i<k,A i∈I) ∨
  ∃h<k,(∀i,h< i→i<k→ A i∈I) ∧
   Equation φ δ (A h) (-P) (fun i=> -A i) a (b+(1-h)) h:=by
 have hz:=send (a:=a) (b:=b+1) heavy hs h₁ h₂ hreg hP
  (fun i hi=>(hQ i hi).mono le_rfl (by omega)) ha hb he
 have hfield:=read path hy hk hD hz
 by_cases hlive:∃i<k,φ (A i)≠0
 · right
   obtain⟨h,hh,hsp,hstop⟩:=top_index hlive
   exact⟨h,hh,fun i hi hi'=>by rw[←hk,RingHom.mem_ker];exact hstop i hi hi',
    at_top hh hsp hstop hfield hP hQ⟩
 left
 push Not at hlive
 rw[sum_eq_zero (fun i hi=>by rw[hlive i (mem_range.mp hi),mul_zero]),add_zero] at hfield
 rw[←hk]
 exact⟨hfield,hlive⟩
end Transfer
end Aster71.Integral19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Integral19
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{I:Ideal (Poly E)}{ι:Type}{T:Finset ι}{j:ι→J→E}
  {M:Motion E J}{d:Derivation ℤ E E}{u:ℚ}
  {l s v S V n m k p b c:ℕ}{H Q U W:Poly E}
open Koala73.Protocol Aster71.Contact.LinearFlex19
variable{K₀:Type} [Field K₀][Algebra (Polynomial K₀) E]{P:Poly E}{A:ℕ→ Poly E}
  {δ:Derivation ℤ F F}{T₀ T₁:Finset Koala73.Protocol.K}
  {j₀:Koala73.Protocol.K→J→E}
/-- On a heavy surface, the flexible interpolation equation either
vanishes coefficient by coefficient, or gives an actual equation in
the function field. The former branch supplies a nonzero equation
in just the four base variables. -/
theorem flex_cases
  (data:LinearData K₀ E j₀ T₀ P A)(hd:NaturalDeriv K₀ d)
  (ht:T₁⊆T₀)(heavy:Heavy B I T₁ j₀ s v l u m)(hs:Speeds B l s v)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)
  (hS:6*S+213≤ m*s)(hV:6*V+95≤ m*v)
  (hreg:∀z∈T₁,M.Regular d (j₀ z))
  (path:Journey φ d δ M)(hy:Coordinates φ δ)(hk:RingHom.ker φ=I):
  (P∈I∧(∀i,A i∈I)∧ ∃H∈I,H≠0∧Costs H 213 95) ∨
  ∃h<6,(∀i,h< i→ A i∈I) ∧
   Equation φ δ (A h) (-P) (fun i=> -A i) 212 (90+(1-h)) h:=by
 have hD:M.D∉I:=
  expensive_avoids heavy.dim_eq (mul_nonneg heavy.pos (by positivity)) heavy.excess
   (fun z hz=>(hreg z hz).unit)
 have hP:=Costs.of_total data.lhs.1 data.lhs.2
 have hA (i):=Costs.of_total (data.rhs i).1 (data.rhs i).2
 have halt:=Transfer.alternative (a:=212) (b:=90) (k:=6) heavy hs h₁ h₂ hreg hP
  (fun i _=>hA i) hS hV (fun z hz=>data.hits d hd z (ht hz)) path hy hk hD
 have hstop (i) (hi:6≤ i):A i∈I:=by rw[data.stop i hi];exact I.zero_mem
 rcases halt with ⟨hp,ha⟩|⟨h,hh,hs',he⟩
 · left
   refine⟨hp,fun i=>(lt_or_ge i 6).elim (ha i) (hstop i),?_⟩
   rcases data.live with h|⟨i,hi,h⟩
   · exact⟨P,hp,h,hP⟩
   exact⟨A i,ha i hi,h,(hA i).mono (by decide) (by decide)⟩
 right
 exact⟨h,hh,fun i hi=>(lt_or_ge i 6).elim (hs' i hi) (hstop i),he⟩
/-- An input sample where any coefficient survives rules out the
coefficient-wise zero branch. -/
theorem flex_equation
  (data:LinearData K₀ E j₀ T₀ P A)(hd:NaturalDeriv K₀ d)
  (ht:T₁⊆T₀)(heavy:Heavy B I T₁ j₀ s v l u m)(hs:Speeds B l s v)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)
  (hm:20000≤ m)(hS:S≤3000)(hV:V≤3000)
  (hreg:∀z∈T₁,M.Regular d (j₀ z))
  (path:Journey φ d δ M)(hy:Coordinates φ δ)(hk:RingHom.ker φ=I)
  (live:∃z∈T₁,eval (j₀ z) P≠0∨ ∃i,eval (j₀ z) (A i)≠0):
  ∃h<6,(∀i,h< i→ A i∈I) ∧
   Equation φ δ (A h) (-P) (fun i=> -A i) 212 (90+(1-h)) h:=by
 have hS':6*S+213≤ m*s:=
  (show 6*S+213≤ m by omega).trans (Nat.le_mul_of_pos_right _ hs.ordinary)
 have hV':6*V+95≤ m*v:=
  (show 6*V+95≤ m by omega).trans (Nat.le_mul_of_pos_right _ hs.index)
 refine(flex_cases data hd ht heavy hs h₁ h₂ hS' hV' hreg path hy hk).resolve_left ?_
 rintro ⟨hp,ha,_⟩
 obtain⟨z,hz,hz'⟩:=live
 have hzero (f:Poly E) (hf:f∈I):eval (j₀ z) f=0:=by
  rw[←aeval_eq_eval];exact heavy.sites z hz f hf
 rcases hz' with h|⟨i,h⟩
 · exact h (hzero _ hp)
 exact h (hzero _ (ha i))
end Aster71.Integral19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Blossom
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol Koala73.Loom Integral19 Contact
open Aster71.Pole.Cluster
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Infinite E][Field F][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:Poly E →+* F}{M:Motion E J}{δ:Derivation ℤ F F}
  {d:Derivation ℤ E E}{T T₀:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{p:MidRate}{s v l f r a:ℕ}{R:Poly E}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
variable{P:Polynomial (Poly E)}{Z₀ H:Poly E}{A:ℕ→ Poly E}
 {S V m n w t:ℕ}{u:ℚ}
namespace Triple
/-- For q≥4 the missing leading coefficient is a law of cost (180,78).
It gives a chart at (358,153), independently paid by the second packet. -/
theorem missing(h:Triple k d T j P)(site:Site φ M d δ)
  (hd:NaturalDeriv k d)(hk:RingHom.ker φ=G)
  (rules:Rules k G T j d p)(batch:Harvest k G T j d)
  (hs:Speeds B l 272 117)(hq:4≤P.natDegree)
  (ha:φ (P.coeff P.natDegree)=0):
  Bound B G T j l 5820000000:=by
 have he:=h.shut site hd hk ha (n:=180) (w:=78) (by omega) (by omega)
  Dp Dp
 obtain⟨D,hD,h₁,h₂⟩:=exact_box (s:=358) (v:=153) Dp Dp
  Dp Dp
 have hr:=rules.law hD (by unfold Affordable;decide+kernel:Affordable 2915827010 121)
  he (by unfold Pole.Cluster.Fits;decide)
 exact Bound.scale (second rules batch hD.speeds Dp Dp
  (by decide+kernel) hr) rules.dimension hs hD.speeds h₁ h₂ (by decide+kernel)
/-- With a live leading coefficient the third packet needs no fallback.
In particular, the vertical charge in this chart omits the cost of
transferring the full second chart. -/
theorem direct(h:Triple k d T j P)
  (hk:RingHom.ker φ=G)(rules:Rules k G T j d p)
  (hs:Speeds B l 272 117)(ha:φ (P.coeff P.natDegree)≠0)
  (pay:∀(D:Box J),Admissible D 120 424 187 →
   PayWith D G T j 120 424 187 2225234422 84 d p):
  Bound B G T j l 5820000000:=by
 have hx:∃i,P.coeff i∉G:=by
  refine⟨P.natDegree,?_⟩
  rw[←hk]
  exact fun hz=>ha (RingHom.mem_ker.mp hz)
 obtain⟨D,hD,h₁,h₂⟩:=exact_box (s:=424) (v:=187) Dp Dp
  Dp Dp
 have hr:=pay D hD
 exact Bound.scale (hr (Offer.live h.origin hD.speeds le_rfl le_rfl
  Dp le_rfl Dp Dp hx))
  rules.dimension hs hD.speeds h₁ h₂ (by decide+kernel)
theorem narrow_charge:Affordable 2364933434 100:=by unfold Affordable;decide+kernel
end Triple
end Aster71.Blossom
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Blossom
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol Koala73.Loom Integral19 Contact
open Aster71.Pole.Cluster
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Infinite E][Field F][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:Poly E →+* F}{M:Motion E J}{δ:Derivation ℤ F F}
  {d:Derivation ℤ E E}{T T₀:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{p:MidRate}{s v l f r a:ℕ}{R:Poly E}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
variable{P:Polynomial (Poly E)}{Z₀ H:Poly E}{A:ℕ→ Poly E}
 {S V m n w t:ℕ}{u:ℚ}
namespace Triple
open Polynomial
/-- Specializing at a nonvanishing cubic leading coefficient, the second
W derivative is a linear equation for the fourth jet. -/
theorem cubic_driver(h:Triple k d T j P)(site:Site φ M d δ)
  (hy:Coordinates φ δ)(hq:P.natDegree≤3)
  (ha:φ (P.coeff P.natDegree)≠0)
  (hroot:(Polynomial.X-Polynomial.C (trajectory φ δ 4))^3∣P.map φ):
  ∃D:Pole.Driver E,DriverAt φ d δ 366 185 D:=by
 letI:CharP F 2130706433:=field_char Dp φ
 obtain⟨hm,hdeg,_⟩:=h.specialize ha
 have he:(P.map φ).natDegree=3:=by
  have hq':=natDegree_le_of_dvd hroot hm
  rw[natDegree_pow,natDegree_X_sub_C,mul_one] at hq'
  omega
 let Q:=derivative^[2] P
 have hd:Bidegree Q 182 86:=h.origin.degree.partial_cost 2
 have hmain:φ (Q.coeff 1)≠0:=by
  rw[←Polynomial.coeff_map]
  unfold Q
  rw[←iterate_derivative_map,coeff_iterate_derivative,nsmul_eq_mul]
  apply mul_ne_zero
  · exact(CharP.cast_eq_zero_iff F 2130706433 _).not.mpr
     (Nat.not_dvd_of_pos_of_lt Dp Dp)
  rw[show 1+2=(P.map φ).natDegree by omega,coeff_natDegree,leadingCoeff_ne_zero]
  exact hm
 have hu:(Q.map φ).natDegree≤1:=by
  unfold Q
  rw[←iterate_derivative_map]
  exact(natDegree_iterate_derivative _ _).trans (by omega)
 let z:=trajectory φ δ 4
 have hv:Polynomial.X-Polynomial.C z∣Q.map φ:=by
  unfold Q
  rw[←iterate_derivative_map,Function.iterate_succ_apply',Function.iterate_succ_apply',
   Function.iterate_zero_apply]
  have h₁:=pow_sub_one_dvd_derivative_of_pow_dvd hroot
  have h₂:=pow_sub_one_dvd_derivative_of_pow_dvd h₁
  simpa only[show 3-1-1=1 by decide,pow_one] using h₂
 have hx:(Q.map φ).eval z=0:=dvd_iff_isRoot.mp hv
 rw[eval_eq_sum_range' (show(Q.map φ).natDegree<2 by omega)] at hx
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Polynomial.coeff_map,
  pow_zero,mul_one,pow_one] at hx
 have h₁:Costs (Q.coeff 1) 181 82:=(hd.at_top hmain).2.2
 have h₂:Costs (-Q.coeff 0) 182 86:=(hd.cost hmain 0 Dp).neg
 have hq':φ (Q.coeff 1)*z=φ (-Q.coeff 0):=by
  rw[map_neg]
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hx)
 exact⟨_,site.direct hy hmain hq' h₁ h₂ Dp Dp Dp Dp⟩
end Triple
end Aster71.Blossom
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Blossom
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol Koala73.Loom Integral19 Contact
open Aster71.Pole.Cluster
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Infinite E][Field F][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:Poly E →+* F}{M:Motion E J}{δ:Derivation ℤ F F}
  {d:Derivation ℤ E E}{T T₀:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{p:MidRate}{s v l f r a:ℕ}{R:Poly E}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
variable{P:Polynomial (Poly E)}{Z₀ H:Poly E}{A:ℕ→ Poly E}
 {S V m n w t:ℕ}{u:ℚ}
namespace Triple
/-- This is the second global chart, selected whenever q≤3, including
the constant and purely linear cases.  The ordinary equation is needed
only when its leading coefficient vanishes at the generic point. -/
theorem lower(h:Triple k d T j P)(site:Site φ M d δ)
  (hd:NaturalDeriv k d)(hy:Coordinates φ δ)(hk:RingHom.ker φ=G)
  (rules:Rules k G T j d p)(batch:Harvest k G T j d)
  (hs:Speeds B l 366 185)(hl:l≤22000)(h3:3∣l)(hq:P.natDegree≤3)
  {T':Finset K}(ht:T'⊆T)(heavy:Heavy B G T' j 366 185 l u m)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)
  (hS:184+23*S≤ m*366)(hV:94+23*V≤ m*185)
  (hreg:∀z∈T',M.Regular d (j z))(path:Journey φ d δ M)
  (hdriver:∀R:Pole.Driver E,DriverAt φ d δ 366 185 R →
   PayWith B G T j l 366 185 2364933434 100 d p):
  Bound B G T j l 2364933434:=by
 apply narrow rules batch hs
 by_cases ha:φ (P.coeff P.natDegree)=0
 · have he:=h.shut site hd hk ha (n:=184) (w:=94)
    (Nat.sub_le _ _) (Nat.sub_le _ _) (by decide) (by decide)
   have hb:Admissible B l 366 185:=⟨hs,hl,h3,by decide,by decide,by decide,by decide⟩
   exact rules.law hb narrow_charge he (by unfold Pole.Cluster.Fits;decide)
 obtain⟨D,hD⟩:=h.cubic_driver site hy hq ha
  (h.root ht heavy hs h₁ h₂ hS hV hreg path hy hk)
 exact hdriver D hD
end Triple
end Aster71.Blossom
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Blossom
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol Koala73.Loom Integral19 Contact
open Aster71.Pole.Cluster
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Infinite E][Field F][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:Poly E →+* F}{M:Motion E J}{δ:Derivation ℤ F F}
  {d:Derivation ℤ E E}{T T₀:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{p:MidRate}{s v l f r a:ℕ}{R:Poly E}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
variable{P:Polynomial (Poly E)}{Z₀ H:Poly E}{A:ℕ→ Poly E}
 {S V m n w t:ℕ}{u:ℚ}
namespace Triple
/-- The order-zero equation or a completely vanishing pencil both
give drivers in the same chart.  A positive order is handed to the
valuation proof using the fixed cubic-multiplicity relation. -/
theorem large(h:Triple k d T j P)(site:Site φ M d δ)
  (hd:NaturalDeriv k d)(hy:Coordinates φ δ)(hk:RingHom.ker φ=G)
  (rules:Rules k G T j d p)(batch:Harvest k G T j d)
  (hs:Speeds B l 272 117)(hq:4≤P.natDegree)
  {T':Finset K}(ht:T'⊆T)(heavy:Heavy B G T' j 272 117 l u m)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)
  (hS:184+23*S≤ m*272)(hV:94+23*V≤ m*117)
  (hreg:∀z∈T',M.Regular d (j z))(path:Journey φ d δ M)
  (hflex:(Z₀∈G∧(∀i,A i∈G)∧ ∃H∈G,H≠0∧Costs H 213 95) ∨
   ∃t<6,(∀i,t< i→ A i∈G) ∧
    Equation φ δ (A t) (-Z₀) (fun i=> -A i) 212 (90+(1-t)) t)
  (hdriver:∀R:Pole.Driver E,DriverAt φ d δ 424 187 R →
   ∀D:Box J,Admissible D 120 424 187 →
    PayWith D G T j 120 424 187 2225234422 84 d p)
  (hw:∀t,0<t→t<6 →
   Equation φ δ (A t) (-Z₀) (fun i=> -A i) 212 90 t →
   Bidegree P 184 94→4≤P.natDegree→ P.natDegree≤23 →
   φ (P.coeff P.natDegree)≠0→ P.map φ≠0 →
   (P.map φ).natDegree=P.natDegree →
   (Polynomial.X-Polynomial.C (trajectory φ δ 4))^3∣P.map φ →
   Bound B G T j l 5820000000):
  Bound B G T j l 5820000000:=by
 by_cases ha:φ (P.coeff P.natDegree)=0
 · exact h.missing site hd hk rules batch hs hq ha
 rcases hflex with ⟨_,_,U,hu,hu',hc⟩|⟨t,ht',_,he⟩
 · rw[←hk] at hu
   obtain⟨Q,_,_,_,hq⟩:=site.freeDriver hu' (RingHom.mem_ker.mp hu) hc
    Dp Dp (s:=424) (v:=187) Dp Dp
    Dp Dp
   exact h.direct hk rules hs ha (hdriver _ hq)
 by_cases hz:t=0
 · subst t
   have heq:φ (A 0)*trajectory φ δ 4=φ (-Z₀):=by
    simpa only[Function.iterate_zero_apply,range_zero,sum_empty,add_zero] using he.ode
   exact h.direct hk rules hs ha (hdriver _ (site.direct hy he.lead heq
    he.g he.source Dp Dp Dp Dp))
 have ht₀:0<t:=by omega
 rw[show 90+(1-t)=90 by omega] at he
 obtain⟨hm,hd',hl⟩:=h.specialize ha
 exact hw t ht₀ ht' he h.origin.degree hq hl ha hm hd'
  (h.root ht heavy hs h₁ h₂ hS hV hreg path hy hk)
end Triple
end Aster71.Blossom
end
end
section
/- Use the original samples and the original orbit on any of the large
   charts. Only the separating equation needs to be short. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Blossom
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol ProximityPrize.Benchmark
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F][CharP E 2130706433]
  {φ:Poly E →+* F}{M:Motion E J}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {R:Pole.Driver E}{s v n l:ℕ}{B:Box J}
  {I:Ideal (Poly E)}{T:Finset K}{f:Family}{ι:K →+* E}{u:E}
  {j:K→J→E}{basis:f.MidBasis}{r:MidRate}
theorem DriverAt.nd8M(h:DriverAt φ d δ s v R)(g:Site φ M d δ)
  (hk:RingHom.ker φ=I)(hz:∀z∈T,j z∈zeroLocus E I)
  (hreg:∀z∈T,M.Regular d (j z))
  (hj:JetData f ι u d j T 3 n)(hc:Speeds B l s v)
  (hs:350≤ s)(hs':s≤600)(hv:165≤v)
  (hr:r.Valid basis.d)(hn:2*r.beta≤n)(hl:l≤r.c):
  SurfaceRide335 B I T j l s v d r:=by
 subst I
 refine⟨hc,RingHom.ker_isPrime φ,g.size,hz,
  h.curves g.orbit rfl hz hreg hj hc hs' hr hn hl,R,h.data,?_,?_,?_⟩
 · rw[hc.first];exact h.first
 · rw[hc.second];exact h.second
 intro P a w hu hp ha hw
 obtain⟨L,hL,hL',hgood⟩:=h.filter g.orbit hc hu
  (fun he=>hp (RingHom.mem_ker.mpr he)) (by omega) (by omega)
 refine⟨L,fun he=>hL (RingHom.mem_ker.mp he),hL',fun z h'=> ?_⟩
 refine hgood (j z) ?_ (hreg z h')
 intro Q hQ
 rw[←aeval_eq_eval]
 exact hz z h' Q hQ
end Aster71.Blossom
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard
open Integral19 MvPolynomial Finset Koala73.Geometry Koala73.Protocol Pole.Cluster
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:MidRate}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:Motion E J}
local notation "ν" => algebraMap (Polynomial k) E
open Koala73.Loom Blossom Contact Contact.LinearFlex19
variable{T₀:Finset K}{P:Polynomial (Poly E)}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
structure Data(k:Type) [Field k] [Algebra (Polynomial k) E] (d:Derivation ℤ E E)
  (j:K→J→E)(T:Finset K)(P:Polynomial (Poly E)):Prop where
 one:∃R:Polynomial (Form k),R≠0∧ordinary R≤97∧index R≤50 ∧
   vertical R≤72*178286∧Origin d T j (R.map (MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E))) 97 50 1
 two:∃R:Polynomial (Form k),R≠0∧ordinary R≤141∧index R≤74 ∧
   vertical R≤105*178286-46108∧Origin d T j (R.map (MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E))) 141 74 2
 triple:Triple k d T j P
 linear:∃L A,LinearData k E j T L A
structure Ready(k:Type) [Field k] [Algebra (Polynomial k) E] (d:Derivation ℤ E E)
  (j:K→J→E)(T:Finset K)(G:Ideal (Poly E))(R:Poly E)
  (φ:Poly E →+* F)(δ:Derivation ℤ F F):Prop where
 kernel:RingHom.ker φ=G
 site:Site φ (scalarMotion d R) d δ
 law:Law R 3 335 145
 vanish:R∈G
 sep:pderiv 3 R∉G
 short:ShortEq k R
 aux:Aux k G
 reg:∀z∈T,(scalarMotion d R).Regular d (j z)
theorem Ready.tan(h:Ready k d j T G R φ δ):
  Tangent ((scalarMotion d R).differential d) G:=by
 rw[←h.kernel]
 intro q hq
 apply RingHom.mem_ker.mpr
 rw[h.site.orbit.coeff,RingHom.mem_ker.mp hq,map_zero,mul_zero]
theorem Ready.coord(h:Ready k d j T G R φ δ):Coordinates φ δ:=by
 apply coordinates_of_velocity h.site.orbit
 intro i hi
 rw[h.site.velocity i hi,map_mul]
theorem Ready.path(h:Ready k d j T G R φ δ):Journey φ d δ (scalarMotion d R):=
 of_orbit h.site.orbit rfl
theorem Context.lowChart(c:Context b κ₀ ι d j T n r)(hn:2*r.beta≤n)
  (g:Ready k d j T G R φ δ)(data:Data k d j T₀ P)(sub:T⊆T₀)
  (he:Speeds B 120 366 185)(hq:P.natDegree≤3)
  (hh:Heavy B G T j 366 185 120 (354069/(120:ℚ)) 6000):
  Bound B G T j 120 2364933434:=by
 have h₁:(scalarMotion d R).Small B.S 668:=by
  rw[he.first];exact g.law.first Dp Dp
 have h₂:(scalarMotion d R).Small B.T 285:=by
  rw[he.second];exact g.law.second Dp
 have ht:=data.triple.restrict sub
 have rules:=c.jets.ncp4 c.lift c.natDeriv c.char c.valid c.length c.top c.max
  hh.prime hh.dim_eq hh.sites g.aux
 have batch:=ht.harvest g.site c.natDeriv g.kernel sub data.one data.two
 refine ht.lower g.site c.natDeriv g.coord g.kernel rules batch he Dp Dp hq
  (Subset.refl T) hh h₁ h₂ Dp Dp g.reg g.path ?_
 intro D hd
 have hlo:=c.valid.bounds.2.2.2.1
 exact(hd.nd8M g.site g.kernel hh.sites g.reg c.jets he Dp Dp
  Dp c.valid hn (by omega)).cubic ⟨R,g.law,g.vanish,g.sep,g.short⟩ g.aux
  c.jets c.lift c.natDeriv c.char c.valid c.length c.top c.max Dp Dp
theorem Context.highChart(c:Context b κ₀ ι d j T n r)(hn:2*r.beta≤n)
  (g:Ready k d j T G R φ δ)(data:Data k d j T₀ P)(sub:T⊆T₀)
  (he:Speeds B 120 272 117)(hq:4≤P.natDegree)
  (hh:Heavy B G T j 272 117 120 (354069/(120:ℚ)) 16000):
  Bound B G T j 120 5820000000:=by
 have h₁:(scalarMotion d R).Small B.S 668:=by
  rw[he.first];exact g.law.first Dp Dp
 have h₂:(scalarMotion d R).Small B.T 285:=by
  rw[he.second];exact g.law.second Dp
 have ht:=data.triple.restrict sub
 have rules:=c.jets.ncp4 c.lift c.natDeriv c.char c.valid c.length c.top c.max
  hh.prime hh.dim_eq hh.sites g.aux
 have batch:=ht.harvest g.site c.natDeriv g.kernel sub data.one data.two
 obtain⟨L,A,hdata⟩:=data.linear
 have hx:=flex_cases hdata c.natDeriv sub hh he h₁ h₂ Dp Dp
  g.reg g.path g.coord g.kernel
 refine ht.large g.site c.natDeriv g.coord g.kernel rules batch he hq
  (Subset.refl T) hh h₁ h₂ Dp Dp g.reg g.path hx ?_ ?_
 · intro D hd B' hB
   have hlo:=c.valid.bounds.2.2.2.1
   exact(hd.nd8M g.site g.kernel hh.sites g.reg c.jets hB.speeds Dp Dp
    Dp c.valid hn (by omega)).flex ⟨R,g.law,g.vanish,g.sep,g.short⟩ g.aux
    c.jets c.lift c.natDeriv c.char c.valid c.length c.top c.max Dp Dp
 intro t _ ht' ode hdeg hq hn' ha hp hj hr
 obtain⟨Z₀,hz,hc,pay⟩:=unit he T j g.coord g.path ode ht' hdeg hq hn' ha hp hj hr
 exact c.settle he hh g.aux g.law g.vanish g.sep g.short g.tan g.reg g.kernel g.path hz hc pay
end Aster71.Orchard
end
end
end

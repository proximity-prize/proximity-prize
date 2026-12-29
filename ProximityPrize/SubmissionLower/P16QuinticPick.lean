import ProximityPrize.SubmissionLower.P16QuinticCount
import ProximityPrize.SubmissionLower.P16QuinticRow0
import ProximityPrize.SubmissionLower.P16QuinticRow2
import ProximityPrize.SubmissionLower.P16QuinticRow3
import ProximityPrize.SubmissionLower.P16QuinticRow4
import ProximityPrize.SubmissionLower.P16QuinticRow5
import ProximityPrize.SubmissionLower.P16FourthRightSum

set_option linter.all false
set_option Elab.async false

section UnitQuinticPick
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed.Quintic
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


abbrev tranche (k : Type) [Field k] (i : ℕ) :=
  Bevel.stock k (deg i) (wt i) (third i) (lastTwo i) (cap i) 132102 (ceiling i)

abbrev Inputs (k : Type) [Field k] := ∀ i : Fin 6, ↥(tranche k i)

theorem surplus :
    (∑ i ∈ range 6,size i) = 262144*(∑ i ∈ range 6,total i) + 7794613500 := by
  simp only [sum_range_succ,sum_range_zero,layer0.1,layer1.1,layer2.1,layer3.1,layer4.1,
    layer5.1,layer0.2,layer1.2,layer2.2,layer3.2,layer4.2,layer5.2]
  decide

theorem dimension (k : Type) [Field k] :
    finrank k (Inputs k) = ∑ i ∈ range 6,size i := by
  letI : ∀ i : Fin 6,Module.Free k ↥(tranche k i) := fun i => Module.Free.of_divisionRing k ↥(tranche k i)
  letI : ∀ i : Fin 6,Module.Finite k ↥(tranche k i) := fun _ => inferInstance
  unfold Inputs
  rw [Module.finrank_pi_fintype,←Fin.sum_univ_eq_sum_range size]
  exact sum_congr rfl fun i _ => Bevel.stock_dim ..

def send (α β : k) : Inputs k →ₗ[k] Output α :=
  ∑ i : Fin 6, (descend α i 0).comp ((channel α β (level 0)).comp
      ((tranche k i).subtype.comp (LinearMap.proj i)))

theorem send_val (α β : k) (v : Inputs k) (y : Form k) :
    send α β v y = project α 102 (∑ i : Fin 6,
      (xx 3+lineX α*y)^i.val*tube α β (v i).val) := by
  rw [send,LinearMap.sum_apply,Finset.sum_apply,map_sum]
  refine sum_congr rfl fun i _ => ?_
  change liftJet α i 0 (tube α β (v i).val) y = _
  rw [liftJet_val,pow_zero,one_mul,Nat.sub_zero]

theorem sent (α β : k) :
    (⊤ : Submodule k (Inputs k)).map (send α β) ≤ pool α := by
  rintro _ ⟨v,_,rfl⟩
  rw [send,LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  exact cover α i 0 i.isLt (Nat.zero_le _)
    (Bevel.area_le α β _ _ _ _ _ _ ⟨(v i).val,Bevel.stock_le (v i).property,rfl⟩)

theorem sent_bound (α β : k) :
    finrank k ↥((⊤ : Submodule k (Inputs k)).map (send α β)) ≤ ∑ i ∈ range 6,total i :=
  (Submodule.finrank_mono (sent α β)).trans (pool_bound _)

theorem interpolate {ι : Type} [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ V : Fin 6 → Form k, (∀ i : Fin 6,V i ∈ tranche k i) ∧ (∃ i,V i ≠ 0) ∧
      ∀ a (y : Form k), lineX (pin a)^102 ∣ ∑ i : Fin 6,
        (xx 3+lineX (pin a)*y)^i.val * tube (pin a) (msg a) (V i) := by
  by_contra he
  have hk (v : Inputs k) (_ : v ∈ (⊤ : Submodule k (Inputs k)))
      (hv : ∀ a,send (pin a) (msg a) v = 0) : v ∈ (⊥ : Submodule k (Inputs k)) := by
    refine (Submodule.mem_bot k).mpr ?_
    by_contra h₀
    apply he
    refine ⟨fun i => (v i).val,fun i => (v i).property,?_,?_⟩
    · by_contra! h
      exact h₀ (funext fun i => Subtype.ext (h i))
    intro a y
    have H := congrFun (hv a) y
    rwa [send_val,Pi.zero_apply,project_zero] at H
  let : ∀ a : ι, Module k (Output (pin a)) := fun a => inferInstanceAs (Module k (Output (pin a)))
  have H := simultaneous (k:=k) (M:=Inputs k) (V:=⊤) (W:=⊥) (I:=ι)
    (P:=fun a => Output (pin a)) (fun a => send (pin a) (msg a)) hk
  rw [finrank_bot,Nat.add_zero,finrank_top,dimension,surplus] at H
  have ht := H.trans (sum_le_sum (fun a _ => sent_bound (pin a) (msg a)))
  rw [sum_const,card_univ,hn,smul_eq_mul] at ht
  omega

end Pine71.Contact.JointSeed.Quintic
end
end UnitQuinticPick

section UnitQuinticProof
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed.Quintic
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open ProximityPrize.Benchmark Koala73.Protocol Fourth
variable {fam : Family} {ρ : K →+* k} {z : K}
variable {P : Polynomial k} {V : Fin 6 → Form k}
variable [CharP k 2130706433]

def evaluate (P : Polynomial k) (V : Fin 6 → Form k) :=
  ∑ i : Fin 6, (-Fourth.last P)^i.val * 24^(5-i.val) * eval (state P) (V i)

theorem read_five (hp : P.eval α = β)
    (hF : ∀ y : Form k, lineX α^102 ∣ ∑ i : Fin 6,
       (xx 3+lineX α*y)^i.val*tube α β (V i)) :
    localX α^102 ∣ evaluate P V := by
  subst β
  obtain ⟨y,h₁,h₂,h₃,h₄⟩ :=
    (state_moves α P).output (six_unit (RingHom.id (Polynomial k)))
  have ht (U : Form k) : eval y (tube α (P.eval α) U) = eval (state P) U := by
    induction U using MvPolynomial.induction_on with
    | C p => rw [tube_C,eval_C,eval_C]
    | add U V h k => rw [map_add,map_add,map_add,h,k]
    | mul_X U i ih =>
      rw [map_mul,map_mul,map_mul,ih,tube_X,eval_X]
      congr 1
      fin_cases i <;> simp [lead,lineX,eval_C,eval_X,h₁,h₂,h₃,h₄]
  have h := higher α P
  rw [defect,h₁,h₂,h₃,h₄,show localX α^5=localX α^4*localX α by ring] at h
  have he : localX α ∣ 24*y 3 + Fourth.last P := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero 4 (show localX α ≠ 0 from Polynomial.X_sub_C_ne_zero α))).mp
    convert h using 1
    ring
  obtain ⟨z,hz⟩ := he
  let w := Polynomial.C (24:k)⁻¹
  have hn : (24:k) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using (CharP.cast_eq_zero_iff k 2130706433 24).not.mpr (by decide)
  have hw : 24*w=1 := by
    rw [show w = Polynomial.C (24:k)⁻¹ by rfl,←map_ofNat (Polynomial.C (R:=k)),←map_mul,
      mul_inv_cancel₀ hn,map_one]
  let r := -(w*z)
  have hs : -(Fourth.last P) = 24 * (y 3 + localX α*r) := by
    change -Fourth.last P = 24 * (y 3 + localX α * -(w*z))
    calc
      _ = 24*y 3 - localX α*z := by rw [←hz];ring
      _ = 24*y 3 - localX α*(24*w)*z := by rw [hw,mul_one]
      _ = _ := by ring
  have hy := map_dvd (eval y) (hF (cc r))
  rw [map_pow,lineX,eval_C,map_sum] at hy
  convert dvd_mul_of_dvd_right hy ((24:Polynomial k)^5) using 1
  unfold evaluate
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hs,map_mul,map_pow,map_add,eval_X,map_mul,eval_C,eval_C,ht,mul_pow]
  conv_rhs => lhs;rw [show 5=i.val+(5-i.val) by omega,pow_add]
  ring

theorem vanishing (ρ : K →+* k) (fam : Family) (fit : Fits fam 132102)
    (hV : ∀ i : Fin 6,altitude 132102 (V i) < ceiling i)
    (h : ∀ a (y : Form k), lineX (grid ρ a)^102 ∣ ∑ i : Fin 6,
        (xx 3+lineX (grid ρ a)*y)^i.val * tube (grid ρ a) (word ρ fam a) (V i))
    {z : K} (hz : z ∈ fam.labels) : evaluate ((fam.g z).map ρ) V = 0 := by
  let P := (fam.g z).map ρ
  have hd : P.natDegree ≤ 132102 := (Polynomial.natDegree_map_le ..).trans (fit z hz)
  have he : (-(Fourth.last P)).natDegree ≤ 132102 := by
    rw [Polynomial.natDegree_neg]
    exact (Polynomial.natDegree_derivative_le ..).trans ((Nat.sub_le ..).trans (state_deg hd 3))
  by_contra ht
  obtain ⟨s,hs,hq⟩ := chosen ρ fam hz
  have hb := roots_bound (J:=s) (μ:=fun _ => 102) (grid_inj ρ) ht
    (fun i hi => read_five (hq i hi) (h i))
  rw [sum_const,hs,smul_eq_mul] at hb
  have ha : (evaluate P V).natDegree ≤ 102*178315-1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    have h₀ : (24:Polynomial k).natDegree ≤ 0 := by
      rw [←map_ofNat (Polynomial.C (R:=k)),Polynomial.natDegree_C]
    refine Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (Polynomial.natDegree_pow_le_of_le i.val he)
        (Polynomial.natDegree_pow_le_of_le (5-i.val) h₀))) (read_degree hd (V i))).trans ?_)
    have hi := hV i
    unfold ceiling at hi
    omega
  exact absurd (hb.trans ha) (by decide)

structure Result (ρ : K →+* k) (fam : Family) (V : Fin 6 → Form k) : Prop where
  live : ∃ i,V i ≠ 0
  bounds : ∀ i : Fin 6, (V i).totalDegree ≤ deg i ∧ Raw.index (V i) ≤ wt i
  heights : ∀ i : Fin 6, altitude 132102 (V i) < ceiling i
  hits : ∀ z ∈ fam.labels, evaluate ((fam.g z).map ρ) V = 0

theorem exists_equation (ρ : K →+* k) (fam : Family) (fit : Fits fam 132102) :
    ∃ V, Result ρ fam V := by
  obtain ⟨V,hV,ne,hit⟩ := interpolate (grid ρ) (word ρ fam) IRSProfile.card_index
  have hc (i : Fin 6) : 0 < ceiling i := by unfold ceiling;omega
  have hv (i : Fin 6) := (Bevel.stock_iff (hc i)).mp (hV i)
  have heights (i : Fin 6) := (hv i).2
  refine ⟨V,ne,?_,heights,fun _ hz => vanishing ρ fam fit heights hit hz⟩
  intro i
  refine full_box.mp (mem_box.mpr fun x hx => ?_)
  obtain ⟨ha,hw,hd,_⟩ := Bevel.tile.mp (Bevel.member.mp (hv i).1 x hx)
  refine entry.mpr ⟨ha,hw,hd.trans ?_⟩
  unfold third wt
  omega

end Pine71.Contact.JointSeed.Quintic
end
end UnitQuinticProof

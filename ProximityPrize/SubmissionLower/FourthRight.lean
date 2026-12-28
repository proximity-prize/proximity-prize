-- Direct-primitive pure-Nat fused kernel evaluators over iwantaname21's 71.12
-- submission be9d010b (commit 31573dfd5); all definitions and theorems preserved.
import ProximityPrize.SubmissionLower.JointRamp
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

/-- Retain the exponents with n + b + c + d ≤ 228. Decreasing the first
exponent preserves this inequality, as required by translation. -/
def topCap (n : ℕ) := 228-n

theorem top_anti : Antitone topCap := by
  intro i j hij
  unfold topCap
  omega

def offset (n : ℕ) := if n ≤ 152 then 0 else n-topCap n

def headroom (n g : ℕ) : Prop := n ≤ 152 ∨ g ≤ topCap n
instance : Decidable (headroom n m) := by unfold headroom; infer_instance

def tiles := (entries 182 76 21).filter
  (fun x => x 2 + x 3 ≤ 33 ∧ headroom x.degree (x 1+x 2+x 3))

theorem tile : x ∈ tiles ↔ x.degree ≤ 182 ∧ ord x ≤ 76 ∧
    x 3 ≤ 21 ∧ x 2 + x 3 ≤ 33 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,mem_filter,entry]
  tauto

def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  Tickets.Joint.fee 76 21 33 (m-i) (x 0-i) (x 1) (x 2) (x 3)

def bill (m : ℕ) := ∑ x ∈ tiles,charge m x
def keys (m : ℕ) := tiles.sigma (fun x => range (charge m x))
theorem keys_card (m : ℕ) : (keys m).card = bill m := by
  simp [keys,card_sigma,bill]

def targets (α : k) (m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(keys m) => col α m j.val.1 j.val.2)

instance finite_targets : Module.Finite k (targets α m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem targets_bound (α : k) (m : ℕ) :
    finrank k (targets α m) ≤ bill m := by
  rw [targets,←keys_card,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem key_mem (hx : x ∈ tiles) (hi : i < charge m x) (α : k) :
    col α m x i ∈ targets α m :=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 182) (hw : b+2*c+3*d ≤ 76)
    (hd : d ≤ 21) (hc : c+d ≤ 33) (htop : headroom (a+b+c+d) (b+c+d)) : project α m ((unitJet α).raw h a b c d) ∈ targets α m := by

  let q := a+b+c+d
  let i := offset q
  have hi : i ≤ a := by
    unfold i offset q
    unfold headroom at htop
    split <;> omega
  let J := unitJet α
  let U := (targets α m).comap (project α m)
  let V := U.comap ((homogeneousComponent q).restrictScalars k)
  let coveredSubspace := V.comap (LinearMap.mulLeft k (J.u^i))
  have raw (h a b c d : ℕ) : J.u^i * J.raw h a b c d = J.raw h (i+a) b c d := by
    simp only [Jet.raw,pow_add]
    ring
  have hz : ∀ v, J.t^(m-i) ∣ v → v ∈ coveredSubspace := by
    intro v hv
    change project α m (homogeneousComponent q (J.u^i * v)) ∈ targets α m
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
  have hs : ∀ h a b c d,b+2*c+3*d ≤ 76 → d ≤ 21 → c+d ≤ 33 →
      h < Tickets.Joint.fee 76 21 33 (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hc hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : headroom (i+a+b+c+d) (b+c+d) := by
          have : q ≤ 152 ∨ i = q-topCap q := by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq : q ≤ 182 := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ 182 by omega,hw,hd,hc,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.Joint.fee 76 21 33 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
      rw [heq,show offset q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.Joint.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 182) (hw : b+2*c+3*d ≤ 76)
    (hd : d ≤ 21) (hc : c+d ≤ 33) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d) ∈ targets α m := by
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

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ 182) (hw : b+2*c+3*d ≤ 76)
    (hd : d ≤ 21) (hc : c+d ≤ 33) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ 182) hw hd hc
    (by
      rcases htop with hl|hg
      · exact Or.inl (by omega)
      exact Or.inr (hg.trans (top_anti (by omega))))
    (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at ht
  convert ht using 2
  ring

theorem mono_tile (α β : k) (m : ℕ) (hx : x ∈ tiles) (P : Polynomial k) :
    channel α β m (monomial x P) ∈ targets α m := by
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

variable {ι : Type} {pin msg : ι → k}
def collect (k : Type) [Field k] (d n : ℕ) :=
  seriesSpace k tiles (fun x => n-d*x.degree)

def heightSum (d n : ℕ) := ∑ x ∈ tiles,(n-d*x.degree)
instance collect_finite : Module.Finite k (collect k d n) := space_finite

theorem collect_physical : collect k d n ≤ physical k 182 76 21 d n := by
  intro F hF
  apply series_mem.mpr
  intro x hx
  obtain ⟨ha,hb⟩ := series_mem.mp hF x hx
  exact ⟨(mem_filter.mp ha).1,hb⟩

theorem collected (α β : k) (m d n : ℕ) :
    (collect k d n).map (channel α β m) ≤ targets α m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => mono_tile α β m (series_mem.mp hF x hx).1 _

end Aster71.Contact.JointSeed.FourthRight
end

set_option autoImplicit false

section JointRamp
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

def baseFee (m b c d : ℕ) :=
  let s := 76-(b+2*c+3*d)
  let f := 33-(c+d)
  let r := min (21-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  clippedRamp m (153-(b+c+d)) r f u

theorem base_eq (m b c d : ℕ) :
    baseFee m b c d = ∑ i ∈ range (153-(b+c+d)),Tickets.Joint.fee 76 21 33 m i b c d := by
  dsimp only [baseFee]
  rw [clipped_eq _ _ _ _ _ (min_le_right ..)]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [Tickets.Joint.fee,Tickets.Joint.saved,Tickets.pairedGain,Tickets.gain]
  simp only [min_assoc,min_comm,min_left_comm]

end Aster71.Contact.JointSeed.FourthRight
end
end JointRamp

section JointRows
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

/-- Above degree 152 the edge n + b + c + d = 228 cuts each row once. -/

private theorem nat_div_eq_g (a b : ℕ) : Nat.div a b = a / b := rfl
private def nMin (a b : ℕ) : ℕ := cond (Nat.ble a b) a b
private def nMax (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

private theorem cond_ble_eq {α : Type} (x y : ℕ) (t f : α) :
    cond (Nat.ble x y) t f = if x ≤ y then t else f := by
  by_cases h : x ≤ y
  · rw [if_pos h, Nat.ble_eq.mpr h, cond_true]
  · rw [if_neg h]
    have hf : Nat.ble x y = false := by
      cases hb : Nat.ble x y
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) h
    rw [hf, cond_false]

private theorem nMin_eq (a b : ℕ) : nMin a b = min a b := by
  unfold nMin; rw [cond_ble_eq]
  by_cases h : a ≤ b
  · rw [if_pos h, min_eq_left h]
  · rw [if_neg h, min_eq_right (le_of_not_ge h)]

private theorem nMax_eq (a b : ℕ) : nMax a b = max a b := by
  unfold nMax; rw [cond_ble_eq]
  by_cases h : a ≤ b
  · rw [if_pos h, max_eq_right h]
  · rw [if_neg h, max_eq_left (le_of_not_ge h)]

private def rampF (m s n : ℕ) : ℕ :=
  let j := nMin n (Nat.add (Nat.div m s) 1)
  Nat.div (Nat.sub (Nat.mul (Nat.mul 2 j) m) (Nat.mul (Nat.mul j (Nat.sub j 1)) s)) 2

private theorem rampF_eq (m s n : ℕ) : rampF m s n = ramp m s n := by
  unfold rampF ramp; dsimp only
  rw [nMin_eq]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_g]

private def ramp1F (m n : ℕ) : ℕ :=
  let j := nMin n (Nat.add m 1)
  Nat.div (Nat.sub (Nat.mul (Nat.mul 2 j) m) (Nat.mul j (Nat.sub j 1))) 2

private theorem ramp1F_eq (m n : ℕ) : ramp1F m n = ramp m 1 n := by
  unfold ramp1F ramp; dsimp only
  rw [nMin_eq]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_g, Nat.div_one, Nat.mul_one]

private def ramp2F (m n : ℕ) : ℕ :=
  let j := nMin n (Nat.add (Nat.div m 2) 1)
  Nat.sub (Nat.mul j m) (Nat.mul j (Nat.sub j 1))

private theorem ramp2F_eq (m n : ℕ) : ramp2F m n = ramp m 2 n := by
  unfold ramp2F ramp; dsimp only
  rw [nMin_eq]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_g]
  set j := min n (m / 2 + 1)
  rw [show 2 * j * m = 2 * (j * m) by ring,
      show j * (j - 1) * 2 = 2 * (j * (j - 1)) by ring,
      ← Nat.mul_sub_left_distrib 2 (j * m) (j * (j - 1)),
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private def limitF (b c s e : ℕ) : ℕ :=
  nMin (nMin (nMin (Nat.mul 3 s) (Nat.add (Nat.mul 2 s) e))
    (nMin (Nat.add (Nat.add s b) c) (Nat.add (Nat.add s b) e)))
    (nMin (Nat.div (Nat.add (Nat.mul 6 s) (Nat.mul 3 b)) 4)
      (Nat.div (Nat.add (Nat.add (Nat.mul 4 s) (Nat.mul 2 b)) e) 3))

private theorem limitF_eq (b c s e : ℕ) : limitF b c s e = Tickets.limit b c s e := by
  unfold limitF Tickets.limit
  simp only [nMin_eq, Nat.add_eq, Nat.mul_eq, nat_div_eq_g]

private def clippedRampF (m n r f u l0 h0 j0 : ℕ) : ℕ :=
  let l := nMin n l0
  let h := nMin n (nMax l h0)
  let j := nMin n (nMax h j0)
  Nat.add (Nat.add (Nat.add (rampF m 4 l) (rampF (Nat.sub (Nat.sub m r) (Nat.mul 3 l)) 3 (Nat.sub h l)))
    (ramp2F (Nat.sub (Nat.sub m (Nat.add f r)) (Nat.mul 2 h)) (Nat.sub j h)))
    (ramp1F (Nat.sub (Nat.sub m u) j) (Nat.sub n j))

private theorem clippedRampF_eq (m n r f u : ℕ) :
    clippedRampF m n r f u (Nat.add (nMin r (Nat.div u 3)) 1)
      (Nat.add (nMin f (Nat.div (Nat.sub u r) 2)) 1) (Nat.add (Nat.sub u (Nat.add f r)) 1) =
      clippedRamp m n r f u := by
  unfold clippedRampF clippedRamp; dsimp only
  simp only [nMin_eq, nMax_eq, rampF_eq, ramp1F_eq, ramp2F_eq,
    Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_g]

private def reverseRampF (m z n r f u l0 h0 j0 : ℕ) : ℕ :=
  let l := nMin n l0
  let h := nMin n (nMax l h0)
  let j := nMin n (nMax h j0)
  let mz := Nat.sub m z
  Nat.add (Nat.add (Nat.add (ramp2F mz l) (ramp1F (Nat.sub (Nat.sub mz r) l) (Nat.sub h l)))
    (Nat.mul (Nat.sub j h) (Nat.sub mz (Nat.add f r))))
    (ramp1F (Nat.sub (Nat.sub (Nat.sub (Nat.add m n) 1) z) u) (Nat.sub n j))

private theorem reverseRampF_eq (m z n r f u : ℕ) :
    reverseRampF m z n r f u (Nat.add (nMin r (Nat.div u 3)) 1)
      (Nat.add (nMin f (Nat.div (Nat.sub u r) 2)) 1) (Nat.add (Nat.sub u (Nat.add f r)) 1) =
      reverseRamp m z n r f u := by
  unfold reverseRampF reverseRamp; dsimp only
  simp only [nMin_eq, nMax_eq, ramp1F_eq, ramp2F_eq,
    Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_g]

private def loopN (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.add acc (f k)) n

private theorem loopN_eq (f : ℕ → ℕ) (n : ℕ) : loopN f n = loop f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.add (loopN f n) (f n) = loop f n + f n
    rw [Nat.add_eq, ih]

private theorem loop_clip_eq (C : ℕ) (g : ℕ → ℕ) (n : ℕ)
    (hz : ∀ c, C < c → g c = 0) :
    loop g n = loop g (min n (C + 1)) := by
  by_cases h : n ≤ C + 1
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega : C + 1 ≤ n), loop_eq, loop_eq]
    symm
    apply sum_subset (range_mono (by omega))
    intro c _ hnc
    exact hz c (by simp only [mem_range] at hnc; omega)

def tailLen (g : ℕ) : ℕ := nMin 30 (Nat.sub 76 g)
private theorem tailLen_eq (g : ℕ) : tailLen g = min (182-152) (76-g) := by
  unfold tailLen; rw [nMin_eq]; rfl

def clipped (row : ℕ → ℕ → ℕ → ℕ) (b c d : ℕ) : ℕ :=
  cond (Nat.ble (Nat.add c d) 33) (row b c d) 0

theorem count_rows (F : Shape → ℕ) (row : ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ b c d, b+2*c+3*d ≤ 76 →
      row b c d = ∑ i ∈ range (153-(b+c+d)+tailLen (b+c+d)), F (vec i b c d)) :
    rows 76 21 (clipped row) = ∑ x ∈ tiles,F x := by
  rw [tiles,sum_filter]
  refine rows_eq fun b c d hw _ => ?_
  have h0 : ∀ a, (vec a b c d).degree = a+b+c+d := by intro a;rw [deg_eq];rfl
  have h1 : ∀ a, (vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3 = b+c+d := fun _ => rfl
  have h2 : ∀ a, (vec a b c d) 2+(vec a b c d) 3 = c+d := fun _ => rfl
  simp only [h0,h1,h2,clipped,cond_ble_eq,Nat.add_eq]
  by_cases hc : c+d ≤ 33
  · simp only [hc,true_and,ite_true,hs b c d hw]
    let t := 153-(b+c+d)+tailLen (b+c+d)
    have ht : t ≤ 182+1-(b+c+d) := by unfold t; rw [tailLen_eq]; omega
    have eq (i : ℕ) (hi : i < 182+1-(b+c+d)) :
        headroom (i+b+c+d) (b+c+d) ↔ i < t := by
      unfold t headroom topCap; rw [tailLen_eq]
      omega
    refine Eq.trans ?_ (sum_subset (range_mono ht) ?_)
    · refine sum_congr rfl fun i hi => ?_
      rw [ite_eq_left ((eq i ((mem_range.mp hi).trans_le ht)).mpr (mem_range.mp hi))]
    intro i hi hn
    rw [ite_eq_right (mt (eq i (mem_range.mp hi)).mp (mt mem_range.mpr hn))]
  simp only [hc,false_and,ite_false,sum_const_zero]

def rowArea (p q b c d : ℕ) : ℕ :=
  let g := Nat.add (Nat.add b c) d
  rampF (Nat.sub q (Nat.mul g p)) p (Nat.add (Nat.sub 153 g) (tailLen g))

theorem col_rows {p : ℕ} (hp : 0 < p) (q : ℕ) :
    rows 76 21 (clipped (rowArea p q)) = heightSum p q := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowArea,rampF_eq,Nat.add_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,Nat.add_eq,Nat.sub_eq,ramp_eq hp]
  refine sum_congr rfl fun i _ => ?_
  rw [deg_eq,←Nat.sub_add_eq]
  change q-((b+c+d)*p+i*p)=q-p*(i+b+c+d)
  rw [show (b+c+d)*p+i*p=p*(i+b+c+d) by ring]

/-- Sum a final interval by subtracting its complementary prefix. -/
theorem endSum (F : ℕ → ℕ) {t n : ℕ} (h : t ≤ n) :
    (∑ i ∈ range n,F i) - (∑ i ∈ range (n-t),F i) =
    ∑ i ∈ range t,F (n-1-i) := by
  conv_lhs => lhs; rw [show n=n-t+t by omega, sum_range_add]
  rw [Nat.add_sub_cancel_left]
  conv_lhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [show n-t+(t-1-i) = n-1-i by omega]

def edgeFee (m b c d : ℕ) :=
  let g := b+c+d
  let s := 76-(b+2*c+3*d)
  let f := 33-(c+d)
  let r := min (21-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  reverseRamp (m+2*g) 228 (76-g) r f u -
    reverseRamp (m+2*g) 228 (76-g-tailLen g) r f u

theorem edge_eq (m b c d : ℕ) (hw : b+2*c+3*d ≤ 76) :
    edgeFee m b c d =
      ∑ j ∈ range (tailLen (b+c+d)), charge m (vec (153-(b+c+d)+j) b c d) := by
  let g := b+c+d
  let s := 76-(b+2*c+3*d)
  let f := 33-(c+d)
  let r := min (21-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  change reverseRamp (m+2*g) 228 (76-g) r f u - reverseRamp (m+2*g) 228 (76-g-tailLen g) r f u = _
  have hr : r ≤ f := min_le_right ..
  have hlen : tailLen g ≤ 76-g := by rw [tailLen_eq]; exact min_le_right ..
  rw [reverse_eq _ _ _ _ _ _ hr, reverse_eq _ _ _ _ _ _ hr, endSum _ hlen]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < tailLen g := mem_range.mp hj
  have hg : g ≤ 76 := by unfold g;omega
  let i := 76-g-1-j
  let a := 153-g+j
  have he : a+b+c+d=153+j := by unfold a g; omega
  have ho : offset (a+b+c+d) = 2*(153+j)-228 := by
    rw [offset,he,ite_eq_right (by omega),topCap]
    omega
  have hi : a - (2*(153+j)-228) = i := by unfold a i; omega
  have hg' : Tickets.pairedGain i b c s (21-d) f =
      min (min (3*i) (2*i+r)) (min (i+f+r) u) := by
    dsimp only [Tickets.pairedGain,Tickets.gain,r,u]
    simp only [min_assoc,min_comm,min_left_comm]
  rw [charge,deg_eq]
  change m+2*g+i-(228+min (min (3*i) (2*i+r)) (min (i+f+r) u)) =
    Tickets.Joint.fee 76 21 33 (m-offset (a+b+c+d)) (a-offset (a+b+c+d)) b c d
  rw [ho,hi,Tickets.Joint.fee,Tickets.Joint.saved,← hg']
  have hrel : 2*g+i+(2*(153+j)-228)+i=228 := by unfold i; omega
  generalize Tickets.pairedGain i b c s (21-d) f = v
  omega

private def evalBill (m g r f u l0 h0 j0 : ℕ) : ℕ :=
  let n1 := Nat.sub 76 g
  let m2 := Nat.add m (Nat.mul 2 g)
  Nat.add (clippedRampF m (Nat.sub 153 g) r f u l0 h0 j0)
    (Nat.sub (reverseRampF m2 228 n1 r f u l0 h0 j0)
      (reverseRampF m2 228 (Nat.sub n1 (tailLen g)) r f u l0 h0 j0))

def rowBill (m b c d : ℕ) : ℕ :=
  let g := Nat.add (Nat.add b c) d
  let s := Nat.sub 76 (Nat.add (Nat.add b (Nat.mul 2 c)) (Nat.mul 3 d))
  let f := Nat.sub 33 (Nat.add c d)
  let r := nMin (Nat.sub 21 d) f
  let u := nMin (limitF b c s r) (nMin (Nat.add (Nat.add s f) r)
    (Nat.div (Nat.add (Nat.add (Nat.add (Nat.mul 2 s) b) f) r) 2))
  let l0 := Nat.add (nMin r (Nat.div u 3)) 1
  let h0 := Nat.add (nMin f (Nat.div (Nat.sub u r) 2)) 1
  let j0 := Nat.add (Nat.sub u (Nat.add f r)) 1
  evalBill m g r f u l0 h0 j0

private theorem rowBill_eq (m b c d : ℕ) :
    rowBill m b c d = baseFee m b c d + edgeFee m b c d := by
  unfold rowBill evalBill baseFee edgeFee
  dsimp only
  rw [clippedRampF_eq, reverseRampF_eq, reverseRampF_eq]
  simp only [nMin_eq, limitF_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_g]

theorem fee_rows (m : ℕ) : rows 76 21 (clipped (rowBill m)) = bill m := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowBill_eq,base_eq,edge_eq m b c d hw,sum_range_add]
  refine congrArg₂ Nat.add ?_ rfl
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [charge,deg_eq]
  change _ = Tickets.Joint.fee 76 21 33 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
  rw [offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]

def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 21 then
    loop (fun c => loop (fun b => g b c d) (76-3*d-2*c+1)) ((76-3*d)/2+1) else 0
def capacity := clipped (rowArea 132040 (136*178353-132040))
def demand (m : ℕ) := clipped (rowBill m)

private def evalBillPre (m g r f u l1 h1 j1 l2 h2 j2 l3 h3 j3 : ℕ) : ℕ :=
  let n0 := Nat.sub 153 g
  let n1 := Nat.sub 76 g
  let n2 := Nat.sub n1 (tailLen g)
  let fr := Nat.add f r
  let base :=
    Nat.add (Nat.add (Nat.add (rampF m 4 l1) (rampF (Nat.sub (Nat.sub m r) (Nat.mul 3 l1)) 3 (Nat.sub h1 l1)))
      (ramp2F (Nat.sub (Nat.sub m fr) (Nat.mul 2 h1)) (Nat.sub j1 h1)))
      (ramp1F (Nat.sub (Nat.sub m u) j1) (Nat.sub n0 j1))
  let m2 := Nat.add m (Nat.mul 2 g)
  let mz := Nat.sub m2 228
  let mzr := Nat.sub mz r
  let mzfr := Nat.sub mz fr
  let rev1 :=
    Nat.add (Nat.add (Nat.add (ramp2F mz l2) (ramp1F (Nat.sub mzr l2) (Nat.sub h2 l2)))
      (Nat.mul (Nat.sub j2 h2) mzfr))
      (ramp1F (Nat.sub (Nat.sub (Nat.sub (Nat.add m2 n1) 1) 228) u) (Nat.sub n1 j2))
  let rev2 :=
    Nat.add (Nat.add (Nat.add (ramp2F mz l3) (ramp1F (Nat.sub mzr l3) (Nat.sub h3 l3)))
      (Nat.mul (Nat.sub j3 h3) mzfr))
      (ramp1F (Nat.sub (Nat.sub (Nat.sub (Nat.add m2 n2) 1) 228) u) (Nat.sub n2 j3))
  Nat.add base (Nat.sub rev1 rev2)

private theorem evalBillPre_eq (m g r f u l0 h0 j0 : ℕ) :
    let n0 := Nat.sub 153 g
    let n1 := Nat.sub 76 g
    let n2 := Nat.sub n1 (tailLen g)
    let l1 := nMin n0 l0; let h1 := nMin n0 (nMax l1 h0); let j1 := nMin n0 (nMax h1 j0)
    let l2 := nMin n1 l0; let h2 := nMin n1 (nMax l2 h0); let j2 := nMin n1 (nMax h2 j0)
    let l3 := nMin n2 l0; let h3 := nMin n2 (nMax l3 h0); let j3 := nMin n2 (nMax h3 j0)
    evalBillPre m g r f u l1 h1 j1 l2 h2 j2 l3 h3 j3 = evalBill m g r f u l0 h0 j0 := rfl

private def sum3B (d c : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 0, 0)
  | b + 1 =>
    let p := sum3B d c b
    let g := Nat.add (Nat.add b c) d
    let s := Nat.sub 76 (Nat.add (Nat.add b (Nat.mul 2 c)) (Nat.mul 3 d))
    let f := Nat.sub 33 (Nat.add c d)
    let r := nMin (Nat.sub 21 d) f
    let u := nMin (limitF b c s r) (nMin (Nat.add (Nat.add s f) r)
      (Nat.div (Nat.add (Nat.add (Nat.add (Nat.mul 2 s) b) f) r) 2))
    let l0 := Nat.add (nMin r (Nat.div u 3)) 1
    let h0 := Nat.add (nMin f (Nat.div (Nat.sub u r) 2)) 1
    let j0 := Nat.add (Nat.sub u (Nat.add f r)) 1
    let n0 := Nat.sub 153 g
    let n1 := Nat.sub 76 g
    let n2 := Nat.sub n1 (tailLen g)
    let l1 := nMin n0 l0; let h1 := nMin n0 (nMax l1 h0); let j1 := nMin n0 (nMax h1 j0)
    let l2 := nMin n1 l0; let h2 := nMin n1 (nMax l2 h0); let j2 := nMin n1 (nMax h2 j0)
    let l3 := nMin n2 l0; let h3 := nMin n2 (nMax l3 h0); let j3 := nMin n2 (nMax h3 j0)
    (Nat.add p.1 (evalBillPre 136 g r f u l1 h1 j1 l2 h2 j2 l3 h3 j3),
     Nat.add p.2.1 (evalBillPre 132 g r f u l1 h1 j1 l2 h2 j2 l3 h3 j3),
     Nat.add p.2.2 (evalBillPre 131 g r f u l1 h1 j1 l2 h2 j2 l3 h3 j3))

private theorem sum3B_eq (d c n : ℕ) :
    sum3B d c n = (loop (fun b => rowBill 136 b c d) n,
                   loop (fun b => rowBill 132 b c d) n,
                   loop (fun b => rowBill 131 b c d) n) := by
  induction n with
  | zero => rfl
  | succ b ih =>
    unfold sum3B
    rw [ih]
    dsimp only
    rw [evalBillPre_eq, evalBillPre_eq, evalBillPre_eq]
    rfl

private def sum3C (d rem : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 0, 0)
  | c + 1 =>
    let p := sum3C d rem c
    let q := sum3B d c (Nat.add (Nat.sub rem (Nat.mul 2 c)) 1)
    (Nat.add p.1 q.1, Nat.add p.2.1 q.2.1, Nat.add p.2.2 q.2.2)

private theorem sum3C_eq (d rem n : ℕ) :
    sum3C d rem n =
      (loop (fun c => loop (fun b => rowBill 136 b c d) (rem - 2 * c + 1)) n,
       loop (fun c => loop (fun b => rowBill 132 b c d) (rem - 2 * c + 1)) n,
       loop (fun c => loop (fun b => rowBill 131 b c d) (rem - 2 * c + 1)) n) := by
  induction n with
  | zero => rfl
  | succ c ih =>
    unfold sum3C
    rw [ih, sum3B_eq]
    rfl

def subCapFast (d : ℕ) : ℕ :=
  cond (Nat.ble d 21)
    (let rem := Nat.sub 76 (Nat.mul 3 d)
     let cLim := nMin (Nat.add (Nat.div rem 2) 1) (Nat.sub 34 d)
     loopN (fun c => loopN (fun b => rowArea 132040 24123968 b c d)
       (Nat.add (Nat.sub rem (Nat.mul 2 c)) 1)) cLim)
    0

def subDem3Fast (d : ℕ) : ℕ × ℕ × ℕ :=
  cond (Nat.ble d 21)
    (let rem := Nat.sub 76 (Nat.mul 3 d)
     let cLim := nMin (Nat.add (Nat.div rem 2) 1) (Nat.sub 34 d)
     sum3C d rem cLim)
    (0, 0, 0)

private theorem sub_clip_row (row : ℕ → ℕ → ℕ → ℕ) (d : ℕ) (hd : d ≤ 21) :
    loop (fun c => loop (fun b => clipped row b c d) (76 - 3 * d - 2 * c + 1)) ((76 - 3 * d) / 2 + 1) =
      loop (fun c => loop (fun b => row b c d) (76 - 3 * d - 2 * c + 1)) (min ((76 - 3 * d) / 2 + 1) (34 - d)) := by
  have hclip : loop (fun c => loop (fun b => clipped row b c d) (76 - 3 * d - 2 * c + 1)) ((76 - 3 * d) / 2 + 1) =
      loop (fun c => loop (fun b => clipped row b c d) (76 - 3 * d - 2 * c + 1))
        (min ((76 - 3 * d) / 2 + 1) (33 - d + 1)) := by
    apply loop_clip_eq (33 - d)
    intro c hc
    rw [loop_eq]; apply sum_eq_zero; intro b _
    unfold clipped; rw [cond_ble_eq, Nat.add_eq, if_neg (by omega)]
  rw [hclip, show 33 - d + 1 = 34 - d by omega, loop_eq, loop_eq]
  apply sum_congr rfl; intro c hc
  have hcd : c + d ≤ 33 := by
    have := mem_range.mp hc
    have : c < 34 - d := lt_of_lt_of_le this (min_le_right _ _)
    omega
  rw [loop_eq, loop_eq]
  apply sum_congr rfl; intro b _
  unfold clipped; rw [cond_ble_eq, Nat.add_eq, if_pos hcd]

theorem slice4_of_fast (d v0 v1 v2 v3 : ℕ)
    (h : (Nat.beq (subCapFast d) v0 &&
          let t := subDem3Fast d
          Nat.beq t.1 v1 && Nat.beq t.2.1 v2 && Nat.beq t.2.2 v3) = true) :
    subtotal capacity d = v0 ∧ subtotal (demand 136) d = v1 ∧
      subtotal (demand 132) d = v2 ∧ subtotal (demand 131) d = v3 := by
  dsimp only at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨h0, ⟨⟨h1, h2⟩, h3⟩⟩ := h
  unfold subtotal capacity demand
  by_cases hd : d ≤ 21
  · unfold subCapFast at h0
    unfold subDem3Fast at h1 h2 h3
    rw [Nat.ble_eq.mpr hd, cond_true] at h0 h1 h2 h3
    dsimp only at h0 h1 h2 h3
    rw [loopN_eq, nMin_eq] at h0
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_g] at h0
    rw [sum3C_eq, nMin_eq] at h1 h2 h3
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_g] at h1 h2 h3
    rw [if_pos hd, if_pos hd, if_pos hd, if_pos hd]
    rw [sub_clip_row _ d hd, sub_clip_row _ d hd, sub_clip_row _ d hd, sub_clip_row _ d hd]
    refine ⟨?_, h1, h2, h3⟩
    rw [← h0, loop_eq, loop_eq]
    apply sum_congr rfl; intro c _
    rw [loopN_eq]
  · have hf : Nat.ble d 21 = false := by
      cases hb : Nat.ble d 21
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) hd
    unfold subCapFast at h0
    unfold subDem3Fast at h1 h2 h3
    rw [hf, cond_false] at h0 h1 h2 h3
    rw [if_neg hd, if_neg hd, if_neg hd, if_neg hd]
    exact ⟨h0, h1, h2, h3⟩

end Aster71.Contact.JointSeed.FourthRight
end
end JointRows

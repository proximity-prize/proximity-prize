import ProximityPrize.SubmissionLower.Tensor107
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Contact Banner Tests Bevel Contact.Triple Contact.Triple.LineEight
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H F G : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}
  {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {a b c d e f g h i j l m n p q r s t u v w : ℕ} {x y : Shape} {α β : k}
local notation "jets" => fieldJet E ρ fam
local notation "pd" => MvPolynomial.pderiv


namespace Tens

/- When topPair is three at index six, the third power of the
second coordinate occurs. Keep only this column, and use its own
maximum degree, even in the presence of higher quadratic terms. -/
def cubicAct (B : Cell) : ℕ := if B=(0,3,0) then 1 else 0
def cubicOp (l s v : ℕ) : Op := ⟨l,s,v,cubicAct⟩

theorem cubic0 : Valid 6 2 (cubicOp 3 3 7) :=
  tested (R:=[((0, 3, 0), 1), ((0, 0, 3), 2130706432), ((0, 2, 1), 2130706430), ((0, 1, 2), 3)]) (by decide +kernel)

theorem cubic1 : Valid 6 2 (cubicOp 6 5 3) :=
  tested (R:=[((2, 4, 0), 1065353218), ((5, 1, 0), 1917635790), ((4, 1, 0), 1065353224), ((4, 0, 2), 3), ((5, 0, 0), 1065353215), ((4, 0, 1), 1065353215), ((3, 1, 2), 2130706430), ((4, 1, 1), 2130706424), ((2, 3, 1), 2130706430), ((5, 0, 1), 1278423861), ((3, 3, 0), 2130706431), ((3, 2, 0), 2130706427), ((3, 2, 1), 12)]) (by decide +kernel)

theorem cubic2 : Valid 6 2 (cubicOp 8 6 2) :=
  tested (R:=[((4, 4, 0), 1598029826), ((7, 1, 0), 304386631), ((8, 0, 0), 1826319800), ((6, 2, 0), 5), ((7, 0, 0), 1521933167), ((6, 1, 0), 2130706432), ((5, 3, 0), 2130706429)]) (by decide +kernel)

theorem cubic3 : Valid 6 2 (cubicOp 10 7 1) :=
  tested (R:=[((7, 3, 0), 1), ((10, 0, 0), 1704565146), ((9, 1, 0), 1420470957), ((8, 2, 0), 532676606)]) (by decide +kernel)

theorem cubic4 : Valid 6 2 (cubicOp 8 7 3) :=
  tested (R:=[((4, 4, 0), 1065353219), ((8, 0, 0), 532676608), ((7, 1, 0), 608773268), ((7, 0, 0), 1826319797), ((6, 1, 0), 9), ((5, 2, 0), 2130706427), ((6, 0, 2), 3), ((6, 0, 1), 2130706432), ((5, 1, 2), 2130706430), ((6, 1, 1), 2130706418), ((5, 2, 1), 18), ((4, 3, 1), 2130706428), ((7, 0, 1), 1217546536), ((5, 3, 0), 2130706429)]) (by decide +kernel)

theorem cubic5 : Valid 6 2 (cubicOp 10 8 2) :=
  tested (R:=[((6, 4, 0), 532676610), ((10, 0, 0), 2041926999), ((9, 1, 0), 1775588690), ((8, 2, 0), 266338312), ((9, 0, 0), 1065353217), ((8, 1, 0), 1598029824), ((7, 3, 0), 2130706427)]) (by decide +kernel)

theorem cubic6 : Valid 6 2 (cubicOp 12 9 1) :=
  tested (R:=[((9, 3, 0), 1), ((12, 0, 0), 1065353216), ((11, 1, 0), 968502926), ((10, 2, 0), 1704565144)]) (by decide +kernel)


def CubeLevel (H : Form k) (q : ℕ) : Prop :=
  ∀ x ∈ H.support, x 2 = 3 → x.degree ≤ q

theorem cube_size {o : Op} (ho : Valid u h o) (hu : Raw.index H ≤ u)
    (hq : CubeLevel H q) (hc : o.act=cubicAct) :
    Raw.index (form u h o.len o.act H) ≤ 0 ∧
    (form u h o.len o.act H).totalDegree ≤ q-o.len := by
  have key (x : Shape) (hx : x ∈ (form u h o.len o.act H).support) :
      ord x ≤ 0 ∧ x.degree ≤ q-o.len := by
    unfold form at hx
    obtain ⟨B,hB,hx⟩ := mem_biUnion.mp (MvPolynomial.support_sum hx)
    have hb := List.mem_toFinset.mp hB
    have he := mem_support_iff.mp hx
    have ha : o.act B ≠ 0 := by
      intro hn
      simp [hn] at hx
    rw [amp_const,←map_natCast (C (σ:=Coord) (R:=Polynomial k)),coeff_C_mul,coeff_C_mul] at he
    have hy := slice_mem (mem_support_iff.mpr (right_ne_zero_of_mul (right_ne_zero_of_mul he)))
    have hw := (mem_peaks.mp hb).1
    have hz := (Finset.le_sup (f:=fun x : Shape => ord x) hy).trans hu
    have heq : ord (x+idx o.len B)=ord x+wt B := by
      simp only [ord_eq,Finsupp.add_apply,idx1,idx2,idx3,wt]; omega
    rw [heq] at hz
    have hB' : B = (0,3,0) := by
      by_contra hn
      simp [hc,cubicAct,hn] at ha
    have hv := hq _ hy (by
      rw [Finsupp.add_apply,idx2,hB']
      rw [ord_eq] at heq
      simp only [Finsupp.add_apply,idx1,idx2,idx3] at heq
      change x 2 + 3 = 3
      rw [ord_eq] at hz
      omega)
    rw [map_add Finsupp.degree,idx_deg _ B (ho.1 B hb ha)] at hv
    omega
  exact ⟨Finset.sup_le fun x hx => (key x hx).1, Finset.sup_le fun x hx => (key x hx).2⟩


theorem cube_unit_price (τ : Trace ρ fam D S) (g : Inlet ρ fam R E) (hh : PrimeCase fam jets R H)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hu : u=Raw.index H) (hu' : 0<u) (ht : Clipped.endWeight H ≤ h)
    (hq : CubeLevel H q) (hq' : q ≤ 15) (hd : q≤H.totalDegree)
    {o : Op} (ho : Valid u h o) (hac : o.act=cubicAct) (hl : o.len ≤ q) (ha : q-o.len ≤ 14)
    (hn : form u h o.len o.act H ≠ 0) (m : ℕ) :
    fee o m q ≤ budget μ D H m := by
  let F := form u h o.len o.act H
  obtain ⟨hi,hb⟩ := cube_size ho hu.ge hq hac
  have hnd : ¬ H ∣ F := by
    intro he
    have := Raw.index_factor hn he
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hb.trans (ha.trans (by decide : 14≤256)),hi.trans (by decide : 0≤111)⟩)
      hnd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz,hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz
  have hhot (i : I) : lineX (grid ρ i)^(gain o m-(m-μ i)) ∣
      tube (grid ρ i) (word ρ fam i) F := by
    exact (pow_dvd_pow _ (show gain o m-(m-μ i) ≤ min (μ i) (o.loss+o.gain)-o.loss by
      unfold gain; omega)).trans (ho.2 hu.ge ht (hp i).divides)
  have hr := total_order hi hb ha hhot hne hc hs
  have hc' := read_height (H:=H) (P:=(fam.g z).map ρ) ho ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
  have hz' : H≠0 := by
    intro he
    rw [he] at hu
    simp [Raw.index,weightedTotalDegree] at hu
    omega
  have halt := altitude_degree (131071+D.natDegree) hz'
  have hlow := Nat.mul_le_mul_left (131071+D.natDegree) (hl.trans hd)
  rw [Nat.mul_comm _ o.len] at hlow
  have ht' := Nat.mul_le_mul_right (1007-D.natDegree) (hl.trans hq')
  have he : o.len*132078=o.len*(131071+D.natDegree)+o.len*(1007-D.natDegree) := by
    rw [←Nat.mul_add,show 131071+D.natDegree+(1007-D.natDegree)=132078 by have := τ.short; omega]
  change _ ≤ _ + (eval (state ((fam.g z).map ρ)) (form u h o.len o.act H)).natDegree at hr
  have hh' := hr.trans (Nat.add_le_add_left hc' _)
  have hlow' := hlow.trans halt
  unfold fee budget
  rw [he]
  clear * - hh' hlow' ht'
  omega



theorem cube_ne {o : Op} (ho : Valid 6 2 o) (hac : o.act=cubicAct) (hl : o.len ≤ q)
    (hx : x ∈ H.support) (h₁ : x 1=0) (h₂ : x 2=3) (h₃ : x 3=0)
    (hd : x.degree=q) (hq : q≤15) : form 6 2 o.len o.act H ≠ 0 := by
  have hi : idx q (0,3,0) = x := by
    rw [deg_eq] at hd
    ext i
    fin_cases i <;> change idx q (0,3,0) _ = x _ <;> simp [mass] <;> omega
  have hmass : mass (0,3,0) ≤ q := by rw [deg_eq] at hd; change 3 ≤ q; omega
  have hn : front q H (0,3,0) ≠ 0 := by
    rw [front,if_pos hmass,sliceD,hi]
    exact mul_ne_zero (amp_ne _) (cut_ne hx (by omega))
  intro hz
  have he := lead_eq (H:=H) ho hl
  rw [hz, sum_eq_single_of_mem (0,3,0) (by decide +kernel)] at he
  · simp [hac,cubicAct,iter] at he
    exact hn he.symm
  · intro B hb hb'
    simp [hac,cubicAct,hb']

end Tens
open Tens

theorem Trace.cube_reserve (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hu : Raw.index H=6) (hr : Bevel.topPair H=3)
    (hb : H.totalDegree=11 ∨ H.totalDegree=13) :
    (if H.totalDegree=11 then 1495080 else 1759236) ≤
    (∑ i,((if H.totalDegree=11 then 8 else 10 : ℕ)-μ i)) +
      altitude (131071+D.natDegree) H + 15*(1007-D.natDegree) := by
  have ord6 (x : Shape) (hx : x ∈ H.support) : x 1 + 2*x 2 + 3*x 3 ≤ 6 := by
    have hw : ord x ≤ 6 := (Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hu.le
    rw [ord_eq] at hw
    omega
  have ht : Clipped.endWeight H ≤ 2 := by
    refine Finset.sup_le fun x hx => ?_
    rw [Clipped.tag_eq]
    have := ord6 x hx
    omega
  let T := H.support.filter (fun x => x 2=3)
  have hex : T.Nonempty := by
    by_contra hn
    have hp' : Bevel.topPair H ≤ 2 := by
      refine Finset.sup_le fun x hx => ?_
      rw [DoubleCut.tag_eq]
      have := ord6 x hx
      have hne : x 2 ≠ 3 := fun he => hn ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
      omega
    omega
  obtain ⟨x,hx,hs⟩ := Finset.exists_max_image T (fun x => x.degree) hex
  obtain ⟨hx,h₂⟩ := mem_filter.mp hx
  let q := x.degree
  have hlev : CubeLevel H q := fun y hy he => hs y (mem_filter.mpr ⟨hy,he⟩)
  have hd : q ≤ H.totalDegree := le_totalDegree hx
  have hq : q ≤ 15 := by omega
  have hlo : 3 ≤ q := by unfold q; rw [deg_eq]; omega
  have hw := ord6 x hx
  have pay {o : Op} (ho : Valid 6 2 o) (hc : o.act=cubicAct) (hl : o.len ≤ q) (m : ℕ) :
      fee o m q ≤ budget μ D H m :=
    cube_unit_price τ g hh hp hu.symm (by decide) ht hlev hq hd ho hc hl
      (by omega) (cube_ne ho hc hl hx (by omega) h₂ (by omega) rfl hq) m
  change _ ≤ budget μ D H (if H.totalDegree=11 then 8 else 10)
  split

  · by_cases h0 : q < 6
    · exact le_trans (show 1495080 ≤ fee (cubicOp 3 3 7) 8 q by simp only [Tens.fee,Tens.gain,cubicOp]; omega) (pay cubic0 rfl (by change 3 ≤ q; omega) 8)
    by_cases h1 : q < 8
    · exact le_trans (show 1495080 ≤ fee (cubicOp 6 5 3) 8 q by simp only [Tens.fee,Tens.gain,cubicOp]; omega) (pay cubic1 rfl (by change 6 ≤ q; omega) 8)
    by_cases h2 : q < 10
    · exact le_trans (show 1495080 ≤ fee (cubicOp 8 6 2) 8 q by simp only [Tens.fee,Tens.gain,cubicOp]; omega) (pay cubic2 rfl (by change 8 ≤ q; omega) 8)
    exact le_trans (show 1495080 ≤ fee (cubicOp 10 7 1) 8 q by simp only [Tens.fee,Tens.gain,cubicOp]; omega) (pay cubic3 rfl (by change 10 ≤ q; omega) 8)
  · by_cases h0 : q < 8
    · exact le_trans (show 1759236 ≤ fee (cubicOp 3 3 7) 10 q by simp only [Tens.fee,Tens.gain,cubicOp]; omega) (pay cubic0 rfl (by change 3 ≤ q; omega) 10)
    by_cases h1 : q < 10
    · exact le_trans (show 1759236 ≤ fee (cubicOp 8 7 3) 10 q by simp only [Tens.fee,Tens.gain,cubicOp]; omega) (pay cubic4 rfl (by change 8 ≤ q; omega) 10)
    by_cases h2 : q < 12
    · exact le_trans (show 1759236 ≤ fee (cubicOp 10 8 2) 10 q by simp only [Tens.fee,Tens.gain,cubicOp]; omega) (pay cubic5 rfl (by change 10 ≤ q; omega) 10)
    exact le_trans (show 1759236 ≤ fee (cubicOp 12 9 1) 10 q by simp only [Tens.fee,Tens.gain,cubicOp]; omega) (pay cubic6 rfl (by change 12 ≤ q; omega) 10)
end Aster71.Swell

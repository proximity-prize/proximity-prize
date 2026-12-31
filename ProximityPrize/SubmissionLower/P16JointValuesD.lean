import ProximityPrize.SubmissionLower.P16JointValuesB
import ProximityPrize.SubmissionLower.P16JointValuesC

set_option linter.all false
set_option Elab.async false

section UnitJointValuesD
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum3 : subtotal capacity 3 = 9916764486120 ∧ subtotal demand 3 = 34421144 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 9449889381774 ∧ subtotal demand 4 = 33202683 := by decide +kernel
theorem sum8 : subtotal capacity 8 = 7668448894170 ∧ subtotal demand 8 = 28350539 := by decide +kernel
theorem sum15 : subtotal capacity 15 = 4899448450800 ∧ subtotal demand 15 = 19931174 := by decide +kernel
theorem sum19 : subtotal capacity 19 = 3513879988344 ∧ subtotal demand 19 = 15132328 := by decide +kernel
theorem sum20 : subtotal capacity 20 = 3193871444820 ∧ subtotal demand 20 = 13954814 := by decide +kernel
theorem sum24 : subtotal capacity 24 = 2023996026204 ∧ subtotal demand 24 = 9378699 := by decide +kernel
theorem sum31 : subtotal capacity 31 = 424621955880 ∧ subtotal demand 31 = 2186785 := by decide +kernel

end Pine71.Contact.JointSeed
end
end UnitJointValuesD

section UnitJointTable
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed
open Finset
open scoped Classical

def subtotals : List (ℕ × ℕ) := [
  (11366555147298,38094891),
  (10875251781990,36866704),
  (10391936757228,35642323),
  (9916764486120,34421144),
  (9449889381774,33202683),
  (8991465857298,31986576),
  (8541648325800,30772579),
  (8100591200388,29560568),
  (7668448894170,28350539),
  (7245375820254,27142608),
  (6831526391748,25937011),
  (6427055021760,24734104),
  (6032116123398,23534363),
  (5646864109770,22338384),
  (5271453393984,21146883),
  (4899448450800,19931174),
  (4537534489740,18720730),
  (4185865659708,17516632),
  (3844596109608,16320067),
  (3513879988344,15132328),
  (3193871444820,13954814),
  (2884724627940,12789030),
  (2586593686608,11636587),
  (2299632769728,10499202),
  (2023996026204,9378699),
  (1759837604940,8277019),
  (1507311654840,7196225),
  (1266572410740,6138503),
  (1037775283578,5106172),
  (821077751754,4101689),
  (616639407300,3127649),
  (424621955880,2186785),
  (245189216790,1281968),
  (78507122958,416207),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0)]

def cols (i : ℕ) := (subtotals[i]?.getD (0,0)).1
def fees (i : ℕ) := (subtotals[i]?.getD (0,0)).2

theorem read_sums (i : ℕ) (hi : i<41) :
    subtotal capacity i = cols i ∧ subtotal demand i = fees i := by
  interval_cases i
  · exact sum0
  · exact sum1
  · exact sum2
  · exact sum3
  · exact sum4
  · exact sum5
  · exact sum6
  · exact sum7
  · exact sum8
  · exact sum9
  · exact sum10
  · exact sum11
  · exact sum12
  · exact sum13
  · exact sum14
  · exact sum15
  · exact sum16
  · exact sum17
  · exact sum18
  · exact sum19
  · exact sum20
  · exact sum21
  · exact sum22
  · exact sum23
  · exact sum24
  · exact sum25
  · exact sum26
  · exact sum27
  · exact sum28
  · exact sum29
  · exact sum30
  · exact sum31
  · exact sum32
  · exact sum33
  · exact sum34
  · exact sum35
  · exact sum36
  · exact sum37
  · exact sum38
  · exact sum39
  · exact sum40

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<41 → subtotal g i = data i) :
    rows 120 33 g = loop data 41 := by
  unfold rows
  rw [show 120/3+1=41 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem join {a b c d : ℕ} (ha : a=c) (hb : b=d) (he : c=262144*d+4242506300) :
    a = 262144*b+4242506300 := by rw [ha,hb,he]

theorem surplus :
    heightSum 132102 (204*178305) = 262144 * bill 204 + 4242506300 := by
  have hc := table capacity cols (fun i hi => (read_sums i hi).1)
  have hf := table demand fees (fun i hi => (read_sums i hi).2)
  have ha := (col_rows (show 0 < 132102 by decide) (204*178305)).symm.trans hc
  have hb := (fee_rows 204).symm.trans hf
  exact join ha hb (by decide +kernel)

theorem small_pick {k ι : Type} [Field k] [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ vault pin msg 204 275 120 33 132102 (204*178305),F ≠ 0 := by
  apply pick_tile
  rewrite [hn,surplus]
  exact Nat.lt_add_of_pos_right (by decide)

end Pine71.Contact.JointSeed
end
end UnitJointTable

section UnitFourthRight
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed.FourthRight
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

/-- Retain the exponents with n + b + c + d ≤ 277. Decreasing the first
exponent preserves this inequality, as required by translation. -/
def topCap (n : ℕ) := 277-n

theorem top_anti : Antitone topCap := by
  intro i j hij
  unfold topCap
  omega

def offset (n : ℕ) := if n ≤ 185 then 0 else n-topCap n

def headroom (n g : ℕ) : Prop := n ≤ 185 ∨ g ≤ topCap n
instance : Decidable (headroom n m) := by unfold headroom; infer_instance

def tiles := (entries 221 92 25).filter
  (fun x => x 2 + x 3 ≤ 40 ∧ x 2+2*x 3 ≤ 51 ∧ headroom x.degree (x 1+x 2+x 3))

theorem tile : x ∈ tiles ↔ x.degree ≤ 221 ∧ ord x ≤ 92 ∧
    x 3 ≤ 25 ∧ x 2 + x 3 ≤ 40 ∧ x 2+2*x 3 ≤ 51 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,mem_filter,entry]
  tauto

def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  Tickets.Fourth.fee 92 25 40 51 (m-i) (x 0-i) (x 1) (x 2) (x 3)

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

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 221) (hw : b+2*c+3*d ≤ 92)
    (hd : d ≤ 25) (hc : c+d ≤ 40) (hR : c+2*d ≤ 51) (htop : headroom (a+b+c+d) (b+c+d)) : project α m ((unitJet α).raw h a b c d) ∈ targets α m := by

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
  have hs : ∀ h a b c d,b+2*c+3*d ≤ 92 → d ≤ 25 → c+d ≤ 40 → c+2*d ≤ 51 →
      h < Tickets.Fourth.fee 92 25 40 51 (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hc hR hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : headroom (i+a+b+c+d) (b+c+d) := by
          have : q ≤ 185 ∨ i = q-topCap q := by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq : q ≤ 221 := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ 221 by omega,hw,hd,hc,hR,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.Fourth.fee 92 25 40 51 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
      rw [heq,show offset q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.Fourth.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc hR
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 221) (hw : b+2*c+3*d ≤ 92)
    (hd : d ≤ 25) (hc : c+d ≤ 40) (hR : c+2*d ≤ 51) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d) ∈ targets α m := by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←inner_smul,map_smul]
    exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hd hc hR htop)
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

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ 221) (hw : b+2*c+3*d ≤ 92)
    (hd : d ≤ 25) (hc : c+d ≤ 40) (hR : c+2*d ≤ 51) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ 221) hw hd hc hR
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
  obtain ⟨ha,hw,hl,hc,hR,htop⟩ := tile.mp hx
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  rw [deg_eq] at htop
  change project α m (tube α β (monomial x P)) ∈ _
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
  have ht := shifted_times α β m ha hw hl hc hR htop (P*2^(x 2)*6^(x 3))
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

theorem collect_physical : collect k d n ≤ physical k 221 92 25 d n := by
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

end Pine71.Contact.JointSeed.FourthRight
end

set_option autoImplicit false

section JointRamp
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed.FourthRight
open Finset Koala73.Geometry.HalyardP16 Koala73.Geometry Koala73.PinePivot16
open scoped Classical

def baseFee (m b c d : ℕ) :=
  let s := 92-(b+2*c+3*d)
  let r := Tickets.Fourth.rateR (25-d) c (40-(c+d)) (51-(c+2*d))
  let f := Tickets.Fourth.rateF (25-d) c (40-(c+d)) (51-(c+2*d))
  let u := Tickets.Fourth.rateU b c s (25-d) (40-(c+d)) (51-(c+2*d))
  clippedRamp m (186-(b+c+d)) r f u

theorem base_eq (m b c d : ℕ) :
    baseFee m b c d = ∑ i ∈ range (186-(b+c+d)),Tickets.Fourth.fee 92 25 40 51 m i b c d := by
  dsimp only [baseFee]
  rw [clipped_eq _ _ _ _ _ (Tickets.Fourth.ordered ..)]
  refine sum_congr rfl fun i _ => ?_
  rw [Tickets.Fourth.fee,Tickets.Fourth.saved,Tickets.Fourth.reshape]

end Pine71.Contact.JointSeed.FourthRight
end
end JointRamp

section JointRows
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed.FourthRight
open Finset Koala73.Geometry.HalyardP16 Koala73.Geometry Koala73.PinePivot16
open scoped Classical

/-- Above degree 185 the edge n + b + c + d = 277 cuts each row once. -/
def tailLen (g : ℕ) := min (221-185) (92-g)
def clipped (row : ℕ → ℕ → ℕ → ℕ) (b c d : ℕ) :=
  if c+d ≤ 40 ∧ c+2*d ≤ 51 then row b c d else 0

theorem count_rows (F : Shape → ℕ) (row : ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ b c d, b+2*c+3*d ≤ 92 →
      row b c d = ∑ i ∈ range (186-(b+c+d)+tailLen (b+c+d)), F (vec i b c d)) :
    rows 92 25 (clipped row) = ∑ x ∈ tiles,F x := by
  rw [tiles,sum_filter]
  refine rows_eq fun b c d hw _ => ?_
  have h0 : ∀ a, (vec a b c d).degree = a+b+c+d := by intro a;rw [deg_eq];rfl
  have h1 : ∀ a, (vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3 = b+c+d := fun _ => rfl
  have h2 : ∀ a, (vec a b c d) 2+(vec a b c d) 3 = c+d := fun _ => rfl
  have h3 : ∀ a, (vec a b c d) 2+2*(vec a b c d) 3 = c+2*d := fun _ => rfl
  simp only [h0,h1,h2,h3,clipped,← and_assoc]
  by_cases hc : c+d ≤ 40 ∧ c+2*d ≤ 51
  · simp only [hc,true_and,ite_true,hs b c d hw]
    let t := 186-(b+c+d)+tailLen (b+c+d)
    have ht : t ≤ 221+1-(b+c+d) := by unfold t tailLen; omega
    have eq (i : ℕ) (hi : i < 221+1-(b+c+d)) :
        headroom (i+b+c+d) (b+c+d) ↔ i < t := by
      unfold t tailLen headroom topCap
      omega
    refine Eq.trans ?_ (sum_subset (range_mono ht) ?_)
    · refine sum_congr rfl fun i hi => ?_
      rw [ite_eq_left ((eq i ((mem_range.mp hi).trans_le ht)).mpr (mem_range.mp hi))]
    intro i hi hn
    rw [ite_eq_right (mt (eq i (mem_range.mp hi)).mp (mt mem_range.mpr hn))]
  simp only [hc,false_and,ite_false,sum_const_zero]

def rowArea (p q b c d : ℕ) :=
  ramp (q-(b+c+d)*p) p (186-(b+c+d)+tailLen (b+c+d))

theorem col_rows {p : ℕ} (hp : 0 < p) (q : ℕ) :
    rows 92 25 (clipped (rowArea p q)) = heightSum p q := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowArea,ramp_eq hp]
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
  let s := 92-(b+2*c+3*d)
  let r := Tickets.Fourth.rateR (25-d) c (40-(c+d)) (51-(c+2*d))
  let f := Tickets.Fourth.rateF (25-d) c (40-(c+d)) (51-(c+2*d))
  let u := Tickets.Fourth.rateU b c s (25-d) (40-(c+d)) (51-(c+2*d))
  reverseRamp (m+2*g) 277 (92-g) r f u -
    reverseRamp (m+2*g) 277 (92-g-tailLen g) r f u

theorem edge_eq (m b c d : ℕ) (hw : b+2*c+3*d ≤ 92) :
    edgeFee m b c d =
      ∑ j ∈ range (tailLen (b+c+d)), charge m (vec (186-(b+c+d)+j) b c d) := by
  let g := b+c+d
  let s := 92-(b+2*c+3*d)
  let r := Tickets.Fourth.rateR (25-d) c (40-(c+d)) (51-(c+2*d))
  let f := Tickets.Fourth.rateF (25-d) c (40-(c+d)) (51-(c+2*d))
  let u := Tickets.Fourth.rateU b c s (25-d) (40-(c+d)) (51-(c+2*d))
  change reverseRamp (m+2*g) 277 (92-g) r f u - reverseRamp (m+2*g) 277 (92-g-tailLen g) r f u = _
  have hr : r ≤ f := Tickets.Fourth.ordered ..
  have hlen : tailLen g ≤ 92-g := min_le_right ..
  rw [reverse_eq _ _ _ _ _ _ hr, reverse_eq _ _ _ _ _ _ hr, endSum _ hlen]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < tailLen g := mem_range.mp hj
  have hg : g ≤ 92 := by unfold g;omega
  let i := 92-g-1-j
  let a := 186-g+j
  have he : a+b+c+d=186+j := by unfold a g; omega
  have ho : offset (a+b+c+d) = 2*(186+j)-277 := by
    rw [offset,he,ite_eq_right (by omega),topCap]
    omega
  have hi : a - (2*(186+j)-277) = i := by unfold a i; omega
  have hg' : Tickets.Fourth.capGain i b c s (25-d) (40-(c+d)) (51-(c+2*d)) =
      min (min (3*i) (2*i+r)) (min (i+f+r) u) := by
    exact Tickets.Fourth.reshape ..
  rw [charge,deg_eq]
  change m+2*g+i-(277+min (min (3*i) (2*i+r)) (min (i+f+r) u)) =
    Tickets.Fourth.fee 92 25 40 51 (m-offset (a+b+c+d)) (a-offset (a+b+c+d)) b c d
  rw [ho,hi,Tickets.Fourth.fee,Tickets.Fourth.saved,hg']
  have hrel : 2*g+i+(2*(186+j)-277)+i=277 := by unfold i; omega
  generalize min (min (3*i) (2*i+r)) (min (i+f+r) u) = v
  omega

def rowBill (m b c d : ℕ) := baseFee m b c d + edgeFee m b c d

theorem fee_rows (m : ℕ) : rows 92 25 (clipped (rowBill m)) = bill m := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowBill,base_eq,edge_eq m b c d hw,sum_range_add]
  refine congrArg₂ Nat.add ?_ rfl
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [charge,deg_eq]
  change _ = Tickets.Fourth.fee 92 25 40 51 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
  rw [offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]

def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 25 then
    loop (fun c => loop (fun b => g b c d) (92-3*d-2*c+1)) ((92-3*d)/2+1) else 0
def capacity := clipped (rowArea 132102 (165*178305-132102))
def demand (m : ℕ) := clipped (rowBill m)

end Pine71.Contact.JointSeed.FourthRight
end
end JointRows
end UnitFourthRight

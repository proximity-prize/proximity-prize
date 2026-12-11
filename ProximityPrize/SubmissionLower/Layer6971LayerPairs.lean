import ProximityPrize.SubmissionLower.Layer6971HeightRay
import ProximityPrize.SubmissionLower.Layer6971IndexPrefix
import ProximityPrize.SubmissionLower.Layer6971PoleLayerTests
import ProximityPrize.SubmissionLower.Layer6971PolePhysical
import ProximityPrize.SubmissionLower.Z6969Pack0836

set_option Elab.async true
-- merged module: Layer6971LayerCard
section
set_option Elab.async true
namespace Koala6971.LayerCard
open K1_13 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_1 Finset
open Koala6971.TrimBank Koala6971.IndexCard
open scoped BigOperators

private noncomputable def w (a : Shape) (q : ℕ) (s : Slot a q) : ℕ := weight (exponent a q s)
private theorem bound (a : Shape) (q : ℕ) (s : Slot a q) : w a q s ≤ a.j := by
  have h := s.2.isLt
  have k := s.1.isLt
  simp only [Nat.lt_succ_iff,le_min_iff] at h k
  simp [w,weight,exponent]
  omega
private theorem slots (a : Shape) (q : ℕ) : Fintype.card (Slot a q)=count a.j a.t q := by
  rw [←grade_count]
  simp only [Slot,Fintype.card_sigma,Fintype.card_fin,gradeCount]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => min (q-k) (a.j-2*k)+1) _
private theorem max_sum (a : Shape) (q s : ℕ) :
    (∑ x : Slot a q, max s (w a q x)) = row a q s := by
  unfold row
  rw [Fintype.sum_sigma]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro l _
  simp [w,weight,exponent,Nat.add_comm]

def charge (a : Shape) (T q c : ℕ) : ℕ :=
  if q<a.j then count a.j a.t q*(T-q) else
    feeRow a q c + feeRow a q (T+c-q) - (count a.j a.t q*c + feeRow a q 0)

theorem card (a : Shape) (T q c : ℕ) (hc : c≤q)
    (small : q<a.j → c=0 ∧ a.j≤T-q) :
    Fintype.card (LayerTests a T q c) = charge a T q c := by
  classical
  change Fintype.card ((Σ x : Slot a q, Fin (w a q x-c)) ⊕
    (Σ x : Slot a q, Fin (T-(q+w a q x-c)))) = _
  simp only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,charge]
  split
  · rename_i h
    obtain ⟨rfl,hq⟩ := small h
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _x : Slot a q, (T - q) := by
        apply sum_congr rfl
        intro x _
        have := bound a q x
        omega
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, slots]
  · rename_i h
    have full : ∀ s, row a q s=feeRow a q s := fun s =>
      (row_eq a q s (by omega)).trans (feeRow_eq ..)
    have eq : ∀ x : Slot a q,
        ((w a q x-c)+(T-(q+w a q x-c)))+(c+w a q x) =
          max c (w a q x)+max (T+c-q) (w a q x) := by
      intro x
      omega
    have tot := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => eq x)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      slots, max_sum, full] at tot
    have wsum : (∑ x : Slot a q, w a q x) = feeRow a q 0 := by
      simpa using (max_sum a q 0).trans (full 0)
    rw [wsum] at tot
    omega

def cdf (J n : ℕ) := ((min (J+1) n +1)^2)/4
def locate (J T q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, l, _ => l
  | n+1, l, r =>
    if l≥r then l else
    let m := (l+r)/2
    if cdf J (J+1) - cdf J (m+1) ≤ cdf J (T+m+1-q) then locate J T q n l m
    else locate J T q n (m+1) r
def center (a : Shape) (T q : ℕ) :=
  if q<a.j then 0 else min q (locate a.j T q 12 0 a.j)
theorem center_le (a : Shape) (T q : ℕ) : center a T q≤q := by
  unfold center; split
  · omega
  · exact min_le_left .. 
def cost (a : Shape) (u C : ℕ) := sumN (fun q =>
    charge a (a.b+a.j-u) q (center a (a.b+a.j-u) q)*(C+1+(a.b-q))) (a.b+1)
theorem debit (a : Shape) (u C : ℕ) (hu : u+a.j≤a.b) :
    Koala6971.PoleRanks.testDebit a C (fun q => LayerTests a (a.b+a.j-u) q.val (center a (a.b+a.j-u) q.val)) =
      cost a u C := by
  unfold Koala6971.PoleRanks.testDebit cost
  rw [sumN_eq,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro q _
  rw [card _ _ _ _ (center_le ..) (fun h => ⟨by simp [center,h],by omega⟩)]

end Koala6971.LayerCard
#print axioms Koala6971.LayerCard.debit

end

-- merged module: Layer6971LayerPhysical
section
set_option Elab.async true
namespace Koala6971.TrimBank
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1 K1_13_4_2_3_1
open Koala6971.PolePower (Clearing)
open scoped Polynomial BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000

theorem layer_physical {Γ s} (b : Bank) (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (W : Window b P.H.natDegree) (u t n : ℕ) (hu : u≤b.box.b+b.box.j)
    (huFull : u+b.box.j ≤ b.box.b)
    (hC : W.seed=24400 ∨ W.seed=35200)
    (cut : P0_9_4_1.cut b+(b.box.b+b.box.j)*P.H.natDegree-W.loss ≤
      t+(b.box.b+b.box.j-u)*P.H.natDegree)
    (enough : n + 262144*((W.seed+1)*b.nodeRank) + P.H.natDegree*LayerCard.cost b.box u W.seed ≤
       (W.seed+1)*moment b.box.b (P0_9_4_1.rawBase b+2300*P.H.natDegree-W.loss) 1 (131071+P.H.natDegree) 0) :
    ∃ f : Fin n → PhysicalRow, LinearIndependent Geom f ∧
      ∀ i, Source w P L b.box t (f i) ∧ seedDegree (f i)≤W.seed := by
  classical
  obtain ⟨V,hV,fit,dimV⟩ := ambient W
  letI : Module.Finite Geom V := hV
  have clear : Clearing b.box W.seed V := by
    intro α N D hd hn he
    rcases hC with hc|hc
    · rw [hc]
      obtain ⟨v,hv⟩ := Low6969FatBank24000Seed.proof27 b.box α N D hd hn he
      exact ⟨v,fun F m => hv F (by simpa only [Low6969FatBank24000.Caps27,Low6969FatBank24000.seedCap, hc] using (fit F m).1)⟩
    · rw [hc]
      obtain ⟨v,hv⟩ := Low6969FatBank32000Seed.proof27 b.box α N D hd hn he
      exact ⟨v,fun F m => hv F (by simpa only [Low6969FatBank32000.Caps27,Low6969FatBank32000.seedCap, hc] using (fit F m).1)⟩
  have nodeBound (i : I) : codimIn V (contactAt (embed (node i)) (embed (w i))) ≤ (W.seed+1)*b.nodeRank := by
    rcases hC with hc|hc
    · rw [hc]
      exact Low6969FatBank24000Seed.contact_bound27 b _ _ _ hV (fun F m => by simpa only [Low6969FatBank24000.Caps27, Low6969FatBank24000.seedCap,hc] using (fit F m).1)
    · rw [hc]
      exact Low6969FatBank32000Seed.contact_bound27 b _ _ _ hV (fun F m => by simpa only [Low6969FatBank32000.Caps27, Low6969FatBank32000.seedCap,hc] using (fit F m).1)
  refine PoleRanks.rank P L b.box w u W.seed t n _ hu V (fun q => LayerTests b.box (b.box.b+b.box.j-u) q.val (LayerCard.center b.box (b.box.b+b.box.j-u) q.val))
    (fun α => layer_tests b.box α (b.box.b+b.box.j-u) (Nat.sub_le ..) (LayerCard.center b.box _) (LayerCard.center_le b.box _)) clear ?_ nodeBound ?_
  · intro F m
    have h := fit F m
    exact ⟨h.1.1,h.1.2,fun e he => (h.2 e he).trans cut⟩
  · rw [dimV,volume W,LayerCard.debit _ _ _ huFull]
    exact enough
end
end Koala6971.TrimBank
#print axioms Koala6971.TrimBank.layer_physical

end

-- merged module: Layer6971MomentLinear
section
set_option Elab.async true
namespace Koala6971.TrimBank
open K1_13_4_2 K1_13_4_2_1
open scoped BigOperators
set_option maxRecDepth 40000
theorem moment_linear (B c d : ℕ) :
    moment B c 1 d 0 = c*moment B 1 0 0 0 + moment B 0 1 0 0 + d*moment B 0 0 1 0 := by
  unfold moment jetSum
  simp only [zero_mul,one_mul,zero_add,add_zero,Finset.mul_sum,Finset.sum_add_distrib,mul_one]

theorem affine6789 (c d : ℕ) : moment 6789 c 1 d 0 = c*7471877640+11163118756200+d*21213217036380 := by
  rw [moment_linear,
    moment_eq 6789 1 0 0 0 7471877640 (by decide) (by decide +kernel),
    moment_eq 6789 0 1 0 0 11163118756200 (by decide) (by decide +kernel),
    moment_eq 6789 0 0 1 0 21213217036380 (by decide) (by decide +kernel)]

theorem affine6820 (c d : ℕ) : moment 6820 c 1 d 0 = c*7512946471+11226084124875+d*21445461275685 := by
  rw [moment_linear,
    moment_eq 6820 1 0 0 0 7512946471 (by decide) (by decide +kernel),
    moment_eq 6820 0 1 0 0 11226084124875 (by decide) (by decide +kernel),
    moment_eq 6820 0 0 1 0 21445461275685 (by decide) (by decide +kernel)]

end Koala6971.TrimBank
#print axioms Koala6971.TrimBank.affine6820

end

-- merged module: Layer6971LayerBanks
section
set_option Elab.async true
namespace Koala6971.TrimBank
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
private def body6789 (q : ℕ) := LayerCard.charge (Bank.first).box (6789+2300-2639) q (LayerCard.center (Bank.first).box (6789+2300-2639) q)*(24401+(6789-q))
private theorem lay6789block0 : sumN (fun q => body6789 (0+q)) 56=6159618917802 := by decide +kernel
private theorem lay6789block1 : sumN (fun q => body6789 (56+q)) 56=41464127014170 := by decide +kernel
private theorem lay6789block2 : sumN (fun q => body6789 (112+q)) 56=110430894475146 := by decide +kernel
private theorem lay6789block3 : sumN (fun q => body6789 (168+q)) 56=211962657078522 := by decide +kernel
private theorem lay6789block4 : sumN (fun q => body6789 (224+q)) 56=344968759383402 := by decide +kernel
private theorem lay6789block5 : sumN (fun q => body6789 (280+q)) 56=508365154730202 := by decide +kernel
private theorem lay6789block6 : sumN (fun q => body6789 (336+q)) 56=701074405240650 := by decide +kernel
private theorem lay6789block7 : sumN (fun q => body6789 (392+q)) 56=922025681817786 := by decide +kernel
private theorem lay6789block8 : sumN (fun q => body6789 (448+q)) 56=1170154764145962 := by decide +kernel
private theorem lay6789block9 : sumN (fun q => body6789 (504+q)) 56=1444404040690842 := by decide +kernel
private theorem lay6789block10 : sumN (fun q => body6789 (560+q)) 56=1743722508699402 := by decide +kernel
private theorem lay6789block11 : sumN (fun q => body6789 (616+q)) 56=2067065774199930 := by decide +kernel
private theorem lay6789block12 : sumN (fun q => body6789 (672+q)) 56=2413396052002026 := by decide +kernel
private theorem lay6789block13 : sumN (fun q => body6789 (728+q)) 56=2781682165696602 := by decide +kernel
private theorem lay6789block14 : sumN (fun q => body6789 (784+q)) 56=3170899547655882 := by decide +kernel
private theorem lay6789block15 : sumN (fun q => body6789 (840+q)) 56=3580030239033402 := by decide +kernel
private theorem lay6789block16 : sumN (fun q => body6789 (896+q)) 56=4008062889764010 := by decide +kernel
private theorem lay6789block17 : sumN (fun q => body6789 (952+q)) 56=4453992758563866 := by decide +kernel
private theorem lay6789block18 : sumN (fun q => body6789 (1008+q)) 56=4916821712930442 := by decide +kernel
private theorem lay6789block19 : sumN (fun q => body6789 (1064+q)) 56=5395558229142522 := by decide +kernel
private theorem lay6789block20 : sumN (fun q => body6789 (1120+q)) 56=5888289927841932 := by decide +kernel
private theorem lay6789block21 : sumN (fun q => body6789 (1176+q)) 56=6368886658006614 := by decide +kernel
private theorem lay6789block22 : sumN (fun q => body6789 (1232+q)) 56=6809971195300518 := by decide +kernel
private theorem lay6789block23 : sumN (fun q => body6789 (1288+q)) 56=7211205834188790 := by decide +kernel
private theorem lay6789block24 : sumN (fun q => body6789 (1344+q)) 56=7573684888544838 := by decide +kernel
private theorem lay6789block25 : sumN (fun q => body6789 (1400+q)) 56=7898496063460758 := by decide +kernel
private theorem lay6789block26 : sumN (fun q => body6789 (1456+q)) 56=8186720455247334 := by decide +kernel
private theorem lay6789block27 : sumN (fun q => body6789 (1512+q)) 56=8439432551434038 := by decide +kernel
private theorem lay6789block28 : sumN (fun q => body6789 (1568+q)) 56=8657700230769030 := by decide +kernel
private theorem lay6789block29 : sumN (fun q => body6789 (1624+q)) 56=8842584763219158 := by decide +kernel
private theorem lay6789block30 : sumN (fun q => body6789 (1680+q)) 56=8995140809969958 := by decide +kernel
private theorem lay6789block31 : sumN (fun q => body6789 (1736+q)) 56=9116416423425654 := by decide +kernel
private theorem lay6789block32 : sumN (fun q => body6789 (1792+q)) 56=9207453047209158 := by decide +kernel
private theorem lay6789block33 : sumN (fun q => body6789 (1848+q)) 56=9269285516162070 := by decide +kernel
private theorem lay6789block34 : sumN (fun q => body6789 (1904+q)) 56=9302942056344678 := by decide +kernel
private theorem lay6789block35 : sumN (fun q => body6789 (1960+q)) 56=9309444285035958 := by decide +kernel
private theorem lay6789block36 : sumN (fun q => body6789 (2016+q)) 56=9289807210733574 := by decide +kernel
private theorem lay6789block37 : sumN (fun q => body6789 (2072+q)) 56=9245039233153878 := by decide +kernel
private theorem lay6789block38 : sumN (fun q => body6789 (2128+q)) 56=9176142143231910 := by decide +kernel
private theorem lay6789block39 : sumN (fun q => body6789 (2184+q)) 56=9084111123121398 := by decide +kernel
private theorem lay6789block40 : sumN (fun q => body6789 (2240+q)) 56=8969934746194758 := by decide +kernel
private theorem lay6789block41 : sumN (fun q => body6789 (2296+q)) 56=8837216364099889 := by decide +kernel
private theorem lay6789block42 : sumN (fun q => body6789 (2352+q)) 56=8700379496513684 := by decide +kernel
private theorem lay6789block43 : sumN (fun q => body6789 (2408+q)) 56=8564005541414484 := by decide +kernel
private theorem lay6789block44 : sumN (fun q => body6789 (2464+q)) 56=8428096898820116 := by decide +kernel
private theorem lay6789block45 : sumN (fun q => body6789 (2520+q)) 56=8292653568730580 := by decide +kernel
private theorem lay6789block46 : sumN (fun q => body6789 (2576+q)) 56=8157675551145876 := by decide +kernel
private theorem lay6789block47 : sumN (fun q => body6789 (2632+q)) 56=8023162846066004 := by decide +kernel
private theorem lay6789block48 : sumN (fun q => body6789 (2688+q)) 56=7889115453490964 := by decide +kernel
private theorem lay6789block49 : sumN (fun q => body6789 (2744+q)) 56=7755533373420756 := by decide +kernel
private theorem lay6789block50 : sumN (fun q => body6789 (2800+q)) 56=7622416605855380 := by decide +kernel
private theorem lay6789block51 : sumN (fun q => body6789 (2856+q)) 56=7489765150794836 := by decide +kernel
private theorem lay6789block52 : sumN (fun q => body6789 (2912+q)) 56=7357579008239124 := by decide +kernel
private theorem lay6789block53 : sumN (fun q => body6789 (2968+q)) 56=7225858178188244 := by decide +kernel
private theorem lay6789block54 : sumN (fun q => body6789 (3024+q)) 56=7094602660642196 := by decide +kernel
private theorem lay6789block55 : sumN (fun q => body6789 (3080+q)) 56=6963812455600980 := by decide +kernel
private theorem lay6789block56 : sumN (fun q => body6789 (3136+q)) 56=6833487563064596 := by decide +kernel
private theorem lay6789block57 : sumN (fun q => body6789 (3192+q)) 56=6703627983033044 := by decide +kernel
private theorem lay6789block58 : sumN (fun q => body6789 (3248+q)) 56=6574233715506324 := by decide +kernel
private theorem lay6789block59 : sumN (fun q => body6789 (3304+q)) 56=6445304760484436 := by decide +kernel
private theorem lay6789block60 : sumN (fun q => body6789 (3360+q)) 56=6316841117967380 := by decide +kernel
private theorem lay6789block61 : sumN (fun q => body6789 (3416+q)) 56=6188842787955156 := by decide +kernel
private theorem lay6789block62 : sumN (fun q => body6789 (3472+q)) 56=6061309770447764 := by decide +kernel
private theorem lay6789block63 : sumN (fun q => body6789 (3528+q)) 56=5934242065445204 := by decide +kernel
private theorem lay6789block64 : sumN (fun q => body6789 (3584+q)) 56=5807639672947476 := by decide +kernel
private theorem lay6789block65 : sumN (fun q => body6789 (3640+q)) 56=5681502592954580 := by decide +kernel
private theorem lay6789block66 : sumN (fun q => body6789 (3696+q)) 56=5555830825466516 := by decide +kernel
private theorem lay6789block67 : sumN (fun q => body6789 (3752+q)) 56=5430624370483284 := by decide +kernel
private theorem lay6789block68 : sumN (fun q => body6789 (3808+q)) 56=5305883228004884 := by decide +kernel
private theorem lay6789block69 : sumN (fun q => body6789 (3864+q)) 56=5181607398031316 := by decide +kernel
private theorem lay6789block70 : sumN (fun q => body6789 (3920+q)) 56=5057796880562580 := by decide +kernel
private theorem lay6789block71 : sumN (fun q => body6789 (3976+q)) 56=4934451675598676 := by decide +kernel
private theorem lay6789block72 : sumN (fun q => body6789 (4032+q)) 56=4811571783139604 := by decide +kernel
private theorem lay6789block73 : sumN (fun q => body6789 (4088+q)) 56=4689157203185364 := by decide +kernel
private theorem lay6789block74 : sumN (fun q => body6789 (4144+q)) 56=4567211735408911 := by decide +kernel
private theorem lay6789block75 : sumN (fun q => body6789 (4200+q)) 56=4445792894212169 := by decide +kernel
private theorem lay6789block76 : sumN (fun q => body6789 (4256+q)) 56=4325016702578725 := by decide +kernel
private theorem lay6789block77 : sumN (fun q => body6789 (4312+q)) 56=4204997618304857 := by decide +kernel
private theorem lay6789block78 : sumN (fun q => body6789 (4368+q)) 56=4085841793237426 := by decide +kernel
private theorem lay6789block79 : sumN (fun q => body6789 (4424+q)) 56=3967647830959227 := by decide +kernel
private theorem lay6789block80 : sumN (fun q => body6789 (4480+q)) 56=3850507431862779 := by decide +kernel
private theorem lay6789block81 : sumN (fun q => body6789 (4536+q)) 56=3734505993500769 := by decide +kernel
private theorem lay6789block82 : sumN (fun q => body6789 (4592+q)) 56=3619723084022166 := by decide +kernel
private theorem lay6789block83 : sumN (fun q => body6789 (4648+q)) 56=3506232863613790 := by decide +kernel
private theorem lay6789block84 : sumN (fun q => body6789 (4704+q)) 56=3394104489376751 := by decide +kernel
private theorem lay6789block85 : sumN (fun q => body6789 (4760+q)) 56=3283402434162023 := by decide +kernel
private theorem lay6789block86 : sumN (fun q => body6789 (4816+q)) 56=3174186780125660 := by decide +kernel
private theorem lay6789block87 : sumN (fun q => body6789 (4872+q)) 56=3066513492494630 := by decide +kernel
private theorem lay6789block88 : sumN (fun q => body6789 (4928+q)) 56=2960434667142760 := by decide +kernel
private theorem lay6789block89 : sumN (fun q => body6789 (4984+q)) 56=2855998709550231 := by decide +kernel
private theorem lay6789block90 : sumN (fun q => body6789 (5040+q)) 56=2753250573486058 := by decide +kernel
private theorem lay6789block91 : sumN (fun q => body6789 (5096+q)) 56=2652231890392057 := by decide +kernel
private theorem lay6789block92 : sumN (fun q => body6789 (5152+q)) 56=2552981154093192 := by decide +kernel
private theorem lay6789block93 : sumN (fun q => body6789 (5208+q)) 56=2455533866757446 := by decide +kernel
private theorem lay6789block94 : sumN (fun q => body6789 (5264+q)) 56=2359922663160683 := by decide +kernel
private theorem lay6789block95 : sumN (fun q => body6789 (5320+q)) 56=2266177414663416 := by decide +kernel
private theorem lay6789block96 : sumN (fun q => body6789 (5376+q)) 56=2174325371392506 := by decide +kernel
private theorem lay6789block97 : sumN (fun q => body6789 (5432+q)) 56=2084391255035842 := by decide +kernel
private theorem lay6789block98 : sumN (fun q => body6789 (5488+q)) 56=1996397327805447 := by decide +kernel
private theorem lay6789block99 : sumN (fun q => body6789 (5544+q)) 56=1910363498586146 := by decide +kernel
private theorem lay6789block100 : sumN (fun q => body6789 (5600+q)) 56=1826307417376607 := by decide +kernel
private theorem lay6789block101 : sumN (fun q => body6789 (5656+q)) 56=1744244512690558 := by decide +kernel
private theorem lay6789block102 : sumN (fun q => body6789 (5712+q)) 56=1664188099671518 := by decide +kernel
private theorem lay6789block103 : sumN (fun q => body6789 (5768+q)) 56=1586149397828930 := by decide +kernel
private theorem lay6789block104 : sumN (fun q => body6789 (5824+q)) 56=1510137634390407 := by decide +kernel
private theorem lay6789block105 : sumN (fun q => body6789 (5880+q)) 56=1436160064991034 := by decide +kernel
private theorem lay6789block106 : sumN (fun q => body6789 (5936+q)) 56=1364222051255489 := by decide +kernel
private theorem lay6789block107 : sumN (fun q => body6789 (5992+q)) 56=1294327068719086 := by decide +kernel
private theorem lay6789block108 : sumN (fun q => body6789 (6048+q)) 56=1226476801786223 := by decide +kernel
private theorem lay6789block109 : sumN (fun q => body6789 (6104+q)) 56=1160671125123349 := by decide +kernel
private theorem lay6789block110 : sumN (fun q => body6789 (6160+q)) 56=1096908198873310 := by decide +kernel
private theorem lay6789block111 : sumN (fun q => body6789 (6216+q)) 56=1035184443302490 := by decide +kernel
private theorem lay6789block112 : sumN (fun q => body6789 (6272+q)) 56=975494631869819 := by decide +kernel
private theorem lay6789block113 : sumN (fun q => body6789 (6328+q)) 56=917831843245700 := by decide +kernel
private theorem lay6789block114 : sumN (fun q => body6789 (6384+q)) 56=862187581058332 := by decide +kernel
private theorem lay6789block115 : sumN (fun q => body6789 (6440+q)) 56=808551689445458 := by decide +kernel
private theorem lay6789block116 : sumN (fun q => body6789 (6496+q)) 56=756912518354242 := by decide +kernel
private theorem lay6789block117 : sumN (fun q => body6789 (6552+q)) 56=707256726978796 := by decide +kernel
private theorem lay6789block118 : sumN (fun q => body6789 (6608+q)) 56=659569524045559 := by decide +kernel
private theorem lay6789block119 : sumN (fun q => body6789 (6664+q)) 56=613834551736080 := by decide +kernel
private theorem lay6789block120 : sumN (fun q => body6789 (6720+q)) 56=570033931592830 := by decide +kernel
private theorem lay6789block121 : sumN (fun q => body6789 (6776+q)) 14=135889491613345 := by decide +kernel
theorem layerFee6789 : LayerCard.cost (Bank.first).box 2639 24400 = 544950992532954698 := by
  change sumN body6789 6790 = _
  rw [show (6790:ℕ)=6776+14 by decide,sumN_add,lay6789block121]
  rw [show (6776:ℕ)=6720+56 by decide,sumN_add,lay6789block120]
  rw [show (6720:ℕ)=6664+56 by decide,sumN_add,lay6789block119]
  rw [show (6664:ℕ)=6608+56 by decide,sumN_add,lay6789block118]
  rw [show (6608:ℕ)=6552+56 by decide,sumN_add,lay6789block117]
  rw [show (6552:ℕ)=6496+56 by decide,sumN_add,lay6789block116]
  rw [show (6496:ℕ)=6440+56 by decide,sumN_add,lay6789block115]
  rw [show (6440:ℕ)=6384+56 by decide,sumN_add,lay6789block114]
  rw [show (6384:ℕ)=6328+56 by decide,sumN_add,lay6789block113]
  rw [show (6328:ℕ)=6272+56 by decide,sumN_add,lay6789block112]
  rw [show (6272:ℕ)=6216+56 by decide,sumN_add,lay6789block111]
  rw [show (6216:ℕ)=6160+56 by decide,sumN_add,lay6789block110]
  rw [show (6160:ℕ)=6104+56 by decide,sumN_add,lay6789block109]
  rw [show (6104:ℕ)=6048+56 by decide,sumN_add,lay6789block108]
  rw [show (6048:ℕ)=5992+56 by decide,sumN_add,lay6789block107]
  rw [show (5992:ℕ)=5936+56 by decide,sumN_add,lay6789block106]
  rw [show (5936:ℕ)=5880+56 by decide,sumN_add,lay6789block105]
  rw [show (5880:ℕ)=5824+56 by decide,sumN_add,lay6789block104]
  rw [show (5824:ℕ)=5768+56 by decide,sumN_add,lay6789block103]
  rw [show (5768:ℕ)=5712+56 by decide,sumN_add,lay6789block102]
  rw [show (5712:ℕ)=5656+56 by decide,sumN_add,lay6789block101]
  rw [show (5656:ℕ)=5600+56 by decide,sumN_add,lay6789block100]
  rw [show (5600:ℕ)=5544+56 by decide,sumN_add,lay6789block99]
  rw [show (5544:ℕ)=5488+56 by decide,sumN_add,lay6789block98]
  rw [show (5488:ℕ)=5432+56 by decide,sumN_add,lay6789block97]
  rw [show (5432:ℕ)=5376+56 by decide,sumN_add,lay6789block96]
  rw [show (5376:ℕ)=5320+56 by decide,sumN_add,lay6789block95]
  rw [show (5320:ℕ)=5264+56 by decide,sumN_add,lay6789block94]
  rw [show (5264:ℕ)=5208+56 by decide,sumN_add,lay6789block93]
  rw [show (5208:ℕ)=5152+56 by decide,sumN_add,lay6789block92]
  rw [show (5152:ℕ)=5096+56 by decide,sumN_add,lay6789block91]
  rw [show (5096:ℕ)=5040+56 by decide,sumN_add,lay6789block90]
  rw [show (5040:ℕ)=4984+56 by decide,sumN_add,lay6789block89]
  rw [show (4984:ℕ)=4928+56 by decide,sumN_add,lay6789block88]
  rw [show (4928:ℕ)=4872+56 by decide,sumN_add,lay6789block87]
  rw [show (4872:ℕ)=4816+56 by decide,sumN_add,lay6789block86]
  rw [show (4816:ℕ)=4760+56 by decide,sumN_add,lay6789block85]
  rw [show (4760:ℕ)=4704+56 by decide,sumN_add,lay6789block84]
  rw [show (4704:ℕ)=4648+56 by decide,sumN_add,lay6789block83]
  rw [show (4648:ℕ)=4592+56 by decide,sumN_add,lay6789block82]
  rw [show (4592:ℕ)=4536+56 by decide,sumN_add,lay6789block81]
  rw [show (4536:ℕ)=4480+56 by decide,sumN_add,lay6789block80]
  rw [show (4480:ℕ)=4424+56 by decide,sumN_add,lay6789block79]
  rw [show (4424:ℕ)=4368+56 by decide,sumN_add,lay6789block78]
  rw [show (4368:ℕ)=4312+56 by decide,sumN_add,lay6789block77]
  rw [show (4312:ℕ)=4256+56 by decide,sumN_add,lay6789block76]
  rw [show (4256:ℕ)=4200+56 by decide,sumN_add,lay6789block75]
  rw [show (4200:ℕ)=4144+56 by decide,sumN_add,lay6789block74]
  rw [show (4144:ℕ)=4088+56 by decide,sumN_add,lay6789block73]
  rw [show (4088:ℕ)=4032+56 by decide,sumN_add,lay6789block72]
  rw [show (4032:ℕ)=3976+56 by decide,sumN_add,lay6789block71]
  rw [show (3976:ℕ)=3920+56 by decide,sumN_add,lay6789block70]
  rw [show (3920:ℕ)=3864+56 by decide,sumN_add,lay6789block69]
  rw [show (3864:ℕ)=3808+56 by decide,sumN_add,lay6789block68]
  rw [show (3808:ℕ)=3752+56 by decide,sumN_add,lay6789block67]
  rw [show (3752:ℕ)=3696+56 by decide,sumN_add,lay6789block66]
  rw [show (3696:ℕ)=3640+56 by decide,sumN_add,lay6789block65]
  rw [show (3640:ℕ)=3584+56 by decide,sumN_add,lay6789block64]
  rw [show (3584:ℕ)=3528+56 by decide,sumN_add,lay6789block63]
  rw [show (3528:ℕ)=3472+56 by decide,sumN_add,lay6789block62]
  rw [show (3472:ℕ)=3416+56 by decide,sumN_add,lay6789block61]
  rw [show (3416:ℕ)=3360+56 by decide,sumN_add,lay6789block60]
  rw [show (3360:ℕ)=3304+56 by decide,sumN_add,lay6789block59]
  rw [show (3304:ℕ)=3248+56 by decide,sumN_add,lay6789block58]
  rw [show (3248:ℕ)=3192+56 by decide,sumN_add,lay6789block57]
  rw [show (3192:ℕ)=3136+56 by decide,sumN_add,lay6789block56]
  rw [show (3136:ℕ)=3080+56 by decide,sumN_add,lay6789block55]
  rw [show (3080:ℕ)=3024+56 by decide,sumN_add,lay6789block54]
  rw [show (3024:ℕ)=2968+56 by decide,sumN_add,lay6789block53]
  rw [show (2968:ℕ)=2912+56 by decide,sumN_add,lay6789block52]
  rw [show (2912:ℕ)=2856+56 by decide,sumN_add,lay6789block51]
  rw [show (2856:ℕ)=2800+56 by decide,sumN_add,lay6789block50]
  rw [show (2800:ℕ)=2744+56 by decide,sumN_add,lay6789block49]
  rw [show (2744:ℕ)=2688+56 by decide,sumN_add,lay6789block48]
  rw [show (2688:ℕ)=2632+56 by decide,sumN_add,lay6789block47]
  rw [show (2632:ℕ)=2576+56 by decide,sumN_add,lay6789block46]
  rw [show (2576:ℕ)=2520+56 by decide,sumN_add,lay6789block45]
  rw [show (2520:ℕ)=2464+56 by decide,sumN_add,lay6789block44]
  rw [show (2464:ℕ)=2408+56 by decide,sumN_add,lay6789block43]
  rw [show (2408:ℕ)=2352+56 by decide,sumN_add,lay6789block42]
  rw [show (2352:ℕ)=2296+56 by decide,sumN_add,lay6789block41]
  rw [show (2296:ℕ)=2240+56 by decide,sumN_add,lay6789block40]
  rw [show (2240:ℕ)=2184+56 by decide,sumN_add,lay6789block39]
  rw [show (2184:ℕ)=2128+56 by decide,sumN_add,lay6789block38]
  rw [show (2128:ℕ)=2072+56 by decide,sumN_add,lay6789block37]
  rw [show (2072:ℕ)=2016+56 by decide,sumN_add,lay6789block36]
  rw [show (2016:ℕ)=1960+56 by decide,sumN_add,lay6789block35]
  rw [show (1960:ℕ)=1904+56 by decide,sumN_add,lay6789block34]
  rw [show (1904:ℕ)=1848+56 by decide,sumN_add,lay6789block33]
  rw [show (1848:ℕ)=1792+56 by decide,sumN_add,lay6789block32]
  rw [show (1792:ℕ)=1736+56 by decide,sumN_add,lay6789block31]
  rw [show (1736:ℕ)=1680+56 by decide,sumN_add,lay6789block30]
  rw [show (1680:ℕ)=1624+56 by decide,sumN_add,lay6789block29]
  rw [show (1624:ℕ)=1568+56 by decide,sumN_add,lay6789block28]
  rw [show (1568:ℕ)=1512+56 by decide,sumN_add,lay6789block27]
  rw [show (1512:ℕ)=1456+56 by decide,sumN_add,lay6789block26]
  rw [show (1456:ℕ)=1400+56 by decide,sumN_add,lay6789block25]
  rw [show (1400:ℕ)=1344+56 by decide,sumN_add,lay6789block24]
  rw [show (1344:ℕ)=1288+56 by decide,sumN_add,lay6789block23]
  rw [show (1288:ℕ)=1232+56 by decide,sumN_add,lay6789block22]
  rw [show (1232:ℕ)=1176+56 by decide,sumN_add,lay6789block21]
  rw [show (1176:ℕ)=1120+56 by decide,sumN_add,lay6789block20]
  rw [show (1120:ℕ)=1064+56 by decide,sumN_add,lay6789block19]
  rw [show (1064:ℕ)=1008+56 by decide,sumN_add,lay6789block18]
  rw [show (1008:ℕ)=952+56 by decide,sumN_add,lay6789block17]
  rw [show (952:ℕ)=896+56 by decide,sumN_add,lay6789block16]
  rw [show (896:ℕ)=840+56 by decide,sumN_add,lay6789block15]
  rw [show (840:ℕ)=784+56 by decide,sumN_add,lay6789block14]
  rw [show (784:ℕ)=728+56 by decide,sumN_add,lay6789block13]
  rw [show (728:ℕ)=672+56 by decide,sumN_add,lay6789block12]
  rw [show (672:ℕ)=616+56 by decide,sumN_add,lay6789block11]
  rw [show (616:ℕ)=560+56 by decide,sumN_add,lay6789block10]
  rw [show (560:ℕ)=504+56 by decide,sumN_add,lay6789block9]
  rw [show (504:ℕ)=448+56 by decide,sumN_add,lay6789block8]
  rw [show (448:ℕ)=392+56 by decide,sumN_add,lay6789block7]
  rw [show (392:ℕ)=336+56 by decide,sumN_add,lay6789block6]
  rw [show (336:ℕ)=280+56 by decide,sumN_add,lay6789block5]
  rw [show (280:ℕ)=224+56 by decide,sumN_add,lay6789block4]
  rw [show (224:ℕ)=168+56 by decide,sumN_add,lay6789block3]
  rw [show (168:ℕ)=112+56 by decide,sumN_add,lay6789block2]
  rw [show (112:ℕ)=56+56 by decide,sumN_add,lay6789block1]
  rw [show (56:ℕ)=0+56 by decide,sumN_add,lay6789block0]
  rfl
theorem firstLayer2308 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (hh : P.H.natDegree ≤ 2308) : Low6969Fat.HasRank27 w P L (Bank.first).box 894162071 1 := by
  let h := P.H.natDegree
  let loss := 895338645+2639*h-894162071
  have room : loss ≤ P0_9_4_1.rawBase .first+2300*h := by
    change 895338645+2639*h-894162071≤5497627+2300*h
    omega
  let W : Window .first h := ⟨loss,24400,by decide,room⟩
  have rwBase : P0_9_4_1.rawBase .first+2300*h-W.loss = 4321053-339*h := by
    change 5497627+2300*h-(895338645+2639*h-894162071) = _
    omega
  apply layer_physical .first w P L W 2639 894162071 1 (by decide) (by decide) (by dsimp [W]; decide)
  · change 895338645+9089*h-(895338645+2639*h-894162071) ≤ 894162071+6450*h
    omega
  · change 1+262144*((24400+1)*10697571688375)+h*LayerCard.cost (Bank.first).box 2639 24400 ≤
      (24400+1)*moment 6789 (P0_9_4_1.rawBase .first+2300*h-W.loss) 1 (131071+h) 0
    rw [rwBase,layerFee6789,affine6789]
    change h≤2308 at hh
    omega
theorem firstLayer2329 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (hh : P.H.natDegree ≤ 2329) : Low6969Fat.HasRank27 w P L (Bank.first).box 894172337 1 := by
  let h := P.H.natDegree
  let loss := 895338645+2639*h-894172337
  have room : loss ≤ P0_9_4_1.rawBase .first+2300*h := by
    change 895338645+2639*h-894172337≤5497627+2300*h
    omega
  let W : Window .first h := ⟨loss,24400,by decide,room⟩
  have rwBase : P0_9_4_1.rawBase .first+2300*h-W.loss = 4331319-339*h := by
    change 5497627+2300*h-(895338645+2639*h-894172337) = _
    omega
  apply layer_physical .first w P L W 2639 894172337 1 (by decide) (by decide) (by dsimp [W]; decide)
  · change 895338645+9089*h-(895338645+2639*h-894172337) ≤ 894172337+6450*h
    omega
  · change 1+262144*((24400+1)*10697571688375)+h*LayerCard.cost (Bank.first).box 2639 24400 ≤
      (24400+1)*moment 6789 (P0_9_4_1.rawBase .first+2300*h-W.loss) 1 (131071+h) 0
    rw [rwBase,layerFee6789,affine6789]
    change h≤2329 at hh
    omega
theorem firstLayer2579 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (hh : P.H.natDegree ≤ 2579) : Low6969Fat.HasRank27 w P L (Bank.first).box 894294559 1 := by
  let h := P.H.natDegree
  let loss := 895338645+2639*h-894294559
  have room : loss ≤ P0_9_4_1.rawBase .first+2300*h := by
    change 895338645+2639*h-894294559≤5497627+2300*h
    omega
  let W : Window .first h := ⟨loss,24400,by decide,room⟩
  have rwBase : P0_9_4_1.rawBase .first+2300*h-W.loss = 4453541-339*h := by
    change 5497627+2300*h-(895338645+2639*h-894294559) = _
    omega
  apply layer_physical .first w P L W 2639 894294559 1 (by decide) (by decide) (by dsimp [W]; decide)
  · change 895338645+9089*h-(895338645+2639*h-894294559) ≤ 894294559+6450*h
    omega
  · change 1+262144*((24400+1)*10697571688375)+h*LayerCard.cost (Bank.first).box 2639 24400 ≤
      (24400+1)*moment 6789 (P0_9_4_1.rawBase .first+2300*h-W.loss) 1 (131071+h) 0
    rw [rwBase,layerFee6789,affine6789]
    change h≤2579 at hh
    omega
private def body6820 (q : ℕ) := LayerCard.charge (Bank.second).box (6820+2300-2304) q (LayerCard.center (Bank.second).box (6820+2300-2304) q)*(35201+(6820-q))
private theorem lay6820block0 : sumN (fun q => body6820 (0+q)) 56=8775521472648 := by decide +kernel
private theorem lay6820block1 : sumN (fun q => body6820 (56+q)) 56=59121139712712 := by decide +kernel
private theorem lay6820block2 : sumN (fun q => body6820 (112+q)) 56=157599985841928 := by decide +kernel
private theorem lay6820block3 : sumN (fun q => body6820 (168+q)) 56=302784445082952 := by decide +kernel
private theorem lay6820block4 : sumN (fun q => body6820 (224+q)) 56=493253511439752 := by decide +kernel
private theorem lay6820block5 : sumN (fun q => body6820 (280+q)) 56=727592787697608 := by decide +kernel
private theorem lay6820block6 : sumN (fun q => body6820 (336+q)) 56=1004394485423112 := by decide +kernel
private theorem lay6820block7 : sumN (fun q => body6820 (392+q)) 56=1322257424964168 := by decide +kernel
private theorem lay6820block8 : sumN (fun q => body6820 (448+q)) 56=1679787035449992 := by decide +kernel
private theorem lay6820block9 : sumN (fun q => body6820 (504+q)) 56=2075595354791112 := by decide +kernel
private theorem lay6820block10 : sumN (fun q => body6820 (560+q)) 56=2508301029679368 := by decide +kernel
private theorem lay6820block11 : sumN (fun q => body6820 (616+q)) 56=2976529315587912 := by decide +kernel
private theorem lay6820block12 : sumN (fun q => body6820 (672+q)) 56=3478912076771208 := by decide +kernel
private theorem lay6820block13 : sumN (fun q => body6820 (728+q)) 56=4014087786265032 := by decide +kernel
private theorem lay6820block14 : sumN (fun q => body6820 (784+q)) 56=4580701525886472 := by decide +kernel
private theorem lay6820block15 : sumN (fun q => body6820 (840+q)) 56=5177404986233928 := by decide +kernel
private theorem lay6820block16 : sumN (fun q => body6820 (896+q)) 56=5802856466687112 := by decide +kernel
private theorem lay6820block17 : sumN (fun q => body6820 (952+q)) 56=6455720875407048 := by decide +kernel
private theorem lay6820block18 : sumN (fun q => body6820 (1008+q)) 56=7134669729336072 := by decide +kernel
private theorem lay6820block19 : sumN (fun q => body6820 (1064+q)) 56=7838381154197832 := by decide +kernel
private theorem lay6820block20 : sumN (fun q => body6820 (1120+q)) 56=8564190340572468 := by decide +kernel
private theorem lay6820block21 : sumN (fun q => body6820 (1176+q)) 56=9274153032069408 := by decide +kernel
private theorem lay6820block22 : sumN (fun q => body6820 (1232+q)) 56=9928339254311968 := by decide +kernel
private theorem lay6820block23 : sumN (fun q => body6820 (1288+q)) 56=10526088792973600 := by decide +kernel
private theorem lay6820block24 : sumN (fun q => body6820 (1344+q)) 56=11068826312482848 := by decide +kernel
private theorem lay6820block25 : sumN (fun q => body6820 (1400+q)) 56=11557969868486944 := by decide +kernel
private theorem lay6820block26 : sumN (fun q => body6820 (1456+q)) 56=11994930907851808 := by decide +kernel
private theorem lay6820block27 : sumN (fun q => body6820 (1512+q)) 56=12381114268662048 := by decide +kernel
private theorem lay6820block28 : sumN (fun q => body6820 (1568+q)) 56=12717918180220960 := by decide +kernel
private theorem lay6820block29 : sumN (fun q => body6820 (1624+q)) 56=13006734263050528 := by decide +kernel
private theorem lay6820block30 : sumN (fun q => body6820 (1680+q)) 56=13248947528891424 := by decide +kernel
private theorem lay6820block31 : sumN (fun q => body6820 (1736+q)) 56=13445936380703008 := by decide +kernel
private theorem lay6820block32 : sumN (fun q => body6820 (1792+q)) 56=13599072612663328 := by decide +kernel
private theorem lay6820block33 : sumN (fun q => body6820 (1848+q)) 56=13709721410169120 := by decide +kernel
private theorem lay6820block34 : sumN (fun q => body6820 (1904+q)) 56=13779241349835808 := by decide +kernel
private theorem lay6820block35 : sumN (fun q => body6820 (1960+q)) 56=13808984399497504 := by decide +kernel
private theorem lay6820block36 : sumN (fun q => body6820 (2016+q)) 56=13800295918207008 := by decide +kernel
private theorem lay6820block37 : sumN (fun q => body6820 (2072+q)) 56=13754514656235808 := by decide +kernel
private theorem lay6820block38 : sumN (fun q => body6820 (2128+q)) 56=13672972755074080 := by decide +kernel
private theorem lay6820block39 : sumN (fun q => body6820 (2184+q)) 56=13556995747430688 := by decide +kernel
private theorem lay6820block40 : sumN (fun q => body6820 (2240+q)) 56=13407902557233184 := by decide +kernel
private theorem lay6820block41 : sumN (fun q => body6820 (2296+q)) 56=13230931950299328 := by decide +kernel
private theorem lay6820block42 : sumN (fun q => body6820 (2352+q)) 56=13047577486416256 := by decide +kernel
private theorem lay6820block43 : sumN (fun q => body6820 (2408+q)) 56=12864684744561664 := by decide +kernel
private theorem lay6820block44 : sumN (fun q => body6820 (2464+q)) 56=12682257315211904 := by decide +kernel
private theorem lay6820block45 : sumN (fun q => body6820 (2520+q)) 56=12500295198366976 := by decide +kernel
private theorem lay6820block46 : sumN (fun q => body6820 (2576+q)) 56=12318798394026880 := by decide +kernel
private theorem lay6820block47 : sumN (fun q => body6820 (2632+q)) 56=12137766902191616 := by decide +kernel
private theorem lay6820block48 : sumN (fun q => body6820 (2688+q)) 56=11957200722861184 := by decide +kernel
private theorem lay6820block49 : sumN (fun q => body6820 (2744+q)) 56=11777099856035584 := by decide +kernel
private theorem lay6820block50 : sumN (fun q => body6820 (2800+q)) 56=11597464301714816 := by decide +kernel
private theorem lay6820block51 : sumN (fun q => body6820 (2856+q)) 56=11418294059898880 := by decide +kernel
private theorem lay6820block52 : sumN (fun q => body6820 (2912+q)) 56=11239589130587776 := by decide +kernel
private theorem lay6820block53 : sumN (fun q => body6820 (2968+q)) 56=11061349513781504 := by decide +kernel
private theorem lay6820block54 : sumN (fun q => body6820 (3024+q)) 56=10883575209480064 := by decide +kernel
private theorem lay6820block55 : sumN (fun q => body6820 (3080+q)) 56=10706266217683456 := by decide +kernel
private theorem lay6820block56 : sumN (fun q => body6820 (3136+q)) 56=10529422538391680 := by decide +kernel
private theorem lay6820block57 : sumN (fun q => body6820 (3192+q)) 56=10353044171604736 := by decide +kernel
private theorem lay6820block58 : sumN (fun q => body6820 (3248+q)) 56=10177131117322624 := by decide +kernel
private theorem lay6820block59 : sumN (fun q => body6820 (3304+q)) 56=10001683375545344 := by decide +kernel
private theorem lay6820block60 : sumN (fun q => body6820 (3360+q)) 56=9826700946272896 := by decide +kernel
private theorem lay6820block61 : sumN (fun q => body6820 (3416+q)) 56=9652183829505280 := by decide +kernel
private theorem lay6820block62 : sumN (fun q => body6820 (3472+q)) 56=9478132025242496 := by decide +kernel
private theorem lay6820block63 : sumN (fun q => body6820 (3528+q)) 56=9304545533484544 := by decide +kernel
private theorem lay6820block64 : sumN (fun q => body6820 (3584+q)) 56=9131424354231424 := by decide +kernel
private theorem lay6820block65 : sumN (fun q => body6820 (3640+q)) 56=8958768487483136 := by decide +kernel
private theorem lay6820block66 : sumN (fun q => body6820 (3696+q)) 56=8786577933239680 := by decide +kernel
private theorem lay6820block67 : sumN (fun q => body6820 (3752+q)) 56=8614852691501056 := by decide +kernel
private theorem lay6820block68 : sumN (fun q => body6820 (3808+q)) 56=8443592762267264 := by decide +kernel
private theorem lay6820block69 : sumN (fun q => body6820 (3864+q)) 56=8272798145538304 := by decide +kernel
private theorem lay6820block70 : sumN (fun q => body6820 (3920+q)) 56=8102468841314176 := by decide +kernel
private theorem lay6820block71 : sumN (fun q => body6820 (3976+q)) 56=7932604849594880 := by decide +kernel
private theorem lay6820block72 : sumN (fun q => body6820 (4032+q)) 56=7763206170380416 := by decide +kernel
private theorem lay6820block73 : sumN (fun q => body6820 (4088+q)) 56=7594272803670784 := by decide +kernel
private theorem lay6820block74 : sumN (fun q => body6820 (4144+q)) 56=7425804749465984 := by decide +kernel
private theorem lay6820block75 : sumN (fun q => body6820 (4200+q)) 56=7257802007766016 := by decide +kernel
private theorem lay6820block76 : sumN (fun q => body6820 (4256+q)) 56=7090264578570880 := by decide +kernel
private theorem lay6820block77 : sumN (fun q => body6820 (4312+q)) 56=6923192461880576 := by decide +kernel
private theorem lay6820block78 : sumN (fun q => body6820 (4368+q)) 56=6756585657695104 := by decide +kernel
private theorem lay6820block79 : sumN (fun q => body6820 (4424+q)) 56=6590444166014464 := by decide +kernel
private theorem lay6820block80 : sumN (fun q => body6820 (4480+q)) 56=6424768137359763 := by decide +kernel
private theorem lay6820block81 : sumN (fun q => body6820 (4536+q)) 56=6259584324733344 := by decide +kernel
private theorem lay6820block82 : sumN (fun q => body6820 (4592+q)) 56=6095022999422729 := by decide +kernel
private theorem lay6820block83 : sumN (fun q => body6820 (4648+q)) 56=5931248941728569 := by decide +kernel
private theorem lay6820block84 : sumN (fun q => body6820 (4704+q)) 56=5768416260553665 := by decide +kernel
private theorem lay6820block85 : sumN (fun q => body6820 (4760+q)) 56=5606668525377764 := by decide +kernel
private theorem lay6820block86 : sumN (fun q => body6820 (4816+q)) 56=5446139470781418 := by decide +kernel
private theorem lay6820block87 : sumN (fun q => body6820 (4872+q)) 56=5286953976283699 := by decide +kernel
private theorem lay6820block88 : sumN (fun q => body6820 (4928+q)) 56=5129228783094930 := by decide +kernel
private theorem lay6820block89 : sumN (fun q => body6820 (4984+q)) 56=4973073017436540 := by decide +kernel
private theorem lay6820block90 : sumN (fun q => body6820 (5040+q)) 56=4818588871400262 := by decide +kernel
private theorem lay6820block91 : sumN (fun q => body6820 (5096+q)) 56=4665871970799630 := by decide +kernel
private theorem lay6820block92 : sumN (fun q => body6820 (5152+q)) 56=4515011870839190 := by decide +kernel
private theorem lay6820block93 : sumN (fun q => body6820 (5208+q)) 56=4366092388007085 := by decide +kernel
private theorem lay6820block94 : sumN (fun q => body6820 (5264+q)) 56=4219191975665717 := by decide +kernel
private theorem lay6820block95 : sumN (fun q => body6820 (5320+q)) 56=4074383984901354 := by decide +kernel
private theorem lay6820block96 : sumN (fun q => body6820 (5376+q)) 56=3931736986068589 := by decide +kernel
private theorem lay6820block97 : sumN (fun q => body6820 (5432+q)) 56=3791314949164688 := by decide +kernel
private theorem lay6820block98 : sumN (fun q => body6820 (5488+q)) 56=3653177516632517 := by decide +kernel
private theorem lay6820block99 : sumN (fun q => body6820 (5544+q)) 56=3517380180694856 := by decide +kernel
private theorem lay6820block100 : sumN (fun q => body6820 (5600+q)) 56=3383974479662320 := by decide +kernel
private theorem lay6820block101 : sumN (fun q => body6820 (5656+q)) 56=3253008143522977 := by decide +kernel
private theorem lay6820block102 : sumN (fun q => body6820 (5712+q)) 56=3124525264431488 := by decide +kernel
private theorem lay6820block103 : sumN (fun q => body6820 (5768+q)) 56=2998566417851968 := by decide +kernel
private theorem lay6820block104 : sumN (fun q => body6820 (5824+q)) 56=2875168834698799 := by decide +kernel
private theorem lay6820block105 : sumN (fun q => body6820 (5880+q)) 56=2754366445009573 := by decide +kernel
private theorem lay6820block106 : sumN (fun q => body6820 (5936+q)) 56=2636190041975875 := by decide +kernel
private theorem lay6820block107 : sumN (fun q => body6820 (5992+q)) 56=2520667366228498 := by decide +kernel
private theorem lay6820block108 : sumN (fun q => body6820 (6048+q)) 56=2407823198650933 := by decide +kernel
private theorem lay6820block109 : sumN (fun q => body6820 (6104+q)) 56=2297679431865227 := by decide +kernel
private theorem lay6820block110 : sumN (fun q => body6820 (6160+q)) 56=2190255166040312 := by decide +kernel
private theorem lay6820block111 : sumN (fun q => body6820 (6216+q)) 56=2085566756082756 := by decide +kernel
private theorem lay6820block112 : sumN (fun q => body6820 (6272+q)) 56=1983627909853819 := by decide +kernel
private theorem lay6820block113 : sumN (fun q => body6820 (6328+q)) 56=1884449718221270 := by decide +kernel
private theorem lay6820block114 : sumN (fun q => body6820 (6384+q)) 56=1788040718817786 := by decide +kernel
private theorem lay6820block115 : sumN (fun q => body6820 (6440+q)) 56=1694406967050523 := by decide +kernel
private theorem lay6820block116 : sumN (fun q => body6820 (6496+q)) 56=1603552045639463 := by decide +kernel
private theorem lay6820block117 : sumN (fun q => body6820 (6552+q)) 56=1515477131630175 := by decide +kernel
private theorem lay6820block118 : sumN (fun q => body6820 (6608+q)) 56=1430181033807850 := by decide +kernel
private theorem lay6820block119 : sumN (fun q => body6820 (6664+q)) 56=1347660226608600 := by decide +kernel
private theorem lay6820block120 : sumN (fun q => body6820 (6720+q)) 56=1267908855399125 := by decide +kernel
private theorem lay6820block121 : sumN (fun q => body6820 (6776+q)) 45=962933823249606 := by decide +kernel
theorem layerFee6820 : LayerCard.cost (Bank.second).box 2304 35200 = 849474117482898392 := by
  change sumN body6820 6821 = _
  rw [show (6821:ℕ)=6776+45 by decide,sumN_add,lay6820block121]
  rw [show (6776:ℕ)=6720+56 by decide,sumN_add,lay6820block120]
  rw [show (6720:ℕ)=6664+56 by decide,sumN_add,lay6820block119]
  rw [show (6664:ℕ)=6608+56 by decide,sumN_add,lay6820block118]
  rw [show (6608:ℕ)=6552+56 by decide,sumN_add,lay6820block117]
  rw [show (6552:ℕ)=6496+56 by decide,sumN_add,lay6820block116]
  rw [show (6496:ℕ)=6440+56 by decide,sumN_add,lay6820block115]
  rw [show (6440:ℕ)=6384+56 by decide,sumN_add,lay6820block114]
  rw [show (6384:ℕ)=6328+56 by decide,sumN_add,lay6820block113]
  rw [show (6328:ℕ)=6272+56 by decide,sumN_add,lay6820block112]
  rw [show (6272:ℕ)=6216+56 by decide,sumN_add,lay6820block111]
  rw [show (6216:ℕ)=6160+56 by decide,sumN_add,lay6820block110]
  rw [show (6160:ℕ)=6104+56 by decide,sumN_add,lay6820block109]
  rw [show (6104:ℕ)=6048+56 by decide,sumN_add,lay6820block108]
  rw [show (6048:ℕ)=5992+56 by decide,sumN_add,lay6820block107]
  rw [show (5992:ℕ)=5936+56 by decide,sumN_add,lay6820block106]
  rw [show (5936:ℕ)=5880+56 by decide,sumN_add,lay6820block105]
  rw [show (5880:ℕ)=5824+56 by decide,sumN_add,lay6820block104]
  rw [show (5824:ℕ)=5768+56 by decide,sumN_add,lay6820block103]
  rw [show (5768:ℕ)=5712+56 by decide,sumN_add,lay6820block102]
  rw [show (5712:ℕ)=5656+56 by decide,sumN_add,lay6820block101]
  rw [show (5656:ℕ)=5600+56 by decide,sumN_add,lay6820block100]
  rw [show (5600:ℕ)=5544+56 by decide,sumN_add,lay6820block99]
  rw [show (5544:ℕ)=5488+56 by decide,sumN_add,lay6820block98]
  rw [show (5488:ℕ)=5432+56 by decide,sumN_add,lay6820block97]
  rw [show (5432:ℕ)=5376+56 by decide,sumN_add,lay6820block96]
  rw [show (5376:ℕ)=5320+56 by decide,sumN_add,lay6820block95]
  rw [show (5320:ℕ)=5264+56 by decide,sumN_add,lay6820block94]
  rw [show (5264:ℕ)=5208+56 by decide,sumN_add,lay6820block93]
  rw [show (5208:ℕ)=5152+56 by decide,sumN_add,lay6820block92]
  rw [show (5152:ℕ)=5096+56 by decide,sumN_add,lay6820block91]
  rw [show (5096:ℕ)=5040+56 by decide,sumN_add,lay6820block90]
  rw [show (5040:ℕ)=4984+56 by decide,sumN_add,lay6820block89]
  rw [show (4984:ℕ)=4928+56 by decide,sumN_add,lay6820block88]
  rw [show (4928:ℕ)=4872+56 by decide,sumN_add,lay6820block87]
  rw [show (4872:ℕ)=4816+56 by decide,sumN_add,lay6820block86]
  rw [show (4816:ℕ)=4760+56 by decide,sumN_add,lay6820block85]
  rw [show (4760:ℕ)=4704+56 by decide,sumN_add,lay6820block84]
  rw [show (4704:ℕ)=4648+56 by decide,sumN_add,lay6820block83]
  rw [show (4648:ℕ)=4592+56 by decide,sumN_add,lay6820block82]
  rw [show (4592:ℕ)=4536+56 by decide,sumN_add,lay6820block81]
  rw [show (4536:ℕ)=4480+56 by decide,sumN_add,lay6820block80]
  rw [show (4480:ℕ)=4424+56 by decide,sumN_add,lay6820block79]
  rw [show (4424:ℕ)=4368+56 by decide,sumN_add,lay6820block78]
  rw [show (4368:ℕ)=4312+56 by decide,sumN_add,lay6820block77]
  rw [show (4312:ℕ)=4256+56 by decide,sumN_add,lay6820block76]
  rw [show (4256:ℕ)=4200+56 by decide,sumN_add,lay6820block75]
  rw [show (4200:ℕ)=4144+56 by decide,sumN_add,lay6820block74]
  rw [show (4144:ℕ)=4088+56 by decide,sumN_add,lay6820block73]
  rw [show (4088:ℕ)=4032+56 by decide,sumN_add,lay6820block72]
  rw [show (4032:ℕ)=3976+56 by decide,sumN_add,lay6820block71]
  rw [show (3976:ℕ)=3920+56 by decide,sumN_add,lay6820block70]
  rw [show (3920:ℕ)=3864+56 by decide,sumN_add,lay6820block69]
  rw [show (3864:ℕ)=3808+56 by decide,sumN_add,lay6820block68]
  rw [show (3808:ℕ)=3752+56 by decide,sumN_add,lay6820block67]
  rw [show (3752:ℕ)=3696+56 by decide,sumN_add,lay6820block66]
  rw [show (3696:ℕ)=3640+56 by decide,sumN_add,lay6820block65]
  rw [show (3640:ℕ)=3584+56 by decide,sumN_add,lay6820block64]
  rw [show (3584:ℕ)=3528+56 by decide,sumN_add,lay6820block63]
  rw [show (3528:ℕ)=3472+56 by decide,sumN_add,lay6820block62]
  rw [show (3472:ℕ)=3416+56 by decide,sumN_add,lay6820block61]
  rw [show (3416:ℕ)=3360+56 by decide,sumN_add,lay6820block60]
  rw [show (3360:ℕ)=3304+56 by decide,sumN_add,lay6820block59]
  rw [show (3304:ℕ)=3248+56 by decide,sumN_add,lay6820block58]
  rw [show (3248:ℕ)=3192+56 by decide,sumN_add,lay6820block57]
  rw [show (3192:ℕ)=3136+56 by decide,sumN_add,lay6820block56]
  rw [show (3136:ℕ)=3080+56 by decide,sumN_add,lay6820block55]
  rw [show (3080:ℕ)=3024+56 by decide,sumN_add,lay6820block54]
  rw [show (3024:ℕ)=2968+56 by decide,sumN_add,lay6820block53]
  rw [show (2968:ℕ)=2912+56 by decide,sumN_add,lay6820block52]
  rw [show (2912:ℕ)=2856+56 by decide,sumN_add,lay6820block51]
  rw [show (2856:ℕ)=2800+56 by decide,sumN_add,lay6820block50]
  rw [show (2800:ℕ)=2744+56 by decide,sumN_add,lay6820block49]
  rw [show (2744:ℕ)=2688+56 by decide,sumN_add,lay6820block48]
  rw [show (2688:ℕ)=2632+56 by decide,sumN_add,lay6820block47]
  rw [show (2632:ℕ)=2576+56 by decide,sumN_add,lay6820block46]
  rw [show (2576:ℕ)=2520+56 by decide,sumN_add,lay6820block45]
  rw [show (2520:ℕ)=2464+56 by decide,sumN_add,lay6820block44]
  rw [show (2464:ℕ)=2408+56 by decide,sumN_add,lay6820block43]
  rw [show (2408:ℕ)=2352+56 by decide,sumN_add,lay6820block42]
  rw [show (2352:ℕ)=2296+56 by decide,sumN_add,lay6820block41]
  rw [show (2296:ℕ)=2240+56 by decide,sumN_add,lay6820block40]
  rw [show (2240:ℕ)=2184+56 by decide,sumN_add,lay6820block39]
  rw [show (2184:ℕ)=2128+56 by decide,sumN_add,lay6820block38]
  rw [show (2128:ℕ)=2072+56 by decide,sumN_add,lay6820block37]
  rw [show (2072:ℕ)=2016+56 by decide,sumN_add,lay6820block36]
  rw [show (2016:ℕ)=1960+56 by decide,sumN_add,lay6820block35]
  rw [show (1960:ℕ)=1904+56 by decide,sumN_add,lay6820block34]
  rw [show (1904:ℕ)=1848+56 by decide,sumN_add,lay6820block33]
  rw [show (1848:ℕ)=1792+56 by decide,sumN_add,lay6820block32]
  rw [show (1792:ℕ)=1736+56 by decide,sumN_add,lay6820block31]
  rw [show (1736:ℕ)=1680+56 by decide,sumN_add,lay6820block30]
  rw [show (1680:ℕ)=1624+56 by decide,sumN_add,lay6820block29]
  rw [show (1624:ℕ)=1568+56 by decide,sumN_add,lay6820block28]
  rw [show (1568:ℕ)=1512+56 by decide,sumN_add,lay6820block27]
  rw [show (1512:ℕ)=1456+56 by decide,sumN_add,lay6820block26]
  rw [show (1456:ℕ)=1400+56 by decide,sumN_add,lay6820block25]
  rw [show (1400:ℕ)=1344+56 by decide,sumN_add,lay6820block24]
  rw [show (1344:ℕ)=1288+56 by decide,sumN_add,lay6820block23]
  rw [show (1288:ℕ)=1232+56 by decide,sumN_add,lay6820block22]
  rw [show (1232:ℕ)=1176+56 by decide,sumN_add,lay6820block21]
  rw [show (1176:ℕ)=1120+56 by decide,sumN_add,lay6820block20]
  rw [show (1120:ℕ)=1064+56 by decide,sumN_add,lay6820block19]
  rw [show (1064:ℕ)=1008+56 by decide,sumN_add,lay6820block18]
  rw [show (1008:ℕ)=952+56 by decide,sumN_add,lay6820block17]
  rw [show (952:ℕ)=896+56 by decide,sumN_add,lay6820block16]
  rw [show (896:ℕ)=840+56 by decide,sumN_add,lay6820block15]
  rw [show (840:ℕ)=784+56 by decide,sumN_add,lay6820block14]
  rw [show (784:ℕ)=728+56 by decide,sumN_add,lay6820block13]
  rw [show (728:ℕ)=672+56 by decide,sumN_add,lay6820block12]
  rw [show (672:ℕ)=616+56 by decide,sumN_add,lay6820block11]
  rw [show (616:ℕ)=560+56 by decide,sumN_add,lay6820block10]
  rw [show (560:ℕ)=504+56 by decide,sumN_add,lay6820block9]
  rw [show (504:ℕ)=448+56 by decide,sumN_add,lay6820block8]
  rw [show (448:ℕ)=392+56 by decide,sumN_add,lay6820block7]
  rw [show (392:ℕ)=336+56 by decide,sumN_add,lay6820block6]
  rw [show (336:ℕ)=280+56 by decide,sumN_add,lay6820block5]
  rw [show (280:ℕ)=224+56 by decide,sumN_add,lay6820block4]
  rw [show (224:ℕ)=168+56 by decide,sumN_add,lay6820block3]
  rw [show (168:ℕ)=112+56 by decide,sumN_add,lay6820block2]
  rw [show (112:ℕ)=56+56 by decide,sumN_add,lay6820block1]
  rw [show (56:ℕ)=0+56 by decide,sumN_add,lay6820block0]
  rfl
theorem secondLayer2308 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (hh : P.H.natDegree ≤ 2308) : Low6969Fat.HasRank27 w P L (Bank.second).box 896522733 701633376270259949101 := by
  let h := P.H.natDegree
  let loss := 898315006+2304*h-896522733
  have room : loss ≤ P0_9_4_1.rawBase .second+2300*h := by
    change 898315006+2304*h-896522733≤4410787+2300*h
    omega
  let W : Window .second h := ⟨loss,35200,by decide,room⟩
  have rwBase : P0_9_4_1.rawBase .second+2300*h-W.loss = 2618514-4*h := by
    change 4410787+2300*h-(898315006+2304*h-896522733) = _
    omega
  apply layer_physical .second w P L W 2304 896522733 701633376270259949101 (by decide) (by decide) (by dsimp [W]; decide)
  · change 898315006+9120*h-(898315006+2304*h-896522733) ≤ 896522733+6816*h
    omega
  · change 701633376270259949101+262144*((35200+1)*10697783317215)+h*LayerCard.cost (Bank.second).box 2304 35200 ≤
      (35200+1)*moment 6820 (P0_9_4_1.rawBase .second+2300*h-W.loss) 1 (131071+h) 0
    rw [rwBase,layerFee6820,affine6820]
    change h≤2308 at hh
    omega
theorem secondLayer2329 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (hh : P.H.natDegree ≤ 2329) : Low6969Fat.HasRank27 w P L (Bank.second).box 896554467 708017388792649662676 := by
  let h := P.H.natDegree
  let loss := 898315006+2304*h-896554467
  have room : loss ≤ P0_9_4_1.rawBase .second+2300*h := by
    change 898315006+2304*h-896554467≤4410787+2300*h
    omega
  let W : Window .second h := ⟨loss,35200,by decide,room⟩
  have rwBase : P0_9_4_1.rawBase .second+2300*h-W.loss = 2650248-4*h := by
    change 4410787+2300*h-(898315006+2304*h-896554467) = _
    omega
  apply layer_physical .second w P L W 2304 896554467 708017388792649662676 (by decide) (by decide) (by dsimp [W]; decide)
  · change 898315006+9120*h-(898315006+2304*h-896554467) ≤ 896554467+6816*h
    omega
  · change 708017388792649662676+262144*((35200+1)*10697783317215)+h*LayerCard.cost (Bank.second).box 2304 35200 ≤
      (35200+1)*moment 6820 (P0_9_4_1.rawBase .second+2300*h-W.loss) 1 (131071+h) 0
    rw [rwBase,layerFee6820,affine6820]
    change h≤2329 at hh
    omega
theorem secondLayer2579 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (hh : P.H.natDegree ≤ 2579) : Low6969Fat.HasRank27 w P L (Bank.second).box 896932242 784017537868717681426 := by
  let h := P.H.natDegree
  let loss := 898315006+2304*h-896932242
  have room : loss ≤ P0_9_4_1.rawBase .second+2300*h := by
    change 898315006+2304*h-896932242≤4410787+2300*h
    omega
  let W : Window .second h := ⟨loss,35200,by decide,room⟩
  have rwBase : P0_9_4_1.rawBase .second+2300*h-W.loss = 3028023-4*h := by
    change 4410787+2300*h-(898315006+2304*h-896932242) = _
    omega
  apply layer_physical .second w P L W 2304 896932242 784017537868717681426 (by decide) (by decide) (by dsimp [W]; decide)
  · change 898315006+9120*h-(898315006+2304*h-896932242) ≤ 896932242+6816*h
    omega
  · change 784017537868717681426+262144*((35200+1)*10697783317215)+h*LayerCard.cost (Bank.second).box 2304 35200 ≤
      (35200+1)*moment 6820 (P0_9_4_1.rawBase .second+2300*h-W.loss) 1 (131071+h) 0
    rw [rwBase,layerFee6820,affine6820]
    change h≤2579 at hh
    omega
end
end Koala6971.TrimBank
#print axioms Koala6971.TrimBank.secondLayer2579

end

-- merged module: Layer6971LayerPairs
section
set_option Elab.async true
namespace Koala6971.LayerPairs
noncomputable section
open K1 K1_13
open K1_13_4 hiding firstCut secondCut mixedWeight CommonPair
open HeightContact
open Low6969Fat (Messages71)
open scoped Polynomial BigOperators

def HasPair {Γ s} (P : PoleData Γ s) (h a b : ℕ) : Prop :=
  ∃ F G : GenericRow, Nonempty (Low6969Fat.CommonPair F G) ∧
    ∀ γ ∈ Γ, OrderAtHeight h F (inclConst (P.z γ)) (trajectory (extend (s γ))) a ∧
      OrderAtHeight h G (inclConst (P.z γ)) (trajectory (extend (s γ))) b

theorem of_banks {Γ s} {w : I → K} (P : PoleData Γ s) (L : ResidueChart P)
    (msgs : Messages71 w Γ s) (cfg : HeightFactors.Profile)
    (hh : P.H.natDegree ≤ cfg.height) (cut a b : ℕ)
    (hf : Low6969Fat.HasRank27 w P L firstBox cut 1)
    (hg : Low6969Fat.HasRank27 w P L secondBox cfg.cut cfg.rank)
    (ha : cut + a ≤ 5000 * 179720) (hb : cfg.cut + b ≤ 5000 * 179720) : HasPair P cfg.height a b := by
  obtain ⟨f, ind, memb⟩ := hf
  let i : Fin 1 := 0
  have src := memb i
  obtain ⟨G, hG, common⟩ := HeightFactors.select cfg w Γ s P L (f i) (ind.ne_zero i)
    ⟨src.1.1, src.2⟩ hg
  exact ⟨toGeneric (f i), toGeneric G, common, fun γ hγ =>
    ⟨source_order K1_13_4_3_2.proof msgs P L src.1 hγ hh ha,
     filtered_order msgs P L hh hb G hG hγ⟩⟩

def cfg2308 : HeightFactors.Profile :=
  ⟨2308, 896522733, 701633376270259949101, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem at2308 {Γ s w} (P : PoleData Γ s) (msgs : Messages71 w Γ s) (hh : P.H.natDegree ≤ 2308) :
    HasPair P 2308 4437929 2077267 := by
  obtain ⟨L⟩ := K1_13_4_1.proof Γ s P
  exact of_banks P L msgs cfg2308 hh 894162071 _ _
    (TrimBank.firstLayer2308 w P L hh) (TrimBank.secondLayer2308 w P L hh) (by decide) (by decide)

def cfg2329 : HeightFactors.Profile :=
  ⟨2329, 896554467, 708017388792649662676, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem at2329 {Γ s w} (P : PoleData Γ s) (msgs : Messages71 w Γ s) (hh : P.H.natDegree ≤ 2329) :
    HasPair P 2329 4427663 2045533 := by
  obtain ⟨L⟩ := K1_13_4_1.proof Γ s P
  exact of_banks P L msgs cfg2329 hh 894172337 _ _
    (TrimBank.firstLayer2329 w P L hh) (TrimBank.secondLayer2329 w P L hh) (by decide) (by decide)

def cfg2579 : HeightFactors.Profile :=
  ⟨2579, 896932242, 784017537868717681426, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem at2579 {Γ s w} (P : PoleData Γ s) (msgs : Messages71 w Γ s) (hh : P.H.natDegree ≤ 2579) :
    HasPair P 2579 4305441 1667758 := by
  obtain ⟨L⟩ := K1_13_4_1.proof Γ s P
  exact of_banks P L msgs cfg2579 hh 894294559 _ _
    (TrimBank.firstLayer2579 w P L hh) (TrimBank.secondLayer2579 w P L hh) (by decide) (by decide)

end
end Koala6971.LayerPairs

end

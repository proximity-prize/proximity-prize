-- PairWalk
import ProximityPrize.SubmissionLower.BevelTangent
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section PairWalk
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Biv
open Tests Contact
variable {a b c d e h i j k l m n p q r s t u v w L : ℕ}

def feasible (d b u i : ℕ) (x : Step) :=
  let a := x.total
  let w := x.width
  let m := x.depth
  let e := x.step
  let j := x.high
  let δ := x.toll
  decide (d≤178353 ∧ e*(j+178353-d)+j ≤ m*178353) &&
    endTest d i b u a w m e δ && endTest d j b u a w m e δ && meterTest b u a w m e δ

def pairFits (b u n c v p : ℕ) (x : Step) :=
  decide (Below b u (x.total+c+b) (x.width+v+u) n ∧ Below c v (x.total+b+c) (x.width+u+v) p)

def walk (d b u : ℕ) : ℕ → List Step → Bool
  | i,[] => decide ((b+u)*178353 ≤ i)
  | i,x::xs => feasible d b u i x && walk d b u x.high xs

theorem traverse {xs : List Step} (h : walk d (b+c) (u+v) i xs=true)
    (hf : xs.all (pairFits b u n c v p)=true)
    (hi : i≤L) (hl : L≤(b+c+(u+v))*178353) (hj : i<L) :
    ∃ a w m e δ,Meter (b+c) (u+v) a w m e δ ∧ Gain d L (b+c) (u+v) a w m e δ ∧
      Below b u (a+c+b) (w+v+u) n ∧ Below c v (a+b+c) (w+u+v) p := by
  induction xs generalizing i with
  | nil =>
    rw [walk,decide_eq_true_eq] at h
    omega
  | cons x xs ih =>
    rw [walk,Bool.and_eq_true] at h
    rw [List.all_cons,Bool.and_eq_true,pairFits,decide_eq_true_eq] at hf
    by_cases hx : L≤x.high
    · have he := h.1
      simp only [feasible,Bool.and_eq_true,decide_eq_true_eq] at he
      obtain ⟨⟨⟨⟨hd,he⟩,h₁⟩,h₂⟩,hm⟩ := he
      exact ⟨_,_,_,_,_,meter_sound hm,
        interpolate (end_sound h₁) (end_sound h₂) ⟨hd,he⟩ hi hx,hf.1⟩
    exact ih h.2 hf.2 (by omega) (by omega)

theorem walked {x : Step} {xs : List Step}
    (h : walk d (b+c) (u+v) (d*(b+c)) (x::xs)=true)
    (hf : (x::xs).all (pairFits b u n c v p)=true)
    (hc : Below b u (229+b) (98+u) n ∧ Below c v (229+c) (98+v) p) :
    JointCertificate d b u n c v p := by
  refine ⟨hc.1,hc.2,fun L hi hl => ?_⟩
  rw [walk,Bool.and_eq_true] at h
  rw [List.all_cons,Bool.and_eq_true,pairFits,decide_eq_true_eq] at hf
  by_cases hx : L≤x.high
  · have he := h.1
    simp only [feasible,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨hd,he⟩,h₁⟩,h₂⟩,hm⟩ := he
    exact ⟨_,_,_,_,_,meter_sound hm,
      interpolate (end_sound h₁) (end_sound h₂) ⟨hd,he⟩ hi hx,hf.1⟩
  exact traverse h.2 hf.2 (by omega) hl (by omega)
end Aster71.Biv
end
end PairWalk

section Walk30
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Biv

def payRoad8_30 : List Step := [⟨13465,6598,13808,158,4314004,2011135049987364⟩,
    ⟨13465,6598,13918,151,4666028,2111766123636736⟩,
    ⟨13465,6598,14037,145,5018052,2215428830407745⟩,
    ⟨13465,6598,14165,140,5370077,2320074103661400⟩,
    ⟨13465,6598,14275,135,5722101,2425036676314286⟩,
    ⟨13465,6598,14365,130,6074125,2529539260945983⟩,
    ⟨13465,6598,14399,124,6426149,2633136010386448⟩,
    ⟨13465,6598,14449,119,6777414,2737619755982073⟩]
theorem payRoad8_30_ok : walk 132040 30 8 3961020 payRoad8_30 = true := by decide +kernel
theorem owed5_2_3_28 : Contact.JointCertificate 132040 2 5 12785000000000000 28 3 8802000000000000 :=
  walked payRoad8_30_ok (by decide +kernel) (by decide +kernel)

def payRoad9_30 : List Step := [⟨6646,3257,6699,73,4336300,124197654789557⟩,
    ⟨6646,3257,6761,70,4710621,130394580622954⟩,
    ⟨6646,3257,6784,66,5084942,136560283323289⟩,
    ⟨6646,3257,6858,64,5459263,143144539751684⟩,
    ⟨6646,3257,6924,62,5833584,149728154855831⟩,
    ⟨6646,3257,6945,59,6207905,156124670421646⟩,
    ⟨6646,3257,6993,57,6582226,162702841412955⟩,
    ⟨6646,3257,7033,55,6955767,169284550392111⟩]
theorem payRoad9_30_ok : walk 132040 30 9 3961020 payRoad9_30 = true := by decide +kernel
theorem owed5_2_4_28 : Contact.JointCertificate 132040 2 5 12785000000000000 28 4 11736000000000000 :=
  walked payRoad9_30_ok (by decide +kernel) (by decide +kernel)
theorem owed6_2_3_28 : Contact.JointCertificate 132040 2 6 15342000000000000 28 3 7662000000000000 :=
  walked payRoad9_30_ok (by decide +kernel) (by decide +kernel)

def payRoad8_31 : List Step := [⟨13465,6598,13824,154,4451858,2050933086455905⟩,
    ⟨13465,6598,13957,148,4809671,2155299580956200⟩,
    ⟨13465,6598,14069,142,5167483,2260281695700779⟩,
    ⟨13465,6598,14192,137,5525296,2366824387325902⟩,
    ⟨13465,6598,14295,132,5883108,2473020954131959⟩,
    ⟨13465,6598,14379,127,6240921,2579309119661330⟩,
    ⟨13465,6598,14482,123,6598734,2686636849590187⟩,
    ⟨13465,6598,14529,118,6955767,2792797872034990⟩]
theorem payRoad8_31_ok : walk 132040 31 8 4094046 payRoad8_31 = true := by decide +kernel
theorem owed5_2_3_29 : Contact.JointCertificate 132040 2 5 12785000000000000 29 3 8802000000000000 :=
  walked payRoad8_31_ok (by decide +kernel) (by decide +kernel)
theorem owed5_3_3_28 : Contact.JointCertificate 132040 3 5 12785000000000000 28 3 8802000000000000 :=
  walked payRoad8_31_ok (by decide +kernel) (by decide +kernel)

def payRoad9_31 : List Step := [⟨6408,3140,6476,69,4474155,109346937283239⟩,
    ⟨6408,3140,6530,66,4854264,114771157322110⟩,
    ⟨6408,3140,6608,64,5234373,120537423833512⟩,
    ⟨6408,3140,6643,61,5614483,126074467295041⟩,
    ⟨6408,3140,6667,58,5994592,131658947358536⟩,
    ⟨6408,3140,6717,56,6374701,137428947696061⟩,
    ⟨6408,3140,6758,54,6754810,143156852988248⟩,
    ⟨6408,3140,6791,52,7134120,148891109541206⟩]
theorem payRoad9_31_ok : walk 132040 31 9 4094046 payRoad9_31 = true := by decide +kernel
theorem owed5_2_4_29 : Contact.JointCertificate 132040 2 5 12785000000000000 29 4 11736000000000000 :=
  walked payRoad9_31_ok (by decide +kernel) (by decide +kernel)
theorem owed5_3_4_28 : Contact.JointCertificate 132040 3 5 12785000000000000 28 4 11736000000000000 :=
  walked payRoad9_31_ok (by decide +kernel) (by decide +kernel)
theorem owed6_2_3_29 : Contact.JointCertificate 132040 2 6 15342000000000000 29 3 7662000000000000 :=
  walked payRoad9_31_ok (by decide +kernel) (by decide +kernel)
theorem owed6_3_3_28 : Contact.JointCertificate 132040 3 6 15342000000000000 28 3 7170000000000000 :=
  walked payRoad9_31_ok (by decide +kernel) (by decide +kernel)

def payRoad8_32 : List Step := [⟨13465,6598,13863,151,4589713,2092556820056931⟩,
    ⟨13465,6598,13990,145,4953314,2198448536068421⟩,
    ⟨13465,6598,14096,139,5316915,2305089064159079⟩,
    ⟨13465,6598,14213,134,5680516,2413213395954438⟩,
    ⟨13465,6598,14310,129,6044117,2521134564516264⟩,
    ⟨13465,6598,14425,125,6407718,2630190301906561⟩,
    ⟨13465,6598,14524,121,6771319,2739129507700922⟩,
    ⟨13465,6598,14607,117,7134120,2847952120381809⟩]
theorem payRoad8_32_ok : walk 132040 32 8 4226112 payRoad8_32 = true := by decide +kernel
theorem owed5_2_3_30 : Contact.JointCertificate 132040 2 5 12785000000000000 30 3 8802000000000000 :=
  walked payRoad8_32_ok (by decide +kernel) (by decide +kernel)
theorem owed5_3_3_29 : Contact.JointCertificate 132040 3 5 12785000000000000 29 3 8802000000000000 :=
  walked payRoad8_32_ok (by decide +kernel) (by decide +kernel)
theorem owed5_4_3_28 : Contact.JointCertificate 132040 4 5 12785000000000000 28 3 8802000000000000 :=
  walked payRoad8_32_ok (by decide +kernel) (by decide +kernel)

def payRoad8_33 : List Step := [⟨13465,6598,13987,151,4727567,2139613462342814⟩,
    ⟨13465,6598,14018,142,5096956,2241435334675425⟩,
    ⟨13465,6598,14150,137,5466345,2350969285304251⟩,
    ⟨13465,6598,14263,132,5835735,2460694400027766⟩,
    ⟨13465,6598,14356,127,6205124,2570278308555237⟩,
    ⟨13465,6598,14467,123,6574514,2680891018004769⟩,
    ⟨13465,6598,14562,119,6943903,2791503749566061⟩,
    ⟨13465,6598,14641,115,7312473,2902116501982996⟩]
theorem payRoad8_33_ok : walk 132040 33 8 4358178 payRoad8_33 = true := by decide +kernel
theorem owed5_2_3_31 : Contact.JointCertificate 132040 2 5 12785000000000000 31 3 8802000000000000 :=
  walked payRoad8_33_ok (by decide +kernel) (by decide +kernel)
theorem owed5_3_3_30 : Contact.JointCertificate 132040 3 5 12785000000000000 30 3 8802000000000000 :=
  walked payRoad8_33_ok (by decide +kernel) (by decide +kernel)
theorem owed5_4_3_29 : Contact.JointCertificate 132040 4 5 12785000000000000 29 3 8802000000000000 :=
  walked payRoad8_33_ok (by decide +kernel) (by decide +kernel)
theorem owed5_5_3_28 : Contact.JointCertificate 132040 5 5 12785000000000000 28 3 8283000000000000 :=
  walked payRoad8_33_ok (by decide +kernel) (by decide +kernel)

def payRoad8_34 : List Step := [⟨13465,6598,13987,147,4865421,2178546436064168⟩,
    ⟨13465,6598,14136,142,5240599,2288666827382235⟩,
    ⟨13465,6598,14201,135,5615777,2396960297871958⟩,
    ⟨13465,6598,14274,129,5990955,2506678172661760⟩,
    ⟨13465,6598,14398,125,6366132,2619319227246870⟩,
    ⟨13465,6598,14466,120,6741310,2730488429135893⟩,
    ⟨13465,6598,14596,117,7116488,2843759576953758⟩,
    ⟨13465,6598,14671,113,7490826,2956225322992640⟩]
theorem payRoad8_34_ok : walk 132040 34 8 4490244 payRoad8_34 = true := by decide +kernel
theorem owed5_2_3_32 : Contact.JointCertificate 132040 2 5 12785000000000000 32 3 8802000000000000 :=
  walked payRoad8_34_ok (by decide +kernel) (by decide +kernel)
theorem owed5_3_3_31 : Contact.JointCertificate 132040 3 5 12785000000000000 31 3 8802000000000000 :=
  walked payRoad8_34_ok (by decide +kernel) (by decide +kernel)
theorem owed5_4_3_30 : Contact.JointCertificate 132040 4 5 12785000000000000 30 3 8802000000000000 :=
  walked payRoad8_34_ok (by decide +kernel) (by decide +kernel)
theorem owed5_5_3_29 : Contact.JointCertificate 132040 5 5 12785000000000000 29 3 8283000000000000 :=
  walked payRoad8_34_ok (by decide +kernel) (by decide +kernel)
theorem owed5_6_3_28 : Contact.JointCertificate 132040 6 5 12785000000000000 28 3 7761000000000000 :=
  walked payRoad8_34_ok (by decide +kernel) (by decide +kernel)

end Aster71.Biv
end
end Walk30

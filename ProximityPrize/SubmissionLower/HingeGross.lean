-- PairWalk
import ProximityPrize.SubmissionLower.BevelTangent
set_option linter.all false

set_option autoImplicit false

section PairWalk
set_option autoImplicit false
set_option Elab.async false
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
  decide (d≤178373 ∧ e*(j+178373-d)+j ≤ m*178373) &&
    endTest d i b u a w m e δ && endTest d j b u a w m e δ && meterTest b u a w m e δ

def pairFits (b u n c v p : ℕ) (x : Step) :=
  decide (Below b u (x.total+c+b) (x.width+v+u) n ∧ Below c v (x.total+b+c) (x.width+u+v) p)

def walk (d b u : ℕ) : ℕ → List Step → Bool
  | i,[] => decide ((b+u)*178373 ≤ i)
  | i,x::xs => feasible d b u i x && walk d b u x.high xs

theorem traverse {xs : List Step} (h : walk d (b+c) (u+v) i xs=true)
    (hf : xs.all (pairFits b u n c v p)=true)
    (hi : i≤L) (hl : L≤(b+c+(u+v))*178373) (hj : i<L) :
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
    (hc : Below b u (220+b) (95+u) n ∧ Below c v (220+c) (95+v) p) :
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
set_option Elab.async true
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Biv
def road8_30 : List Step := [
    ⟨13242,8005,13990,165,4524999,3068706889144039⟩,
    ⟨12062,8005,13056,141,5268660,2869767929137611⟩,
    ⟨11130,8005,12486,123,6250292,2817857904610502⟩,
    ⟨10705,8005,11864,105,6778516,2790863814775318⟩]
theorem road8_30_paid : walk 132038 30 8 3961620 road8_30=true := by decide +kernel
theorem pair_first5x2_3_28 : Contact.JointCertificate 132038 2 5 11200000000000000 28 3 6522000000000000 :=
  walked (x:=⟨13242,8005,13990,165,4524999,3068706889144039⟩) (xs:=road8_30.tail) road8_30_paid (by decide +kernel) (by decide +kernel)
def road8_31 : List Step := [
    ⟨12607,7715,13328,153,4666319,2641853608865976⟩,
    ⟨11475,7715,12534,134,5422210,2478134067764763⟩,
    ⟨10635,7715,11948,115,6419986,2444723740904490⟩,
    ⟨10356,7715,11516,100,6956898,2477142281982141⟩]
theorem road8_31_paid : walk 132038 31 8 4093674 road8_31=true := by decide +kernel
theorem pair_first5x2_3_29 : Contact.JointCertificate 132038 2 5 11200000000000000 29 3 6522000000000000 :=
  walked (x:=⟨12607,7715,13328,153,4666319,2641853608865976⟩) (xs:=road8_31.tail) road8_31_paid (by decide +kernel) (by decide +kernel)
theorem pair_first5x3_3_28 : Contact.JointCertificate 132038 3 5 11200000000000000 28 3 6522000000000000 :=
  walked (x:=⟨12607,7715,13328,153,4666319,2641853608865976⟩) (xs:=road8_31.tail) road8_31_paid (by decide +kernel) (by decide +kernel)
def road8_32 : List Step := [
    ⟨12006,7421,12702,142,4807638,2266323107591939⟩,
    ⟨10971,7421,11993,125,5575760,2142153426949299⟩,
    ⟨10124,7421,11383,107,6589681,2096462012997228⟩,
    ⟨9918,7421,11052,94,7135280,2148429010331679⟩]
theorem road8_32_paid : walk 132038 32 8 4225728 road8_32=true := by decide +kernel
theorem pair_first5x2_3_30 : Contact.JointCertificate 132038 2 5 11200000000000000 30 3 6522000000000000 :=
  walked (x:=⟨12006,7421,12702,142,4807638,2266323107591939⟩) (xs:=road8_32.tail) road8_32_paid (by decide +kernel) (by decide +kernel)
theorem pair_first5x3_3_29 : Contact.JointCertificate 132038 3 5 11200000000000000 29 3 6522000000000000 :=
  walked (x:=⟨12006,7421,12702,142,4807638,2266323107591939⟩) (xs:=road8_32.tail) road8_32_paid (by decide +kernel) (by decide +kernel)
theorem pair_first5x4_3_28 : Contact.JointCertificate 132038 4 5 11200000000000000 28 3 6522000000000000 :=
  walked (x:=⟨12006,7421,12702,142,4807638,2266323107591939⟩) (xs:=road8_32.tail) road8_32_paid (by decide +kernel) (by decide +kernel)
end Aster71.Biv
end
end Walk30

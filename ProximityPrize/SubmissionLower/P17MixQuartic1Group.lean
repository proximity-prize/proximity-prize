import ProximityPrize.SubmissionLower.P17MixBaseGroup
import ProximityPrize.SubmissionLower.P16MixQuartic0
import ProximityPrize.SubmissionLower.P16GridBasics

section PartP16MixQuartic1
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 9200000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G : Form k} {α β : k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Quota.quartic
def a1 (d : ℕ) := ([5086946356500, 4812452339090, 4543636566725, 4280625708275, 4023546432610, 3772525408600, 3527689305115, 3289164791025, 3057078535200, 2831557206510, 2612727473825, 2400716006015, 2193374957000, 1993080926935, 1799960452550, 1614140070575, 1435746317740, 1264905730775, 1101744846410, 946390201375, 798968332400, 659605902730, 528430995400, 405573802060, 291166628600, 185343895150, 88242136080, 0, 0, 0, 0, 0, 0] : List ℕ)[d]?.getD 0
def b1 (d : ℕ) := ([17074477, 16383664, 15695073, 15008332, 14323189, 13639512, 12957289, 12276628, 11597757, 10921024, 10246897, 9575964, 8898737, 8225908, 7558379, 6897221, 6243611, 5598832, 4964273, 4341429, 3731903, 3137418, 2559830, 2001134, 1463463, 949088, 460418, 0, 0, 0, 0, 0, 0] : List ℕ)[d]?.getD 0
def match1 (d : ℕ) : Prop := quartic.subrow 1 (quartic.area 1) d = a1 d ∧ quartic.subrow 1 (quartic.cost 1) d = b1 d
instance (d : ℕ) : Decidable (match1 d) := by unfold match1;infer_instance
private theorem row_1_0 : match1 0 := by decide +kernel
private theorem row_1_1 : match1 1 := by decide +kernel
private theorem row_1_2 : match1 2 := by decide +kernel
private theorem row_1_3 : match1 3 := by decide +kernel
private theorem row_1_4 : match1 4 := by decide +kernel
private theorem row_1_5 : match1 5 := by decide +kernel
private theorem row_1_6 : match1 6 := by decide +kernel
private theorem row_1_7 : match1 7 := by decide +kernel
private theorem row_1_8 : match1 8 := by decide +kernel
private theorem row_1_9 : match1 9 := by decide +kernel
private theorem row_1_10 : match1 10 := by decide +kernel
private theorem row_1_11 : match1 11 := by decide +kernel
private theorem row_1_12 : match1 12 := by decide +kernel
private theorem row_1_13 : match1 13 := by decide +kernel
private theorem row_1_14 : match1 14 := by decide +kernel
private theorem row_1_15 : match1 15 := by decide +kernel
private theorem row_1_16 : match1 16 := by decide +kernel
private theorem row_1_17 : match1 17 := by decide +kernel
private theorem row_1_18 : match1 18 := by decide +kernel
private theorem row_1_19 : match1 19 := by decide +kernel
private theorem row_1_20 : match1 20 := by decide +kernel
private theorem row_1_21 : match1 21 := by decide +kernel
private theorem row_1_22 : match1 22 := by decide +kernel
private theorem row_1_23 : match1 23 := by decide +kernel
private theorem row_1_24 : match1 24 := by decide +kernel
private theorem row_1_25 : match1 25 := by decide +kernel
private theorem row_1_26 : match1 26 := by decide +kernel
private theorem row_1_27 : match1 27 := by decide +kernel
private theorem row_1_28 : match1 28 := by decide +kernel
private theorem row_1_29 : match1 29 := by decide +kernel
private theorem row_1_30 : match1 30 := by decide +kernel
private theorem row_1_31 : match1 31 := by decide +kernel
private theorem row_1_32 : match1 32 := by decide +kernel
theorem layer1 : quartic.size 1 = 59545341325270 ∧ quartic.bill 1 = 226731450 := by
  have ht (d : ℕ) (hd : d < 33) : match1 d := by
    interval_cases d
    · exact row_1_0
    · exact row_1_1
    · exact row_1_2
    · exact row_1_3
    · exact row_1_4
    · exact row_1_5
    · exact row_1_6
    · exact row_1_7
    · exact row_1_8
    · exact row_1_9
    · exact row_1_10
    · exact row_1_11
    · exact row_1_12
    · exact row_1_13
    · exact row_1_14
    · exact row_1_15
    · exact row_1_16
    · exact row_1_17
    · exact row_1_18
    · exact row_1_19
    · exact row_1_20
    · exact row_1_21
    · exact row_1_22
    · exact row_1_23
    · exact row_1_24
    · exact row_1_25
    · exact row_1_26
    · exact row_1_27
    · exact row_1_28
    · exact row_1_29
    · exact row_1_30
    · exact row_1_31
    · exact row_1_32
  have hh := tabulate quartic 1 a1 b1 ht
  rw [hh.1,hh.2]
  decide +kernel
end Quota.quartic

end Pine71.Contact.Mix
end
end PartP16MixQuartic1

section PartP16MixQuartic
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 9200000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G : Form k} {α β : k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Quota.quartic
theorem surplus : 262144*(∑ i ∈ range 2,quartic.bill i) < ∑ i ∈ range 2,quartic.size i := by
  simp only [sum_range_succ,sum_range_zero,layer0.1,layer0.2,layer1.1,layer1.2]
  decide
end Quota.quartic

end Pine71.Contact.Mix
end
end PartP16MixQuartic

section PartP16FourthRightSum
set_option linter.all false
set_option Elab.async false
section UnitFourthEquation
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed.Fourth
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

open Mix.Quota
theorem interpolate {ι : Type} [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ tranche k quartic 0, ∃ G ∈ tranche k quartic 1, (F ≠ 0 ∨ G ≠ 0) ∧
      ∀ i, lineX (pin i)^169 ∣ tube (pin i) (msg i) F + xx 3 * tube (pin i) (msg i) G ∧
        lineX (pin i)^168 ∣ tube (pin i) (msg i) G := by
  obtain ⟨V,hV,ne,h⟩ := Mix.Quota.interpolate (T:=quartic) pin msg hn quartic.surplus
  change Fin 2 → Form k at V
  refine ⟨V 0,hV 0,V 1,hV 1,?_,?_⟩
  · obtain ⟨i,hi⟩ := ne
    change Fin 2 at i
    fin_cases i
    · exact Or.inl hi
    exact Or.inr hi
  intro i
  have hh (y : Form k) : lineX (pin i)^169 ∣ tube (pin i) (msg i) (V 0) +
      (xx 3+lineX (pin i)*y)*tube (pin i) (msg i) (V 1) := by
    have hu := h i y
    change lineX (pin i)^169 ∣ ∑ j : Fin 2, (xx 3+lineX (pin i)*y)^j.val*tube (pin i) (msg i) (V j) at hu
    simpa [Fin.sum_univ_two] using hu
  constructor
  · simpa only [mul_zero,add_zero] using hh 0
  have hx := dvd_sub (hh 1) (hh 0)
  rw [mul_one,mul_zero,add_zero,add_sub_add_left_eq_sub,add_mul,add_sub_cancel_left] at hx
  rw [show 169 = 168+1 by decide,pow_succ'] at hx
  exact (mul_dvd_mul_iff_left (lineX_ne _)).mp hx

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}
variable {P : Polynomial k}

def last (P : Polynomial k) := Polynomial.derivative (state P 3)

theorem higher (α : k) (P : Polynomial k) :
    localX α^5 ∣ 4*defect (localX α) (Polynomial.C (P.eval α)) (state P) + localX α^4*last P := by
  induction P using Polynomial.induction_on with
  | C x => simp [last,defect,state]
  | add P Q hp hq =>
    convert dvd_add hp hq using 1
    simp only [last, Polynomial.eval_add,state_add,defect,map_add,Pi.add_apply]
    ring
  | monomial n x hp =>
    generalize he : Polynomial.C x*Polynomial.X^n = P at hp
    rw [pow_succ _ n,←mul_assoc,he,Polynomial.eval_mul,Polynomial.eval_X]
    have h : 4*defect (localX α) (Polynomial.C (P.eval α*α)) (state (P*Polynomial.X)) +
        localX α^4*last (P*Polynomial.X) = Polynomial.C α *
        (4*defect (localX α) (Polynomial.C (P.eval α)) (state P) + localX α^4 * last P) +
        localX α^5 * last P := by
      rw [last,last,state_mul]
      simp only [defect,tick,Matrix.cons_val,Pi.add_apply,localX,map_mul,
        Polynomial.derivative_add,Polynomial.derivative_mul,Polynomial.derivative_X,state,
        Polynomial.derivative_ofNat]
      ring
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_right ..)

variable [CharP k 2130706433]

theorem read_four (hp : P.eval α = β)
    (hF : lineX α^169 ∣ tube α β F + xx 3 * tube α β G)
    (hG : lineX α^168 ∣ tube α β G) :
    localX α^169 ∣ 24 * eval (state P) F - last P * eval (state P) G := by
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
  have he : localX α ∣ 24*y 3 + last P := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero 4 (show localX α ≠ 0 from Polynomial.X_sub_C_ne_zero α))).mp
    convert h using 1
    ring
  have hy := map_dvd (eval y) hF
  rw [map_pow,lineX,eval_C,map_add,map_mul,ht,ht,eval_X] at hy
  have hh := mul_dvd_mul he (read_order (P:=P) rfl hG)
  rw [←pow_succ'] at hh
  convert dvd_sub (dvd_mul_of_dvd_right hy 24) hh using 1
  ring

theorem vanishing (ρ : K →+* k) (fam : Family) (fit : Fits fam 132140)
    (hF : altitude 132140 F < 169*178305)
    (hG : altitude 132140 G < 169*178305-132140)
    (h : ∀ i, lineX (grid ρ i)^169 ∣ tube (grid ρ i) (word ρ fam i) F +
        xx 3 * tube (grid ρ i) (word ρ fam i) G ∧
        lineX (grid ρ i)^168 ∣ tube (grid ρ i) (word ρ fam i) G)
    {z : K} (hz : z ∈ fam.labels) :
    let P := (fam.g z).map ρ
    24 * eval (state P) F = last P * eval (state P) G := by
  intro P
  have hd : P.natDegree ≤ 132140 := (Polynomial.natDegree_map_le ..).trans (fit z hz)
  have he : (last P).natDegree ≤ 132140 :=
    (Polynomial.natDegree_derivative_le ..).trans ((Nat.sub_le ..).trans (state_deg hd 3))
  by_contra ht
  obtain ⟨s,hs,hq⟩ := chosen ρ fam hz
  have hb := roots_bound (J:=s) (μ:=fun _ => 169) (grid_inj ρ) (sub_ne_zero.mpr ht)
    (fun i hi => read_four (hq i hi) (h i).1 (h i).2)
  rw [sum_const,hs,smul_eq_mul] at hb
  have ha := Polynomial.natDegree_sub_le (24 * eval (state P) F) (last P * eval (state P) G)
  have h1 := Polynomial.natDegree_mul_le (p:=(24:Polynomial k)) (q:=eval (state P) F)
  have h2 := Polynomial.natDegree_mul_le (p:=last P) (q:=eval (state P) G)
  have h3 := read_degree hd F
  have h4 := read_degree hd G
  have h₀ : (24:Polynomial k).natDegree = 0 := by
    rw [←map_ofNat (Polynomial.C (R:=k)),Polynomial.natDegree_C]
  omega

structure Result (ρ : K →+* k) (fam : Family) (F G : Form k) : Prop where
  live : F ≠ 0 ∨ G ≠ 0
  left : F.totalDegree ≤ 228 ∧ Raw.index F ≤ 100
  right : G.totalDegree ≤ 227 ∧ Raw.index G ≤ 96
  fh : altitude 132140 F < 169*178305
  gh : altitude 132140 G < 169*178305-132140
  hits : ∀ z ∈ fam.labels, let P := (fam.g z).map ρ
    24 * eval (state P) F = last P * eval (state P) G

theorem exists_equation (ρ : K →+* k) (fam : Family) (fit : Fits fam 132140) :
    ∃ F G, Result ρ fam F G := by
  obtain ⟨F,hF,G,hG,ne,hit⟩ := interpolate (grid ρ) (word ρ fam) IRSProfile.card_index
  obtain ⟨hf,ha⟩ := (physical_iff (by decide : 0 < quartic.ceiling 0)).mp (Mix.Quota.collect_physical (T:=quartic) (i:=0) (x:=F) hF)
  obtain ⟨hg,hb⟩ := (physical_iff (by decide : 0 < quartic.ceiling 1)).mp (Mix.Quota.collect_physical (T:=quartic) (i:=1) (x:=G) hG)
  exact ⟨F,G,ne,full_box.mp (box_mono le_rfl le_rfl (by decide : 27 ≤ 100) hf),
    full_box.mp (box_mono le_rfl le_rfl (by decide : 26 ≤ 96) hg),
    ha,hb,fun _ hz => vanishing ρ fam fit ha hb hit hz⟩
end Pine71.Contact.JointSeed.Fourth
end
end UnitFourthEquation
end PartP16FourthRightSum

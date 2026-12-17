import ProximityPrize.SubmissionLower.GraphKey91
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Solve14
noncomputable section
open Finset MvPolynomial
open K1_13 (Row)
open K1_13_6 (GenericField)
open Koala6978.Jet4.AlgGeo (totalDeriv)
open Proof04 (up rowMap deg idx chart91 chartSlices)
open Part23 (five four Caps Jets Slices H imageSlice sliceRank Lower Upper delta)
abbrev Five91 := Jets GenericField 5
abbrev Fl91 := Slices GenericField Five91
variable {b j n m:ℕ} {u z:Five91} {I P:Ideal Five91}

def trim91 (V W:Fl91) (I:Ideal Five91) : Fl91 where
  space n := V.space n ⊓ (W.space n ⊔ I.restrictScalars GenericField)
  finite n := Module.Finite.of_injective
    (Submodule.inclusion (show V.space n ⊓ (W.space n ⊔ I.restrictScalars GenericField) ≤
      V.space n from inf_le_left)) (Submodule.inclusion_injective _)
  mono := by
    intro m n h
    exact inf_le_inf (V.mono h) (sup_le_sup (W.mono h) le_rfl)
  shift := by
    intro g
    obtain ⟨c,hc⟩:=V.shift g
    obtain ⟨d,hd⟩:=W.shift g
    refine ⟨c+d,?_⟩
    intro n x hx
    refine ⟨V.mono (by omega:n+c≤n+(c+d)) (hc _ _ hx.1),?_⟩
    obtain ⟨a,ha,y,hy,rfl⟩:=Submodule.mem_sup.mp hx.2
    rw [mul_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (W.mono (by omega:n+d≤n+(c+d)) (hd _ _ ha)))
      (Submodule.mem_sup_right (show g*y∈I from I.mul_mem_left g hy))

theorem trim_upper91 {V W:Fl91} (incl:I≤P) {d:ℕ} {B:ℝ}
    (hu:Upper W P d B) : Upper (trim91 V W I) P d B := by
  intro a ha
  apply hu a
  obtain ⟨hp,c,hc⟩:=ha
  refine ⟨hp,c,fun n => (hc n).trans ?_⟩
  have cmp (m:ℕ): H (trim91 V W I) P m ≤ H W P m := by
    apply Submodule.finrank_mono
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨u,hu,z,hz,rfl⟩:=Submodule.mem_sup.mp hx.2
    refine ⟨u,hu,?_⟩
    change Ideal.Quotient.mk P u=Ideal.Quotient.mk P (u+z)
    rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr (incl hz),add_zero]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cmp _)) (by positivity)

def closed91 (V:Fl91) : Prop :=
  ∀ ⦃n m:ℕ⦄,∀ ⦃u z⦄,u∈V.space n → z∈V.space m → u*z∈V.space (n+m)

theorem trim_closed91 {V W:Fl91} (cv:closed91 V) (cw:closed91 W) :
    closed91 (trim91 V W I) := by
  intro n m u z hu hz
  refine ⟨cv hu.1 hz.1,?_⟩
  obtain ⟨a,ha,x,hx,rfl⟩:=Submodule.mem_sup.mp hu.2
  obtain ⟨b,hb,y,hy,rfl⟩:=Submodule.mem_sup.mp hz.2
  rw [add_mul,mul_add]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left (cw ha hb))
      (Submodule.mem_sup_right (show a*y∈I from I.mul_mem_left a hy)))
    (Submodule.mem_sup_right (show x*(b+y)∈I from I.mul_mem_right _ hx))

def on91 (F:Row 4) (b j:ℕ) : Prop :=
  7≤j ∧ (j≤b ∨ (b=11 ∧ j=12)) ∧ deg (rowMap F)=b ∧ idx (rowMap F)=j

def target91 (F:Row 4) (hb:2≤b) (hj:3≤j) : Fl91 := by
  classical
  exact if on91 F b j then chart91 (twist91 F) hb hj else chartSlices GenericField hb hj

def vanish91 (F:Row 4) : Ideal Five91 := Ideal.span {rowMap (totalDeriv F)}
def field91 (F:Row 4) (hb:2≤b) (hj:3≤j) :=
  trim91 (chartSlices GenericField hb hj) (target91 F hb hj) (vanish91 F)

theorem basic91 (hb:2≤b) (hj:3≤j) : closed91 (chartSlices GenericField hb hj) := by
  intro n m u z hu hz
  change _ ∈ five.box GenericField ((n+m) • Part23.graphDirection b j)
  rw [add_smul]
  exact five.mul_box hu hz

theorem product91 (F:Row 4) (hb:2≤b) (hj:3≤j) : closed91 (field91 F hb hj) := by
  apply trim_closed91 (basic91 hb hj)
  unfold target91
  split
  · intro n m u z hu hz
    exact Proof04.Twisted.chart91_mul hb hj hu hz
  exact basic91 hb hj

theorem lift91 (F:Row 4) (hb:2≤b) (hj:3≤j)
    (hu:u∈(chartSlices GenericField hb hj).space n)
    (hi:∀e∈u.support,2*e 4≤n) :
    u∈(field91 F hb hj).space n := by
  refine ⟨hu,Submodule.mem_sup_left ?_⟩
  unfold target91
  split
  swap
  · exact hu
  unfold chart91
  split <;> rename_i ha
  swap
  · exact hu
  have hbox : u∈five.box GenericField (n • Part23.graphDirection b j) := hu
  rw [Part23.Weights.box] at hbox
  have hmem := (mem_restrictSupport_iff _).mp hbox
  rw [MvPolynomial.as_sum u]
  apply Submodule.sum_mem
  intro e he
  obtain ⟨x,y,z⟩:=Proof04.mem_five.mp (hmem he)
  have he' : monomial e (1:GenericField) ∈
      (Proof04.Twisted.along (up (twist91 F)) (Proof04.Twisted.step b j) ha
        (Part23.graphDirection b j) (Part23.graphDirection_pos hb hj) rfl).space n := by
    have ht:=hi e he
    have hc:=Proof04.chart91_mem (A:=twist91 F) (n:=n) hb hj ha e 0
      (Nat.sub_eq_zero_of_le ht).le (by simpa [Part23.graphDirection] using x)
      (by simpa [Part23.graphDirection] using y) (by simpa [Part23.graphDirection] using z)
    rw [pow_zero,mul_one,Proof04.chart91_eq _ _ _ ha] at hc
    exact hc
  simpa only [smul_monomial,smul_eq_mul,mul_one] using Submodule.smul_mem _ (u.coeff e) he'

theorem liftLow91 (F:Row 4) (hb:2≤b) (hj:3≤j)
    (hu:u∈(chartSlices GenericField hb hj).space n)
    (hi:2*u.degreeOf 4≤n) :
    u∈(field91 F hb hj).space n := by
  apply lift91 F hb hj hu
  intro e he
  have he' := MvPolynomial.le_degreeOf_of_mem_support 4 he
  omega

theorem liftUp91 (F:Row 4) (hb:2≤b) (hj:3≤j) {x:Jets GenericField 4}
    (hu:up x∈(chartSlices GenericField hb hj).space n) :
    up x∈(field91 F hb hj).space n := by
  refine liftLow91 F hb hj hu ?_
  change 2*(up x).degreeOf (Fin.last 4) ≤ n
  rw [Proof04.deg_up]
  omega

theorem const91 (F:Row 4) (hb:2≤b) (hj:3≤j) (c:GenericField) (n:ℕ) :
    C c∈(field91 F hb hj).space n := by
  refine liftLow91 F hb hj ?_ (by simp)
  apply five.mem_box.mpr
  intro i
  simp [Part23.Weights.degrees]

end
end Koala6979.Solve14


import ProximityPrize.SubmissionBinaryLower.Binary6407PrefixProfileBank
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open B6402LinearCertificate B6402PriceRows
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500

structure Counts where
  n0 : ℕ
  n1 : ℕ
  n2 : ℕ
  n3 : ℕ
  nt : ℕ
  a0 : ℕ
  a1 : ℕ
  a2 : ℕ
  a3 : ℕ
  W : ℕ

def Counts.gap (v : Counts) : ℤ := (v.W:ℤ)-1048574-v.a1-3*v.a2-5*v.a3+v.a0

def Counts.feasible (v : Counts) : Prop :=
  v.n0+v.n1+v.n2+v.n3=2097152 ∧
  v.a0≤v.n0 ∧ v.a1≤v.n1 ∧ v.a2≤v.n2 ∧ v.a3=v.n3 ∧ v.nt=0 ∧
  1482349≤v.a0+v.a1+v.a2+v.a3 ∧ v.a0+v.a1+v.a2+v.a3≤1482749 ∧
  0≤v.gap ∧ v.gap≤20971 ∧
  2*(v.W:ℤ)-6*1048575+2≤v.a1+2*v.a2+4*v.a3+v.n2+2*v.n3 ∧
  11009985+3*v.n2≤2*v.W+3*2097152 ∧
  5242874≤v.W ∧ (v.W:ℚ)/1048575≤28/5

structure Coordinates {n : ℕ} (v : Counts) (all : 9<n) (x : Fin n→ℚ) : Prop where
  x0 : x ⟨0,by omega⟩=(v.n0:ℚ)/2097152
  x1 : x ⟨1,by omega⟩=(v.n1:ℚ)/2097152
  x2 : x ⟨2,by omega⟩=(v.n2:ℚ)/2097152
  x3 : x ⟨3,by omega⟩=(v.n3:ℚ)/2097152
  x4 : x ⟨4,by omega⟩=(v.nt:ℚ)/2097152
  x5 : x ⟨5,by omega⟩=(v.a0:ℚ)/2097152
  x6 : x ⟨6,by omega⟩=(v.a1:ℚ)/2097152
  x7 : x ⟨7,by omega⟩=(v.a2:ℚ)/2097152
  x8 : x ⟨8,by omega⟩=(v.a3:ℚ)/2097152
  xW : x ⟨n-1,by omega⟩=(v.W:ℚ)/1048575

private theorem coordinate_tests {n : ℕ} (x : Fin n→ℚ) (all : 9<n) :
    0<n ∧ 1<n ∧ 2<n ∧ 3<n ∧ 4<n ∧ 5<n ∧ 6<n ∧
    7<n ∧ 8<n ∧ n-1<n := by omega

theorem common_rows_valid {n : ℕ} (all : 9<n) (v : Counts) (x : Fin n→ℚ)
    (coord : Coordinates v all x) (h : v.feasible) :
    ∀ a∈(commonRows (n-1)).toList,lhs a x≤a.bound := by
  intro a ha
  rcases h with ⟨_,_,_,_,a3,nt,al,au,gl,gu,dense,aff,_,_⟩
  have a3q : (v.a3:ℚ)=v.n3 := by exact_mod_cast a3
  have ntq : (v.nt:ℚ)=0 := by exact_mod_cast nt
  have alq : (1482349:ℚ)≤v.a0+v.a1+v.a2+v.a3 := by exact_mod_cast al
  have auq : (v.a0:ℚ)+v.a1+v.a2+v.a3≤1482749 := by exact_mod_cast au
  have glq : (0:ℚ)≤(v.W:ℚ)-1048574-v.a1-3*v.a2-5*v.a3+v.a0 := by
    unfold Counts.gap at gl
    exact_mod_cast gl
  have guq : (v.W:ℚ)-1048574-v.a1-3*v.a2-5*v.a3+v.a0≤20971 := by
    unfold Counts.gap at gu
    exact_mod_cast gu
  have deq : 2*(v.W:ℚ)-6*1048575+2≤v.a1+2*v.a2+4*v.a3+v.n2+2*v.n3 := by exact_mod_cast dense
  have afq : 11009985+3*(v.n2:ℚ)≤2*v.W+3*2097152 := by exact_mod_cast aff
  rcases coordinate_tests x all with ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,tW⟩
  simp only [commonRows,List.toList_toArray,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [row_lhs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      dite_eq_left t0,dite_eq_left t1,dite_eq_left t2,dite_eq_left t3,dite_eq_left t4,
      dite_eq_left t5,dite_eq_left t6,dite_eq_left t7,dite_eq_left t8,dite_eq_left tW,
      coord.x0,coord.x1,coord.x2,coord.x3,coord.x4,coord.x5,coord.x6,coord.x7,coord.x8,coord.xW] <;>
    linarith only [a3q,ntq,alq,auq,glq,guq,deq,afq]

theorem p0_rows_valid {n : ℕ} (all : 9<n) (v : Counts) (x : Fin n→ℚ)
    (coord : Coordinates v all x) (h : 5*v.n2+11*1048575≤4*v.W+2) :
    ∀ a∈(p0Rows (n-1)).toList,lhs a x≤a.bound := by
  intro a ha
  have hq : 5*(v.n2:ℚ)+11*1048575≤4*v.W+2 := by exact_mod_cast h
  rcases coordinate_tests x all with ⟨_,_,t2,_,_,_,_,_,_,tW⟩
  simp only [p0Rows,List.toList_toArray,List.mem_singleton] at ha
  subst a
  simp only [row_lhs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    dite_eq_left t2,dite_eq_left tW,coord.x2,coord.xW]
  linarith only [hq]

def escapePoint (v : Counts) : Fin 10→ℚ :=
  ![(v.n0:ℚ)/2097152,(v.n1:ℚ)/2097152,(v.n2:ℚ)/2097152,(v.n3:ℚ)/2097152,
    (v.nt:ℚ)/2097152,(v.a0:ℚ)/2097152,(v.a1:ℚ)/2097152,(v.a2:ℚ)/2097152,
    (v.a3:ℚ)/2097152,(v.W:ℚ)/1048575]

theorem escapePoint_coordinates (v : Counts) :
    Coordinates v (by decide : 9<10) (escapePoint v) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem escapePoint_nonneg (v : Counts) (j : Fin 10) : 0≤escapePoint v j := by
  fin_cases j <;> simp [escapePoint] <;> positivity

theorem escapePoint_sat (v : Counts) (h : v.feasible)
    (three : 3*v.n3≤28072) (esc : 48*v.n2+80*1048575≤32*v.W+20) :
    ∀ r∈escapeSource.toList,lhs r (escapePoint v)≤r.bound := by
  intro r hr
  have hcopy := h
  obtain ⟨mass,a0,a1,a2,a3,_,_,_,_,_,_,_,lo,hi⟩ := hcopy
  have ms : (v.n0:ℚ)+v.n1+v.n2+v.n3=2097152 := by exact_mod_cast mass
  have p0 : (v.a0:ℚ)≤v.n0 := by exact_mod_cast a0
  have p1 : (v.a1:ℚ)≤v.n1 := by exact_mod_cast a1
  have p2 : (v.a2:ℚ)≤v.n2 := by exact_mod_cast a2
  have p3 : (v.a3:ℚ)=v.n3 := by exact_mod_cast a3
  have lq : (5242874:ℚ)≤v.W := by exact_mod_cast lo
  have t3 : 3*(v.n3:ℚ)≤28072 := by exact_mod_cast three
  have tE : 48*(v.n2:ℚ)+80*1048575≤32*v.W+20 := by exact_mod_cast esc
  simp only [escapeSource,Array.toList_append,List.mem_append] at hr
  rcases hr with (h₀ | h₁) | h₂
  · simp only [List.toList_toArray,List.mem_cons,List.not_mem_nil,or_false] at h₀
    rcases h₀ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [escapePoint,row_lhs] <;>
      linarith only [ms,p0,p1,p2,p3,lq,hi]
  · exact common_rows_valid (by decide) _ _ (escapePoint_coordinates v) h r h₁
  · simp only [escapeExtra,List.toList_toArray,List.mem_cons,List.not_mem_nil,or_false] at h₂
    rcases h₂ with rfl|rfl <;> norm_num [escapePoint,row_lhs] <;>
      linarith only [t3,tE]

def envelope (n0 n1 n3 W : ℕ) (strong : Bool) : ℚ :=
  if strong then
     212589373423503/2569011200 - (364569993/5138022400)*n0 -
       (106665618728573/3232564185661440)*n1 - (301950389321841/5387606976102400)*n3 -
       (293/19600)*W
  else
     33959874548199/102760448 - (25886449/205520896)*n0 -
       (53658765602329/646512837132288)*n1 + (7317369541095/215504279044096)*n3 -
       (47/784)*W

theorem lhs_implies_envelope {n : ℕ} (all : 9<n) (v : Counts) (x : Fin n→ℚ)
    (coord : Coordinates v all x) (strong : Bool)
    (h : lhs (objective n strong) x≤(objective n strong).bound) :
    envelope v.n0 v.n1 v.n3 v.W strong≤458 := by
  rcases coordinate_tests x all with ⟨t0,t1,_,t3,_,_,_,_,_,tW⟩
  cases strong <;>
    simp only [objective,envelope,if_pos,if_neg,ne_eq,Bool.true_eq_false,
      Bool.false_eq_true,not_false_eq_true,row_lhs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      dite_eq_left t0,dite_eq_left t1,dite_eq_left t3,dite_eq_left tW,
      coord.x0,coord.x1,coord.x3,coord.xW] at h ⊢ <;>
    linarith only [h]

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

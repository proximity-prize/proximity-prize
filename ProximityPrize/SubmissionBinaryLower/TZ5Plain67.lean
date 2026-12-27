import ProximityPrize.SubmissionBinaryLower.JAffine53
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.JointLow73
open B6444Field
abbrev Part := ℕ × ℕ × BF64
abbrev Table := List Part
def ins (i j:ℕ) (a:BF64) : Table → Table
 | [] => [(i,j,a)]
 | (u,v,b)::t =>
  if Nat.beq i u then
   if Nat.beq j v then
    let c := a + b
    if c == 0 then t else (i,j,c)::t
   else if Nat.blt j v then (i,j,a)::(u,v,b)::t
   else (u,v,b)::ins i j a t
  else if Nat.blt i u then (i,j,a)::(u,v,b)::t
  else (u,v,b)::ins i j a t
def joinStep (i j:ℕ) (a:BF64) (s:Table) (ih:Table → Table) : Table → Table
 | [] => (i,j,a)::s
 | (u,v,b)::t =>
  if Nat.beq i u then
   if Nat.beq j v then
    let c := a + b
    if c == 0 then ih t else (i,j,c)::ih t
   else if Nat.blt j v then (i,j,a)::ih ((u,v,b)::t)
   else (u,v,b)::joinStep i j a s ih t
  else if Nat.blt i u then (i,j,a)::ih ((u,v,b)::t)
  else (u,v,b)::joinStep i j a s ih t
def join : Table → Table → Table
 | [] => fun t => t
 | (i,j,a)::s => joinStep i j a s (join s)
def zoom (i j:ℕ) (a:BF64) (t:Table):Table :=
 t.map fun (u,v,b) => (i+u,j+v,a*b)
def timesAux : Table → Table → Table
 | [], _ => []
 | (i,j,a)::s, t => join (zoom i j a t) (timesAux s t)
def times (s t : Table) : Table :=
 if Nat.blt t.length s.length then timesAux t s else timesAux s t
def twice (t:Table):Table:=t.map fun (u,v,b) => (u+u,v+v,b*b)
variable {F:Type} [Field F] (η:BF64 →+* F) (x y:F)
def atPoint : Table → F
 | [] => 0
 | (i,j,a)::t => η a*x^i*y^j+atPoint t
theorem ins_eq (i j:ℕ) (a:BF64) (t:Table) :
 atPoint η x y (ins i j a t)=η a*x^i*y^j+atPoint η x y t:=by
 induction t with
 | nil => simp[ins,atPoint]
 | cons h t ih =>
  obtain ⟨u,v,b⟩:=h
  rw[ins]
  by_cases hi : Nat.beq i u = true
  · rw [if_pos hi]
    have hiu : i = u := Nat.eq_of_beq_eq_true hi
    subst hiu
    by_cases hj : Nat.beq j v = true
    · rw [if_pos hj]
      have hjv : j = v := Nat.eq_of_beq_eq_true hj
      subst hjv
      dsimp only
      by_cases hz : (a + b == 0) = true
      · rw [if_pos hz]
        have z : a + b = 0 := beq_iff_eq.mp hz
        rw [atPoint, ← add_assoc, ← add_mul, ← add_mul, ← map_add, z, map_zero, zero_mul, zero_mul, zero_add]
      · rw [if_neg hz, atPoint, atPoint, map_add, add_mul, add_mul, add_assoc]
    · rw [if_neg hj]
      split
      · rw [atPoint]
      · rw [atPoint, atPoint, ih, add_left_comm]
  · rw [if_neg hi]
    split
    · rw [atPoint]
    · rw [atPoint, atPoint, ih, add_left_comm]
private theorem joinStep_eq (i j:ℕ) (a:BF64) (s:Table) (ih:Table → Table)
    (hih : ∀ t, atPoint η x y (ih t) = atPoint η x y s + atPoint η x y t) (t:Table) :
    atPoint η x y (joinStep i j a s ih t) = η a * x^i * y^j + atPoint η x y s + atPoint η x y t := by
 induction t with
 | nil => simp [joinStep, atPoint]
 | cons hd tl iht =>
  obtain ⟨u,v,b⟩ := hd
  rw [joinStep]
  by_cases hi : Nat.beq i u = true
  · rw [if_pos hi]
    have hiu : i = u := Nat.eq_of_beq_eq_true hi
    subst hiu
    by_cases hj : Nat.beq j v = true
    · rw [if_pos hj]
      have hjv : j = v := Nat.eq_of_beq_eq_true hj
      subst hjv
      dsimp only
      by_cases hz : (a + b == 0) = true
      · rw [if_pos hz, hih tl]
        have z : a + b = 0 := beq_iff_eq.mp hz
        have h0 : η a * x ^ i * y ^ j + η b * x ^ i * y ^ j = 0 := by
          rw [← add_mul, ← add_mul, ← map_add, z, map_zero, zero_mul, zero_mul]
        simp only [atPoint]
        linear_combination -h0
      · rw [if_neg hz, atPoint, hih tl, map_add]; simp only [atPoint]; ring
    · rw [if_neg hj]
      split
      · rw [atPoint, hih ((i,v,b)::tl)]; simp only [atPoint]; ring
      · rw [atPoint, iht]; simp only [atPoint]; ring
  · rw [if_neg hi]
    split
    · rw [atPoint, hih ((u,v,b)::tl)]; simp only [atPoint]; ring
    · rw [atPoint, iht]; simp only [atPoint]; ring
theorem join_eq (s t:Table) :
 atPoint η x y (join s t)=atPoint η x y s+atPoint η x y t:=by
 induction s generalizing t with
 | nil => simp [join, atPoint]
 | cons hd tl ih =>
  obtain ⟨i,j,a⟩ := hd
  rw [join, joinStep_eq η x y i j a tl (join tl) ih t, atPoint]
theorem zoom_eq (i j:ℕ) (a:BF64) (t:Table) :
 atPoint η x y (zoom i j a t)=η a*x^i*y^j*atPoint η x y t:=by
 induction t with
 | nil => simp[zoom,atPoint]
 | cons h t ih =>
  obtain ⟨u,v,b⟩:=h
  change atPoint η x y ((i+u,j+v,a*b)::zoom i j a t)=_
  rw[atPoint,atPoint,ih,map_mul,pow_add,pow_add]
  ring
theorem timesAux_eq (s t:Table) :
 atPoint η x y (timesAux s t)=atPoint η x y s*atPoint η x y t:=by
 induction s with
 | nil => simp[timesAux,atPoint]
 | cons h s ih =>
  obtain ⟨i,j,a⟩:=h
  rw[timesAux,join_eq,zoom_eq,atPoint,ih,add_mul]
theorem times_eq (s t:Table) :
 atPoint η x y (times s t)=atPoint η x y s*atPoint η x y t:=by
 unfold times
 split
 · rw [timesAux_eq, mul_comm]
 · exact timesAux_eq η x y s t
theorem twice_eq [CharP F 2] (s:Table) :
 atPoint η x y (twice s)=atPoint η x y s^2:=by
 induction s with
 | nil => simp[twice,atPoint]
 | cons h t ih =>
  obtain ⟨i,j,a⟩:=h
  change atPoint η x y ((i+i,j+j,a*a)::twice t)=_
  rw[atPoint,atPoint,ih,map_mul,pow_add,pow_add,add_pow_char _ _ 2]
  ring
end ProximityPrize.SubmissionBinaryLower.B6444Jet.JointLow73

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Sort

section set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Jet4Geometry

/-- Sums of translated point masses. The same Lemma applies to signed masses. -/
def weighted (terms : List (Int × Int)) (f : Int → Int) : Int :=
  (terms.map fun p => p.2 * f p.1).sum

def signedDiff (L : Int) (terms : List (Int × Int)) : List (Int × Int) :=
  terms ++ terms.map (fun p => (p.1 + L,-p.2))

theorem weighted_signedDiff (L : Int) (terms : List (Int × Int)) (f : Int → Int) :
    weighted (signedDiff L terms) f = weighted terms (fun x => f x - f (x+L)) := by
  induction terms with
  | nil => simp [signedDiff, weighted]
  | cons head tail ih =>
    simp only [signedDiff, weighted, List.map_cons, List.map_append, List.sum_append,
      List.sum_cons] at *
    rw [← ih]
    ring

def differences (L : Int) (terms : List (Int × Int)) : Nat → List (Int × Int)
  | 0 => terms
  | k+1 => signedDiff L (differences L terms k)

def diffTest (L : Int) (f : Int → Int) : Nat → Int → Int
  | 0 => f
  | k+1 => diffTest L (fun x => f x - f (x+L)) k

theorem weighted_differences (L : Int) (terms : List (Int × Int))
    (f : Int → Int) (d : Nat) :
    weighted (differences L terms d) f = weighted terms (diffTest L f d) := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    rw [differences, weighted_signedDiff, ih]
    rfl

theorem diff4 (L x : Int) : diffTest L (fun t => t^4) 4 x = 24*L^4 := by
  simp only [diffTest]
  ring

theorem diff5 (L x : Int) : diffTest L (fun t => t^5) 5 x = -120*L^5 := by
  simp only [diffTest]
  ring

theorem diff6 (L x : Int) : diffTest L (fun t => t^6) 6 x = 720*L^6 := by
  simp only [diffTest]
  ring

theorem weighted_const (m : Int) (terms : List (Int × Int)) :
    weighted terms (fun _ => m) = (terms.map Prod.snd).sum * m := by
  induction terms with
  | nil => simp [weighted]
  | cons head tail ih =>
    simp only [weighted,List.map_cons,List.sum_cons] at *
    rw [ih]
    ring

theorem moment4 (L : Int) (terms : List (Int × Int)) :
    weighted (differences L terms 4) (fun t => t^4) =
        (terms.map Prod.snd).sum * (24*L^4) := by
  rw [weighted_differences, funext (diff4 L), weighted_const]

theorem moment5 (L : Int) (terms : List (Int × Int)) :
    weighted (differences L terms 5) (fun t => t^5) =
        (terms.map Prod.snd).sum * (-120*L^5) := by
  rw [weighted_differences, funext (diff5 L), weighted_const]

theorem moment6 (L : Int) (terms : List (Int × Int)) :
    weighted (differences L terms 6) (fun t => t^6) =
        (terms.map Prod.snd).sum * (720*L^6) := by
  rw [weighted_differences, funext (diff6 L), weighted_const]


/-- Aggregate all signed terms with the same projection. -/
def fiber (B : List (Int × Int)) (t : Int) : Int :=
  weighted B (fun x => if x = t then 1 else 0)

theorem weighted_zero (B : List (Int × Int)) (f : Int → Int)
    (h : ∀ p ∈ B, f p.1 = 0) : weighted B f = 0 := by
  unfold weighted
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
  simp [h p hp]

theorem weighted_split (B : List (Int × Int)) (f : Int → Int) (x : Int) :
    weighted B f = weighted B (fun t => if t=x then 0 else f t) + f x * fiber B x := by
  induction B with
  | nil => simp [weighted,fiber]
  | cons p B ih =>
    simp only [fiber,weighted,List.map_cons,List.sum_cons] at *
    rw [ih]
    by_cases h : p.1=x <;> simp [h] <;> ring

theorem weighted_of_fiber_eq {B C : List (Int × Int)} (eq : ∀ t, fiber B t = fiber C t)
    (f : Int → Int) : weighted B f = weighted C f := by
  have aux (S : List Int) (g : Int → Int)
      (h : ∀ p ∈ B ++ C, p.1 ∉ S → g p.1 = 0) : weighted B g = weighted C g := by
    induction S generalizing g with
    | nil =>
      have hb : ∀ p ∈ B, g p.1 = 0 := fun p hp => h p (by simp [hp]) (by simp)
      have hc : ∀ p ∈ C, g p.1 = 0 := fun p hp => h p (by simp [hp]) (by simp)
      rw [weighted_zero _ _ hb,weighted_zero _ _ hc]
    | cons x S ih =>
      rw [weighted_split B g x,weighted_split C g x,eq]
      apply congrArg (fun u => u + g x * fiber C x)
      apply ih
      intro p hp hn
      split
      · rfl
      · apply h p hp
        simp_all
  apply aux ((B++C).map Prod.fst) f
  exact fun p hp hn => False.elim (hn (List.mem_map.mpr ⟨p,hp,rfl⟩))

def delta (L : Int) (F : Int → Int) (t : Int) : Int := F t - F (t-L)

def deltas (L : Int) : Nat → (Int → Int) → (Int → Int)
  | 0, F => F
  | k+1,F => delta L (deltas L k F)

theorem fiber_signedDiff (L : Int) (B : List (Int × Int)) (t : Int) :
    fiber (signedDiff L B) t = delta L (fiber B) t := by
  induction B with
  | nil => simp [fiber,delta,signedDiff,weighted]
  | cons p B ih =>
    simp only [fiber,delta,signedDiff,weighted,List.map_cons,List.map_append,
      List.sum_append,List.sum_cons] at *
    have h : p.1+L=t ↔ p.1=t-L := by omega
    simp only [h]
    ring_nf at *
    omega

theorem fiber_differences (L : Int) (B : List (Int × Int)) (d : Nat) :
    fiber (differences L B d) = deltas L d (fiber B) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext t
    rw [differences,fiber_signedDiff,ih,deltas]

theorem cardinality4 (L : Int) (B R : List (Int × Int))
    (complete : deltas L 4 (fiber B) = fiber R) :
    (B.map Prod.snd).sum * (24*L^4) = weighted R (fun t => t^4) := by
  rw [← moment4]
  apply weighted_of_fiber_eq
  rw [fiber_differences,complete]
  exact fun _ => rfl

theorem cardinality5 (L : Int) (B R : List (Int × Int))
    (complete : deltas L 5 (fiber B) = fiber R) :
    (B.map Prod.snd).sum * (-120*L^5) = weighted R (fun t => t^5) := by
  rw [← moment5]
  apply weighted_of_fiber_eq
  rw [fiber_differences,complete]
  exact fun _ => rfl

theorem cardinality6 (L : Int) (B R : List (Int × Int))
    (complete : deltas L 6 (fiber B) = fiber R) :
    (B.map Prod.snd).sum * (720*L^6) = weighted R (fun t => t^6) := by
  rw [← moment6]
  apply weighted_of_fiber_eq
  rw [fiber_differences,complete]
  exact fun _ => rfl

end Jet4Geometry
end
section
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace Jet4Geometry

abbrev Mass := List (Int × Int)
abbrev Ray := Int × Nat

def shift (a : Int) (B : Mass) : Mass := B.map fun p => (p.1+a,p.2)
def stride (a : Int) (B : Mass) : Nat → Mass
  | 0 => []
  | k+1 => stride a B k ++ shift (k*a) B
def box (B : Mass) : List Ray → Mass
  | [] => B
  | (a,n)::r => stride a (box B r) n

theorem fiber_append (A B : Mass) (t : Int) :
    fiber (A ++ B) t = fiber A t + fiber B t := by
  simp [fiber,weighted]

theorem fiber_shift (B : Mass) (a t : Int) :
    fiber (shift a B) t = fiber B (t-a) := by
  induction B with
  | nil => simp [fiber,weighted,shift]
  | cons p B ih =>
    simp only [fiber,weighted,shift,List.map_cons,List.sum_cons] at *
    simp only [ih,show p.1+a=t ↔ p.1=t-a by omega]

theorem fiber_stride (B : Mass) (a : Int) (n : Nat) (F : Int → Int)
    (h : fiber B = delta a F) :
    fiber (stride a B n) = delta (n*a) F := by
  induction n with
  | zero =>
    funext t
    simp [stride,delta,fiber,weighted]
  | succ k ih =>
    funext t
    rw [stride,fiber_append,fiber_shift,ih,h]
    simp only [delta,Int.natCast_succ]
    rw [show t-(k+1)*a=t-k*a-a by ring]
    ring

theorem delta_comm (a b : Int) (F : Int → Int) :
    delta a (delta b F) = delta b (delta a F) := by
  funext t
  unfold delta
  rw [show t-a-b=t-b-a by ring]
  ring

theorem deltas_comm (L a : Int) (k : Nat) (F : Int → Int) :
    deltas L k (delta a F) = delta a (deltas L k F) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [deltas,deltas,ih,delta_comm]

def multistep : List Ray → (Int → Int) → (Int → Int)
  | [], F => F
  | (a,_)::rs,F => multistep rs (delta a F)

/-- Multiplying each ray by its individual stride yields one common
finite difference step, without evaluating an infinite series. -/
theorem common_stride (L : Int) (B : Mass) (r : List Ray) (F : Int → Int)
    (h : ∀ s ∈ r, (s.2:Int)*s.1 = L)
    (hf : multistep r F = fiber B) :
    deltas L r.length F = fiber (box B r) := by
  induction r generalizing F with
  | nil => exact hf
  | cons x r ih =>
    obtain ⟨a,n⟩ := x
    have ha : (n:Int)*a = L := h (a,n) (by simp)
    have hs := ih (delta a F) (fun s hs => h _ (by simp [hs])) hf
    rw [deltas_comm] at hs
    rw [List.length_cons,deltas,box,fiber_stride _ _ _ _ hs.symm,ha]

structure Piece where
  seed : Mass
  rays : List Ray
  projection : Int → Int

def Piece.valid (L : Int) (d : Nat) (p : Piece) : Prop :=
  p.rays.length = d ∧ (∀ s ∈ p.rays, (s.2:Int)*s.1 = L) ∧
  multistep p.rays p.projection = fiber p.seed

def Piece.points (p : Piece) : Mass := box p.seed p.rays

theorem deltas_add (L : Int) (d : Nat) (f g : Int → Int) :
    deltas L d (fun t => f t + g t) = fun t => deltas L d f t + deltas L d g t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext t
    simp only [deltas,delta,ih]
    ring

def projected (ps : List Piece) (t : Int) : Int := (ps.map fun p => p.projection t).sum

theorem aggregate (L : Int) (d : Nat) (ps : List Piece)
    (h : ∀ p ∈ ps, p.valid L d) :
    deltas L d (projected ps) = fiber (ps.flatMap Piece.points) := by
  induction ps with
  | nil =>
    clear h
    induction d with
    | zero => rfl
    | succ d ih =>
      funext t
      rw [deltas,ih]
      simp [delta,fiber,weighted]
  | cons p ps ih =>
    obtain ⟨he,h1,h2⟩ := h p (by simp)
    subst d
    have hh := ih (fun q hq => h q (by simp [hq]))
    have add : projected (p::ps) = fun t => p.projection t + projected ps t := by
      funext t
      simp [projected]
    rw [add,deltas_add,common_stride _ _ _ _ h1 h2,hh,List.flatMap_cons]
    funext t
    exact (fiber_append _ _ _).symm

theorem point_count5 (L : Int) (B : Mass) (ps : List Piece)
    (h : ∀ p ∈ ps, p.valid L 5) (hp : fiber B = projected ps) :
    (B.map Prod.snd).sum * (-120*L^5) =
      weighted (ps.flatMap Piece.points) (fun t => t^5) := by
  apply cardinality5
  rw [hp,aggregate L 5 ps h]

theorem point_count6 (L : Int) (B : Mass) (ps : List Piece)
    (h : ∀ p ∈ ps, p.valid L 6) (hp : fiber B = projected ps) :
    (B.map Prod.snd).sum * (720*L^6) =
      weighted (ps.flatMap Piece.points) (fun t => t^6) := by
  apply cardinality6
  rw [hp,aggregate L 6 ps h]

end Jet4Geometry
end
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
namespace Jet4Geometry.Todd

structure Params where
  x : Int
  z : Int
  t : Int
  r : Int

def up (s : Params) (a : Int) : Params := ⟨s.x-a,s.z+a^2,s.t+a^4,s.r+a^6⟩

def std (L : Int) (d : Nat) : Params := ⟨-(d:Int)*L,d*L^2,d*L^4,d*L^6⟩
def applyRays : Params → List Ray → Params
  | s, [] => s
  | s, (a,_)::rs => applyRays (up s a) rs

def p0 (_ : Params) (_ : Int) : Int := 1
def p1 (s : Params) (v : Int) : Int := s.x+2*v
def p2 (s : Params) (v : Int) : Int := 3*(s.x+2*v)^2-s.z
def p3 (s : Params) (v : Int) : Int := (s.x+2*v)^3-s.z*(s.x+2*v)
def p4 (s : Params) (v : Int) : Int :=
  let x := s.x+2*v
  15*x^4-30*s.z*x^2+2*s.t+5*s.z^2
def p5 (s : Params) (v : Int) : Int :=
  let x := s.x+2*v
  3*x^5-10*s.z*x^3+(2*s.t+5*s.z^2)*x
def p6 (s : Params) (v : Int) : Int :=
  let x := s.x+2*v
  63*x^6-315*s.z*x^4+(126*s.t+315*s.z^2)*x^2-16*s.r-42*s.z*s.t-35*s.z^3
def p7 (s : Params) (v : Int) : Int :=
  let x := s.x+2*v
  9*x^7-63*s.z*x^5+(42*s.t+105*s.z^2)*x^3-(16*s.r+42*s.z*s.t+35*s.z^3)*x

abbrev Func := Params → Int → Int

def Step (Q P : Func) (c : Int) : Prop :=
  ∀ (s : Params) (a v : Int),
    Q (up s a) v - Q (up s a) (v+a) = -2*a*c*P s v

theorem step1 : Step p1 p0 1 := by
  intro s a v; unfold p1 p0 up; dsimp; ring
theorem step2 : Step p2 p1 6 := by
  intro s a v; unfold p2 p1 up; dsimp; ring
theorem step3 : Step p3 p2 1 := by
  intro s a v; unfold p3 p2 up; dsimp; ring
theorem step4 : Step p4 p3 60 := by
  intro s a v; unfold p4 p3 up; dsimp; ring
theorem step5 : Step p5 p4 1 := by
  intro s a v; unfold p5 p4 up; dsimp; ring
theorem step6 : Step p6 p5 126 := by
  intro s a v; unfold p6 p5 up; dsimp; ring
theorem step7 : Step p7 p6 1 := by
  intro s a v; unfold p7 p6 up; dsimp; ring

theorem std_succ (L : Int) (d : Nat) : std L (d+1) = up (std L d) L := by
  simp only [std,up,Int.natCast_succ]
  congr 1 <;> ring

theorem scale_diff (L c : Int) (P : Int → Int) (n : Nat) :
    diffTest L (fun v => c * P v) n = fun v => c * diffTest L P n v := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    rw [diffTest,diffTest]
    simp only [← mul_sub]
    exact ih _

theorem step_diff {Q P : Func} {c : Int} (h : Step Q P c) (L : Int) (d : Nat) :
    diffTest L (Q (std L (d+1))) (d+1) = fun v => -2*L*c*diffTest L (P (std L d)) d v := by
  rw [std_succ,diffTest]
  simp only [h _ L,scale_diff]

theorem diff5 (L : Int) : diffTest L (p5 (std L 5)) 5 = fun _ => 360*(-2*L)^5 := by
  rw [step_diff step5,step_diff step4,step_diff step3,step_diff step2,step_diff step1]
  funext t
  simp only [diffTest,p0]
  ring

theorem diff6 (L : Int) : diffTest L (p6 (std L 6)) 6 = fun _ => 45360*(-2*L)^6 := by
  rw [step_diff step6,diff5]
  funext t
  ring

end Jet4Geometry.Todd
end
section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Jet4Geometry.Todd

theorem weighted_append (A B : Mass) (P : Int → Int) :
    weighted (A ++ B) P = weighted A P + weighted B P := by simp [weighted]

theorem weighted_add (B : Mass) (P Q : Int → Int) :
    weighted B (fun v => P v + Q v) = weighted B P + weighted B Q := by
  induction B with
  | nil => simp [weighted]
  | cons p B ih =>
    simp only [weighted,List.map_cons,List.sum_cons] at *
    rw [ih]
    ring

theorem weighted_scale (B : Mass) (P : Int → Int) (k : Int) :
    weighted B (fun v => k * P v) = k * weighted B P := by
  induction B with
  | nil => simp [weighted]
  | cons p B ih =>
    simp only [weighted,List.map_cons,List.sum_cons] at *
    rw [ih]
    ring

theorem weighted_shift (B : Mass) (P : Int → Int) (a : Int) :
    weighted (shift a B) P = weighted B (fun v => P (v+a)) := by
  simp [weighted,shift,Function.comp_def]

theorem telescope (B : Mass) (a : Int) (n : Nat) (Q : Int → Int) :
    weighted (stride a B n) (fun v => Q v-Q (v+a)) =
    weighted B (fun v => Q v-Q (v+n*a)) := by
  induction n with
  | zero => simp [weighted,stride]
  | succ n ih =>
    rw [stride,weighted_append,ih,weighted_shift,← weighted_add]
    congr 1
    funext t
    rw [Int.natCast_succ,show t+(n+1)*a=t+n*a+a by ring]
    ring

theorem up_comm (s : Params) (a b : Int) : up (up s a) b = up (up s b) a := by
  simp only [up]; congr 1 <;> ring

/-- Sum a complete progression without enumerating its points. -/
theorem collapse {Q P : Func} {c : Int} (h : Step Q P c) (hc : c ≠ 0)
    (s : Params) (a L : Int) (n : Nat) (B : Mass) (hn : n*a=L) (hL : L ≠ 0) :
    weighted (stride a B n) (P (up s L)) = n*weighted B (P (up s a)) := by
  have ha : a ≠ 0 := by intro e; simp [e] at hn; omega
  have h1 := telescope B a n (Q (up (up s L) a))
  have h2 : (fun v => Q (up (up s L) a) v-Q (up (up s L) a) (v+a)) =
      (fun v => -2*a*c*P (up s L) v) := funext (h _ _)
  rw [h2,weighted_scale,hn,up_comm] at h1
  have h3 : (fun v => Q (up (up s a) L) v-Q (up (up s a) L) (v+L)) =
      (fun v => -2*L*c*P (up s a) v) := funext (h _ _)
  rw [h3,weighted_scale,← hn] at h1
  have h4 : -2*a*c ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) ha) hc
  apply mul_left_cancel₀ h4
  rw [← hn,h1]
  ring

def bulk (s : Params) (L : Int) : Nat → Params
  | 0 => s
  | n+1 => up (bulk s L n) L

theorem bulk_comm (s : Params) (a L : Int) (n : Nat) :
    up (bulk s L n) a = bulk (up s a) L n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bulk,bulk,up_comm,ih]

def zero : Params := ⟨0,0,0,0⟩
theorem bulk_std (L : Int) (n : Nat) : std L n = bulk zero L n := by
  induction n with
  | zero => simp [std,bulk,zero]
  | succ n ih => rw [std_succ,bulk,ih]

def copies (r : List Ray) : Int := (r.map fun s => (s.2:Int)).prod

theorem box_formula {Q P : Func} {c : Int} (h : Step Q P c) (hc : c ≠ 0)
    (s : Params) (L : Int) (r : List Ray) (B : Mass)
    (hr : ∀ t ∈ r, (t.2:Int)*t.1 = L) (hL : L ≠ 0) :
    weighted (box B r) (P (bulk s L r.length)) =
    copies r * weighted B (P (applyRays s r)) := by
  induction r generalizing s with
  | nil => simp [box,copies,bulk,applyRays]
  | cons t r ih =>
    obtain ⟨a,n⟩ := t
    have hn : n*a=L := hr (a,n) (by simp)
    have ht : ∀ t ∈ r, (t.2:Int)*t.1 = L := fun t h => hr t (by simp [h])
    rw [box,List.length_cons,bulk,collapse h hc _ _ _ _ _ hn hL,bulk_comm,ih _ ht,applyRays]
    simp [copies,mul_assoc]

def price (P : Func) (p : Piece) : Int :=
  copies p.rays * weighted p.seed (P (applyRays zero p.rays))

theorem all_prices {Q P : Func} {c : Int} (h : Step Q P c) (hc : c ≠ 0)
    (L : Int) (d : Nat) (ps : List Piece)
    (hr : ∀ p ∈ ps, p.valid L d) (hL : L ≠ 0) :
    weighted (ps.flatMap Piece.points) (P (std L d)) = (ps.map (price P)).sum := by
  induction ps with
  | nil => simp [weighted]
  | cons p ps ih =>
    obtain ⟨he,hs,_⟩ := hr p (by simp)
    have ht := ih (fun p hp => hr p (by simp [hp]))
    rw [List.flatMap_cons,weighted_append,ht,List.map_cons,List.sum_cons,← he,bulk_std]
    exact congrArg (fun u => u + (ps.map (price P)).sum)
      (box_formula h hc zero _ p.rays p.seed hs hL)

theorem normalized5 (L : Int) (B : Mass) (ps : List Piece)
    (hr : ∀ p ∈ ps, p.valid L 5) (hL : L ≠ 0) (hp : fiber B = projected ps) :
    (B.map Prod.snd).sum * (360*(-2*L)^5) = (ps.map (price p5)).sum := by
  rw [← all_prices step6 (by decide) _ _ _ hr hL,← weighted_const,
    ← diff5,← weighted_differences]
  apply weighted_of_fiber_eq
  rw [fiber_differences,hp,aggregate L 5 ps hr]
  exact fun _ => rfl

theorem normalized6 (L : Int) (B : Mass) (ps : List Piece)
    (hr : ∀ p ∈ ps, p.valid L 6) (hL : L ≠ 0) (hp : fiber B = projected ps) :
    (B.map Prod.snd).sum * (45360*(-2*L)^6) = (ps.map (price p6)).sum := by
  rw [← all_prices step7 (by decide) _ _ _ hr hL,← weighted_const,
    ← diff6,← weighted_differences]
  apply weighted_of_fiber_eq
  rw [fiber_differences,hp,aggregate L 6 ps hr]
  exact fun _ => rfl

end Jet4Geometry.Todd
end
section
set_option autoImplicit false
namespace Jet4Geometry.Todd

/-- The projection of a signed unimodular cone, after polar orientation. -/
structure Stencil where
  sign : Int
  apex : Int
  slopes : List Int

def Stencil.rays (s : Stencil) (L : Int) : List Ray :=
  s.slopes.map fun a => (a,(L/a).toNat)
def Stencil.seed (s : Stencil) : Mass := [(s.apex,s.sign)]
def amount (L : Int) (P : Func) (s : Stencil) : Int :=
  let r := s.rays L
  copies r * (s.sign * P (applyRays zero r) s.apex)

def Stencil.piece (s : Stencil) (L : Int) (f : Int → Int) : Piece :=
  ⟨s.seed,s.rays L,f⟩

theorem price_amount (L : Int) (P : Func) (s : Stencil) (f : Int → Int) :
    price P (s.piece L f) = amount L P s := by
  simp [Stencil.piece,price,amount,Stencil.seed,weighted]
end Jet4Geometry.Todd
end
section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace TwinCone
open Jet4Geometry Jet4Geometry.Todd

def dot : List Int → List Int → Int
  | a::as,x::xs => a*x + dot as xs
  | _,_ => 0

def positive (a : List Int) := ∀ i ∈ a, 0 < i
def nonnegative (x : List Int) := ∀ i ∈ x, 0 ≤ i

def cube : Nat → Nat → Finset (List Int)
  | 0,_ => {[]}
  | n+1,m => ((Finset.range (m+1)) ×ˢ (cube n m)).image fun p => (p.1:Int)::p.2

theorem cube_mem (x : List Int) (n m : Nat) :
    x ∈ cube n m ↔ x.length = n ∧ ∀ i ∈ x, 0 ≤ i ∧ i ≤ (m:Int) := by
  induction n generalizing x with
  | zero => cases x <;> simp [cube]
  | succ n ih =>
    cases x with
    | nil => simp [cube]
    | cons y ys =>
      rw [cube,Finset.mem_image]
      constructor
      · rintro ⟨⟨k,z⟩,h,e⟩
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        obtain ⟨hm,hz⟩ := Finset.mem_product.mp h
        rw [Finset.mem_range] at hm
        obtain ⟨hn,hi⟩ := (ih _).mp hz
        refine ⟨by simp [hn],?_⟩
        intro i hu
        rcases List.mem_cons.mp hu with rfl|hu
        · omega
        · exact hi i hu
      · rintro ⟨hn,hi⟩
        have hy := hi y (by simp)
        refine ⟨(y.toNat,ys),Finset.mem_product.mpr ⟨?_,(ih _).mpr ⟨?_,?_⟩⟩,?_⟩
        · rw [Finset.mem_range]; omega
        · simpa using hn
        · exact fun i h => hi _ (List.mem_cons_of_mem _ h)
        · simp [Int.toNat_of_nonneg hy.1]

theorem dot_bound {a x : List Int} (ha : positive a) (hx : nonnegative x)
    (h : x.length = a.length) : 0 ≤ dot a x ∧ ∀ i ∈ x, i ≤ dot a x := by
  induction a generalizing x with
  | nil => cases x <;> simp_all [dot]
  | cons b bs ih =>
    cases x with
    | nil => simp at h
    | cons y ys =>
      have hb := ha b (by simp)
      have hy := hx y (by simp)
      obtain ⟨hn,hmax⟩ := ih (fun i hi => ha i (List.mem_cons_of_mem b hi))
        (fun i hi => hx i (List.mem_cons_of_mem y hi)) (by simpa using h)
      have hm : y ≤ b*y := by
        simpa using Int.mul_le_mul_of_nonneg_right (show 1 ≤ b by omega) hy
      rw [dot]
      refine ⟨by omega,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · omega
      · have := hmax _ hi
        omega

def slice (a : List Int) (t : Int) : Finset (List Int) :=
  (cube a.length t.toNat).filter (fun x => dot a x = t)

theorem mem_slice {a x : List Int} (ha : positive a) (t : Int) :
    x ∈ slice a t ↔ x.length = a.length ∧ nonnegative x ∧ dot a x = t := by
  rw [slice,Finset.mem_filter,cube_mem]
  constructor
  · rintro ⟨⟨hl,hx⟩,he⟩
    exact ⟨hl,fun i hi => (hx i hi).1,he⟩
  · rintro ⟨hl,hx,he⟩
    refine ⟨⟨hl,fun i hi => ⟨hx i hi,?_⟩⟩,he⟩
    have := (dot_bound ha hx hl).2 i hi
    omega

def inc : List Int → List Int
  | [] => []
  | y::ys => (y+1)::ys

theorem inc_inj : Function.Injective inc := by
  intro x y he
  cases x <;> cases y <;> simp_all [inc]

theorem split_slice {b : Int} {bs : List Int} (ha : positive (b::bs)) (t : Int) :
    slice (b::bs) t = ((slice bs t).image (List.cons 0)) ∪
      ((slice (b::bs) (t-b)).image inc) := by
  have hbs : positive bs := fun i hi => ha i (List.mem_cons_of_mem b hi)
  ext x
  rw [mem_slice ha,Finset.mem_union,Finset.mem_image,Finset.mem_image]
  constructor
  · rintro ⟨hl,hx,he⟩
    cases x with
    | nil => simp at hl
    | cons y ys =>
      have hy := hx y (by simp)
      have hys : nonnegative ys := fun i hi => hx i (List.mem_cons_of_mem y hi)
      rw [dot] at he
      by_cases hz : y=0
      · subst y
        exact Or.inl ⟨ys,(mem_slice hbs _).mpr ⟨by simpa using hl,hys,by simpa using he⟩,rfl⟩
      · right
        refine ⟨(y-1)::ys,(mem_slice ha _).mpr ⟨hl,?_,?_⟩,by simp [inc]⟩
        · intro i hi
          rcases List.mem_cons.mp hi with rfl|hi
          · omega
          · exact hys i hi
        · rw [dot,_root_.mul_sub,mul_one]
          omega
  · rintro (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)
    · obtain ⟨hl,hx,he⟩ := (mem_slice hbs _).mp hy
      exact ⟨by simp [hl],by simpa [nonnegative] using hx,by simp [dot,he]⟩
    · obtain ⟨hl,hx,he⟩ := (mem_slice ha _).mp hy
      cases y with
      | nil => simp at hl
      | cons z zs =>
        have hz := hx z (by simp)
        rw [inc]
        refine ⟨hl,?_,?_⟩
        · intro i hi
          rcases List.mem_cons.mp hi with rfl|hi
          · omega
          · exact hx _ (List.mem_cons_of_mem _ hi)
        · rw [dot] at he
          rw [dot,_root_.mul_add,mul_one]
          omega

theorem count_slice {b : Int} {bs : List Int} (ha : positive (b::bs)) (t : Int) :
    (slice (b::bs) t).card = (slice bs t).card + (slice (b::bs) (t-b)).card := by
  have hd : Disjoint ((slice bs t).image (List.cons 0))
      ((slice (b::bs) (t-b)).image inc) := by
    rw [Finset.disjoint_left]
    intro x h k
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨z,hz,e⟩ := Finset.mem_image.mp k
    cases z with
    | nil => simp [inc] at e
    | cons i is =>
      have hi := ((mem_slice ha _).mp hz).2.1 i (by simp)
      simp [inc] at e
      omega
  have hc : Function.Injective (List.cons (0:Int)) := fun _ _ h => (List.cons.inj h).2
  rw [split_slice ha,Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ hc,Finset.card_image_of_injective _ inc_inj]

def project (h s : Int) (a : List Int) (t : Int) : Int := s*(slice a (t-h)).card

theorem project_step {b : Int} {bs : List Int} (ha : positive (b::bs)) (h s : Int) :
    delta b (project h s (b::bs)) = project h s bs := by
  funext t
  unfold delta project
  rw [count_slice ha,show t-b-h=t-h-b by omega,Int.natCast_add]
  ring

theorem orthant_difference (L h s : Int) (a : List Int) (ha : positive a) :
    multistep (a.map fun k => (k,(L/k).toNat)) (project h s a) = fiber [(h,s)] := by
  induction a with
  | nil =>
    funext t
    have he : (0:Int)=t-h ↔ h=t := by omega
    by_cases ht : h=t
    · subst h; simp [project,slice,cube,dot,multistep,fiber,weighted]
    · simp [project,slice,cube,dot,multistep,fiber,weighted,he,ht]
  | cons b bs ih =>
    rw [List.map_cons,multistep,project_step ha]
    exact ih (fun i hi => ha i (List.mem_cons_of_mem b hi))

end TwinCone
end
section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace TwinCone
open Jet4Geometry Jet4Geometry.Todd
abbrev Vec := List Int
abbrev Mat := List Vec

def add : Vec → Vec → Vec
  | [],y => y
  | x,[] => x
  | a::x,b::y => (a+b)::add x y
def scale (k : Int) (x : Vec) := x.map (k*·)
def lin (M : Mat) (x : Vec) := M.map (fun r => dot r x)
def aff (M : Mat) (x : Vec) := lin M (1::x)
def combine : Vec → Mat → Vec
  | [],_ => []
  | _,[] => []
  | a::v,r::rs => add (scale a r) (combine v rs)
def composed (v : Vec) (M : Mat) := combine v ([1]::M)
def compose (A B : Mat) := A.map (fun r => composed r B)

theorem dot_add (x y t : Vec) :
    dot (add x y) t = dot x t + dot y t := by
  induction x generalizing y t with
  | nil => simp [add,dot]
  | cons a x ih =>
    cases y with
    | nil => simp [add,dot]
    | cons b y =>
      cases t with
      | nil => simp [dot]
      | cons c t =>
        rw [add,dot,dot,dot,ih]
        ring

theorem dot_scale (k : Int) (x t : Vec) : dot (scale k x) t = k*dot x t := by
  induction x generalizing t with
  | nil => simp [dot,scale]
  | cons a x ih =>
    cases t with
    | nil => simp [dot]
    | cons b t =>
      change dot ((k*a)::scale k x) (b::t) = _
      rw [dot,dot,ih]
      ring

theorem dot_combine (v : Vec) (M : Mat) (x : Vec) :
    dot (combine v M) x = dot v (lin M x) := by
  induction v generalizing M with
  | nil => simp [combine,dot]
  | cons a v ih =>
    cases M with
    | nil => simp [lin,combine,dot]
    | cons r M =>
      rw [combine,dot_add,dot_scale,ih]
      rfl

theorem dot_composed (v : Vec) (M : Mat) (x : Vec) :
    dot (composed v M) (1::x) = dot v (1::aff M x) := by
  rw [composed,dot_combine]
  simp [lin,dot,aff]

theorem aff_compose (A B : Mat) (x : Vec) :
    aff (compose A B) x = aff A (aff B x) := by
  induction A with
  | nil => rfl
  | cons r M ih =>
    change dot (composed r B) (1::x) :: aff (compose M B) x = _
    rw [dot_composed,ih]
    rfl

def linId : Nat → Mat
  | 0 => []
  | n+1 => (1::List.replicate n 0) :: (linId n).map (List.cons 0)
def affId (n : Nat) := (linId n).map (List.cons 0)

theorem dot_zeros (n : Nat) (x : Vec) : dot (List.replicate n 0) x = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => cases x <;> simp [List.replicate_succ,dot,ih]

theorem lin_pre (M : Mat) (v : Int) (x : Vec) :
    lin (M.map (List.cons 0)) (v::x) = lin M x := by
  simp [lin,Function.comp_def,dot]

theorem lin_id (x : Vec) : lin (linId x.length) x = x := by
  induction x with
  | nil => rfl
  | cons v x ih =>
    rw [List.length_cons,linId]
    change dot (1::List.replicate x.length 0) (v::x) ::
      lin ((linId x.length).map (List.cons 0)) (v::x) = _
    rw [lin_pre,ih,dot,dot_zeros]
    simp

theorem aff_id (n : Nat) (x : Vec) (h : x.length=n) : aff (affId n) x = x := by
  rw [aff,affId,lin_pre,← h,lin_id]

structure Leaf where
  rows : Mat
  back : Mat
  form : Stencil

def valid (d : Nat) (w : Vec) (p : Leaf) : Bool :=
  decide (p.rows.length = d ∧ p.back.length = d ∧ p.form.slopes.length = d ∧
    compose p.rows p.back = affId d ∧ compose p.back p.rows = affId d ∧
    composed w p.back = p.form.apex::p.form.slopes) &&
  p.form.slopes.all (fun a => decide (0 < a))

def projectedPoints (p : Leaf) (t : Int) : Finset Vec :=
  (slice p.form.slopes (t-p.form.apex)).image (aff p.back)

theorem valid_props {d : Nat} {w : Vec} {p : Leaf} (hp : valid d w p = true) :
    p.rows.length = d ∧ p.back.length = d ∧ p.form.slopes.length = d ∧
    (∀ x : Vec, x.length = d → aff p.rows (aff p.back x) = x) ∧
    (∀ x : Vec, x.length = d → aff p.back (aff p.rows x) = x) ∧
    (∀ x : Vec, dot w (1::aff p.back x) = p.form.apex+dot p.form.slopes x) ∧
    positive p.form.slopes := by
  obtain ⟨ht,ha⟩ := Bool.and_eq_true_iff.mp hp
  obtain ⟨l1,l2,l3,h1,h2,h3⟩ := of_decide_eq_true ht
  refine ⟨l1,l2,l3,?_,?_,?_,?_⟩
  · intro x hx
    rw [← aff_compose,h1,aff_id _ x hx]
  · intro x hx
    rw [← aff_compose,h2,aff_id _ x hx]
  · intro x
    rw [← dot_composed,h3,dot,mul_one]
  · exact fun a h => of_decide_eq_true (List.all_eq_true.mp ha a h)

theorem mem_projected {d : Nat} {w : Vec} {p : Leaf} (hp : valid d w p = true)
    (t : Int) (x : Vec) :
    x ∈ projectedPoints p t ↔ x.length=d ∧ dot w (1::x)=t ∧ nonnegative (aff p.rows x) := by
  obtain ⟨l1,l2,l3,h1,h2,h3,ha⟩ := valid_props hp
  rw [projectedPoints,Finset.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨hl,hp,he⟩ := (mem_slice ha _).mp hy
    rw [l3] at hl
    rw [h1 y hl,h3]
    exact ⟨by simp [aff,lin,l2],by omega,hp⟩
  · rintro ⟨hl,he,ht⟩
    refine ⟨aff p.rows x,(mem_slice ha _).mpr ⟨by simp [aff,lin,l1,l3],ht,?_⟩,h2 x hl⟩
    have hh := h3 (aff p.rows x)
    rw [h2 x hl,he] at hh
    omega

theorem card_projected {d : Nat} {w : Vec} {p : Leaf} (hp : valid d w p = true) (t : Int) :
    (projectedPoints p t).card = (slice p.form.slopes (t-p.form.apex)).card := by
  obtain ⟨_,_,l3,h1,_,_,ha⟩ := valid_props hp
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  have hxl := ((mem_slice ha _).mp hx).1.trans l3
  have hyl := ((mem_slice ha _).mp hy).1.trans l3
  exact (h1 _ hxl).symm.trans ((congrArg (aff p.rows) he).trans (h1 _ hyl))

end TwinCone
end
section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace TwinCone
open Jet4Geometry Jet4Geometry.Todd

instance (x : Vec) : Decidable (nonnegative x) := by unfold nonnegative; infer_instance

def atPoint (p : Leaf) (x : Vec) := if nonnegative (aff p.rows x) then p.form.sign else 0
def total (ps : List Leaf) (x : Vec) := (ps.map fun p => atPoint p x).sum
def piece (L : Int) (p : Leaf) : Piece :=
  p.form.piece L (project p.form.apex p.form.sign p.form.slopes)
def pad (d : Nat) (w : Vec) (t : Int) (x : Vec) (a : Int) :=
  if x.length=d ∧ dot w (1::x)=t then a else 0

theorem pad_add (d : Nat) (w : Vec) (t : Int) (x : Vec) (a b : Int) :
    pad d w t x (a+b) = pad d w t x a + pad d w t x b := by unfold pad; split <;> simp

theorem weighted_one {d : Nat} {w : Vec} {p : Leaf} (hp : valid d w p = true)
    (L t : Int) (U : Finset Vec) (sub : projectedPoints p t ⊆ U) :
    (∑ x ∈ U, pad d w t x (atPoint p x)) = (piece L p).projection t := by
  have he : ∀ x, pad d w t x (atPoint p x) =
      if x ∈ projectedPoints p t then p.form.sign else 0 := by
    intro x
    simp only [mem_projected hp]
    unfold pad atPoint
    split_ifs <;> simp_all
  simp only [he,← Finset.sum_filter]
  have hf : U.filter (fun x => x ∈ projectedPoints p t) = projectedPoints p t := by
    ext x
    rw [Finset.mem_filter]
    exact and_iff_right_of_imp (fun h => sub h)
  rw [hf,Finset.sum_const,card_projected hp]
  change _ = project p.form.apex p.form.sign p.form.slopes t
  simp [project,mul_comm]

theorem weighted_many {d : Nat} {w : Vec} {ps : List Leaf}
    (hp : ∀ p ∈ ps, valid d w p = true) (L t : Int) (U : Finset Vec)
    (sub : ∀ p ∈ ps, projectedPoints p t ⊆ U) :
    (∑ x ∈ U, pad d w t x (total ps x)) = projected (ps.map (piece L)) t := by
  induction ps with
  | nil => simp [pad,total,projected]
  | cons p ps ih =>
    have ht := ih (fun q h => hp q (by simp [h])) (fun q h => sub q (by simp [h]))
    have he : ∀ x, total (p::ps) x = atPoint p x + total ps x := by intro x; simp [total]
    simp only [he,pad_add,Finset.sum_add_distrib,ht,weighted_one (hp p (by simp)) L t U (sub p (by simp))]
    simp [projected]

noncomputable def mass (w : Vec) (S : Finset Vec) : Mass :=
  S.toList.map fun x => (dot w (1::x),1)

theorem mass_sum (w : Vec) (S : Finset Vec) :
    ((mass w S).map Prod.snd).sum = (S.card : Int) := by
  simp [mass,Function.comp_def]

theorem weighted_mass (d : Nat) (w : Vec) (S : Finset Vec)
    (hd : ∀ x ∈ S, (x : Vec).length = d)
    (t : Int) (U : Finset Vec) (sub : S ⊆ U) :
    (∑ x ∈ U, pad d w t x (if x ∈ S then 1 else 0)) = fiber (mass w S) t := by
  have he : ∀ x, pad d w t x (if x ∈ S then 1 else 0) =
      if x ∈ S then (if dot w (1::x) = t then (1:Int) else 0) else 0 := by
    intro x
    by_cases h : x ∈ S
    · simp [pad,h,hd _ h]
    · simp [pad,h]
  simp only [he,← Finset.sum_filter]
  have hf : U.filter (fun x => x ∈ S) = S := by
    ext x
    rw [Finset.mem_filter]
    exact and_iff_right_of_imp (fun h => sub h)
  rw [hf]
  simp only [fiber,mass,weighted,List.map_map,Function.comp_def,one_mul,Finset.sum_map_toList]
  rw [Finset.sum_filter]

theorem projected_fiber {d : Nat} {w : Vec} {ps : List Leaf}
    (hp : ∀ p ∈ ps, valid d w p = true) (L : Int) (S : Finset Vec)
    (hd : ∀ x ∈ S, (x : Vec).length = d)
    (hc : ∀ x : Vec, x.length=d → total ps x = if x ∈ S then 1 else 0) :
    fiber (mass w S) = projected (ps.map (piece L)) := by
  classical
  funext t
  let U := S ∪ ps.toFinset.biUnion (fun p => projectedPoints p t)
  have hs : S ⊆ U := Finset.subset_union_left
  have hps : ∀ p ∈ ps, projectedPoints p t ⊆ U := by
    intro p h x hx
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,List.mem_toFinset.mpr h,hx⟩)
  rw [← weighted_mass d w S hd t U hs,← weighted_many hp L t U hps]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases he : x.length = d
  · rw [hc _ he]
  · simp [pad,he]

end TwinCone
end
section
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace TwinCone
open Jet4Geometry Jet4Geometry.Todd

def checked (d : Nat) (w : Vec) (L : Int) (ps : List Leaf) : Bool :=
  ps.all fun p => valid d w p &&
    p.form.slopes.all (fun a => decide (((L/a).toNat:Int)*a=L))

theorem accepted {d : Nat} {w : Vec} {L : Int} {ps : List Leaf}
    (h : checked d w L ps = true) :
    (∀ p ∈ ps, valid d w p = true) ∧
    ∀ q ∈ ps.map (piece L), q.valid L d := by
  constructor
  · exact fun p hp => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h p hp)).1
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hv,hr⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h p hp)
    obtain ⟨_,_,hl,_,_,_,ha⟩ := valid_props hv
    refine ⟨?_,?_,orthant_difference L _ _ _ ha⟩
    · simpa [piece,Stencil.piece,Stencil.rays] using hl
    · intro t ht
      change t ∈ p.form.slopes.map (fun a => (a,(L/a).toNat)) at ht
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp ht
      exact of_decide_eq_true (List.all_eq_true.mp hr a hmem)

def evaluate (L : Int) (P : Func) (ps : List Leaf) : Int :=
  (ps.map fun p => amount L P p.form).sum

theorem eval_eq (L : Int) (P : Func) (ps : List Leaf) :
    ((ps.map (piece L)).map (price P)).sum = evaluate L P ps := by
  simp [piece,evaluate,Function.comp_def,price_amount]

theorem count5 {w : Vec} {L : Int} {ps : List Leaf} {n : Nat} (hL : L ≠ 0)
    (h : checked 5 w L ps = true)
    (he : evaluate L p5 ps = n*(360*(-2*L)^5))
    (S : Finset Vec) (hd : ∀ x ∈ S, (x : Vec).length=5)
    (hc : ∀ x : Vec, x.length=5 → total ps x = if x ∈ S then 1 else 0) :
    S.card = n := by
  obtain ⟨hp,hq⟩ := accepted h
  have e := normalized5 L _ _ hq hL (projected_fiber hp L S hd hc)
  rw [mass_sum,eval_eq,he] at e
  have nz : 360*(-2*L)^5 ≠ 0 :=
    mul_ne_zero (by decide) (pow_ne_zero _ (mul_ne_zero (by decide) hL))
  exact Int.ofNat_inj.mp (mul_right_cancel₀ nz e)

theorem count6 {w : Vec} {L : Int} {ps : List Leaf} {n : Nat} (hL : L ≠ 0)
    (h : checked 6 w L ps = true)
    (he : evaluate L p6 ps = n*(45360*(-2*L)^6))
    (S : Finset Vec) (hd : ∀ x ∈ S, (x : Vec).length=6)
    (hc : ∀ x : Vec, x.length=6 → total ps x = if x ∈ S then 1 else 0) :
    S.card = n := by
  obtain ⟨hp,hq⟩ := accepted h
  have e := normalized6 L _ _ hq hL (projected_fiber hp L S hd hc)
  rw [mass_sum,eval_eq,he] at e
  have nz : 45360*(-2*L)^6 ≠ 0 :=
    mul_ne_zero (by decide) (pow_ne_zero _ (mul_ne_zero (by decide) hL))
  exact Int.ofNat_inj.mp (mul_right_cancel₀ nz e)

end TwinCone
end
section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace TwinCone

def value (r x : Vec) := dot r (1::x)
def mirror : Vec → Vec
  | [] => [-1]
  | a::r => (-a-1)::scale (-1) r
def hit (x r : Vec) : Int := if 0 ≤ value r x then 1 else 0
def ind (x : Vec) (rs : Mat) : Int := (rs.map (hit x)).prod
def miss (x : Vec) (rs : Mat) : Int := (rs.map fun r => hit x r-1).prod

theorem mirror_value (r x : Vec) : value (mirror r) x = -value r x-1 := by
  cases r <;> simp [mirror,value,dot,dot_scale] <;> ring

theorem hit_mirror (r x : Vec) : hit x (mirror r) = 1-hit x r := by
  unfold hit
  rw [mirror_value]
  split_ifs <;> omega

theorem ind_cons (x r : Vec) (rs : Mat) : ind x (r::rs) = hit x r * ind x rs := rfl
theorem miss_cons (x r : Vec) (rs : Mat) : miss x (r::rs) = (hit x r-1) * miss x rs := rfl
theorem ind_append (x : Vec) (rs ts : Mat) : ind x (rs++ts) = ind x rs * ind x ts := by
  simp [ind]

theorem ind_iff (x : Vec) (rs : Mat) :
    ind x rs = if nonnegative (aff rs x) then 1 else 0 := by
  induction rs with
  | nil => simp [nonnegative,aff,lin,ind]
  | cons r rs ih =>
    rw [ind_cons,ih]
    have eq : nonnegative (aff (r::rs) x) ↔ 0 ≤ value r x ∧ nonnegative (aff rs x) := by
      simp [nonnegative,aff,lin,value]
    simp only [eq,hit]
    split_ifs <;> simp_all

structure Cone where
  sign : Int
  rows : Mat
  deriving DecidableEq

def cost (x : Vec) (p : Cone) : Int := p.sign * ind x p.rows
def costs (x : Vec) (ps : List Cone) : Int := (ps.map (cost x)).sum

def branches (s : Int) (y : Vec) (prev : Mat) (keep : Mat) : Mat → List Cone
  | [] => []
  | r::rs => ⟨s,y :: (prev ++ rs ++ keep)⟩ ::
      branches (-s) y (mirror r::prev) keep rs

theorem telescope (s : Int) (x y : Vec) (prev keep rs : Mat) :
    costs x (branches s y prev keep rs) =
    s * hit x y * ind x prev * (ind x rs - miss x rs) * ind x keep := by
  induction rs generalizing s prev with
  | nil => simp [costs,branches,ind,miss]
  | cons r rs ih =>
    rw [branches]
    change cost x _ + costs x (branches (-s) y (mirror r::prev) keep rs) = _
    rw [ih]
    simp only [cost,ind_cons,ind_append,miss_cons,hit_mirror]
    ring

abbrev Terms := List (Int × Vec)
def rows (v : Terms) : Mat := v.map Prod.snd
def coeff (v : Terms) : Vec := v.map Prod.fst
def unit (v : Terms) : Prop := ∀ p ∈ v, 0 < p.1
def weight (x : Vec) (v : Terms) : Int := (v.map fun p => p.1*value p.2 x).sum

theorem weight_eq (x : Vec) (v : Terms) :
    value (combine (coeff v) (rows v)) x = weight x v := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    simp only [value,rows,coeff,weight,List.map_cons,List.sum_cons,combine,dot_add,dot_scale] at *
    rw [ih]

theorem pos_weight (x : Vec) {v : Terms} (h : unit v)
    (hh : ind x (rows v) ≠ 0) : 0 ≤ weight x v := by
  induction v with
  | nil => simp [weight]
  | cons p v ih =>
    change hit x p.2 * ind x (rows v) ≠ 0 at hh
    have hs : 0 ≤ value p.2 x := by
      by_contra bad
      simp [hit,bad] at hh
    have ht := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
      (fun e => by simp [e] at hh)
    exact Int.add_nonneg (Int.mul_nonneg (le_of_lt (h p (by simp))) hs) ht

theorem neg_weight (x : Vec) {v : Terms} (h : unit v)
    (hh : miss x (rows v) ≠ 0) :
    weight x v ≤ 0 ∧ (v ≠ [] → weight x v < 0) := by
  induction v with
  | nil => simp [weight]
  | cons p v ih =>
    change (hit x p.2-1) * miss x (rows v) ≠ 0 at hh
    have hs : value p.2 x < 0 := by
      by_contra bad
      simp [hit,show 0 ≤ value p.2 x by omega] at hh
    have ht := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
      (fun e => by simp [e] at hh)
    have hm := Int.mul_neg_of_pos_of_neg (h p (by simp)) hs
    change p.1 * value p.2 x + weight x v ≤ 0 ∧
      (_ → p.1 * value p.2 x + weight x v < 0)
    omega

structure Rule where
  yes : Terms
  no : Terms
  fixed : Mat
  row : Vec
  den : Int
  rem : Int

def Rule.good (r : Rule) (p : Cone) : Prop :=
  (rows r.yes ++ rows r.no ++ r.fixed).Perm p.rows ∧
  r.yes ≠ [] ∧ unit r.yes ∧ unit r.no ∧ 0 < r.den ∧ 0 ≤ r.rem ∧ r.rem < r.den ∧
  add (combine (coeff r.yes) (rows r.yes))
      (scale (-1) (combine (coeff r.no) (rows r.no))) =
    add (scale r.den r.row) [r.rem]

def Rule.children (r : Rule) (p : Cone) : List Cone :=
  branches p.sign r.row [] (rows r.no ++ r.fixed) (rows r.yes) ++
  branches p.sign (mirror r.row) [] (rows r.yes ++ r.fixed) (rows r.no)

theorem Rule.correct (x : Vec) {r : Rule} {p : Cone} (h : r.good p) :
    costs x (r.children p) = cost x p := by
  obtain ⟨hp,hy,hu,hv,hd,hr,hb,he⟩ := h
  have gap : weight x r.yes - weight x r.no = r.den * value r.row x + r.rem := by
    rw [← weight_eq,← weight_eq]
    have hk := congrArg (fun v => dot v (1::x)) he
    simp only [dot_add,dot_scale] at hk
    unfold value
    rw [show dot [r.rem] (1::x) = r.rem by simp [dot]] at hk
    rw [← hk]
    ring
  have eq : ind x p.rows = ind x (rows r.yes) * ind x (rows r.no) * ind x r.fixed := by
    rw [← ind_append,← ind_append]
    exact (hp.symm.map (hit x)).prod_eq
  have parts (a b : List Cone) : costs x (a++b) = costs x a + costs x b := by simp [costs]
  rw [children,parts,telescope,telescope,hit_mirror,ind_append,ind_append,cost,eq]
  have hi : ind x [] = 1 := rfl
  rw [hi]
  by_cases hb0 : 0 ≤ value r.row x
  · have kill : miss x (rows r.yes) * ind x (rows r.no) = 0 := by
      by_contra hbad
      have hv1 := (neg_weight x hu (fun e => by simp [e] at hbad)).2 hy
      have hv2 := pos_weight x hv (fun e => by simp [e] at hbad)
      have := Int.mul_nonneg (le_of_lt hd) hb0
      omega
    rw [show hit x r.row=1 by simp [hit,hb0]]
    rcases mul_eq_zero.mp kill with hk|hk <;> rw [hk] <;> ring
  · have kill : miss x (rows r.no) * ind x (rows r.yes) = 0 := by
      by_contra hbad
      have hv1 := (neg_weight x hv (fun e => by simp [e] at hbad)).1
      have hv2 := pos_weight x hu (fun e => by simp [e] at hbad)
      have := Int.mul_le_mul_of_nonneg_left (show value r.row x ≤ -1 by omega) (le_of_lt hd)
      omega
    rw [show hit x r.row=0 by simp [hit,hb0]]
    rcases mul_eq_zero.mp kill with hk|hk <;> rw [hk] <;> ring

end TwinCone
end
section
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace TwinCone
open Jet4Geometry Jet4Geometry.Todd

abbrev Ref := List (Int × Nat)
structure Pivot where
  plus : Ref
  minus : Ref
  same : List Nat
  row : Vec
  den : Int
  rem : Int

def readTerms (m : Mat) (r : Ref) : Terms :=
  r.map (fun p => (p.1,m[p.2]?.getD []))
def enact (r : Pivot) (p : Cone) : Rule :=
  ⟨readTerms p.rows r.plus,readTerms p.rows r.minus,
    r.same.map (fun i => p.rows[i]?.getD []),r.row,r.den,r.rem⟩

instance (r : Rule) (p : Cone) : Decidable (r.good p) := by
  unfold Rule.good unit
  infer_instance

inductive Action where
  | emit (back : Mat)
  | cut (r : Pivot)

def finish (w : Vec) (p : Cone) (back : Mat) : Leaf :=
  let v := composed w back
  ⟨p.rows,back,⟨p.sign,v.headD 0,v.tail⟩⟩

def run (w : Vec) : List Action → List Cone → Bool × List Leaf
  | [],ps => (ps.isEmpty,[])
  | _::_,[] => (false,[])
  | .emit m::cs,p::ps =>
    let out := run w cs ps
    (out.1,finish w p m :: out.2)
  | .cut r::cs,p::ps =>
    let k := enact r p
    let out := run w cs (k.children p ++ ps)
    (decide (k.good p) && out.1,out.2)

theorem finish_at (x w : Vec) (p : Cone) (m : Mat) :
    atPoint (finish w p m) x = cost x p := by
  rw [cost,ind_iff]
  simp [atPoint,finish]

theorem costs_append (x : Vec) (ps qs : List Cone) :
    costs x (ps++qs) = costs x ps + costs x qs := by simp [costs]

theorem run_eq (x w : Vec) (cs : List Action) (ps : List Cone)
    (h : (run w cs ps).1 = true) :
    total (run w cs ps).2 x = costs x ps := by
  induction cs generalizing ps with
  | nil =>
    cases ps with
    | nil => rfl
    | cons p ps => simp [run] at h
  | cons op cs ih =>
    cases ps with
    | nil => simp [run] at h
    | cons p ps =>
      cases op with
      | emit m =>
        change atPoint (finish w p m) x + total (run w cs ps).2 x = cost x p + costs x ps
        rw [finish_at,ih ps h]
      | cut r =>
        simp only [run,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
        rw [ih _ h.2,costs_append,Rule.correct x h.1]
        rfl

structure Batch where
  roots : List Cone
  tape : List Action

def Batch.output (b : Batch) (w : Vec) := (run w b.tape b.roots).2
def Batch.ready (b : Batch) (w : Vec) (d : Nat) (L : Int) : Bool :=
  (run w b.tape b.roots).1 && checked d w L (b.output w)

theorem Batch.sound {b : Batch} {w : Vec} {d : Nat} {L : Int}
    (h : b.ready w d L = true) (x : Vec) :
    total (b.output w) x = costs x b.roots :=
  run_eq x w b.tape b.roots (Bool.and_eq_true_iff.mp h).1

end TwinCone
end
section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace TwinCone.Polar
open TwinCone

structure Corner where
  neg : Bool
  lits : Vec
  deriving DecidableEq

def sign (b : Bool) : Int := if b then -1 else 1
def toggle (j : Int) := -j-1
def row (m : Mat) (j : Int) : Vec :=
  if j < 0 then mirror (m[(toggle j).toNat]?.getD []) else m[j.toNat]?.getD []
def interp (m : Mat) (p : Corner) : Cone := ⟨sign p.neg,p.lits.map (row m)⟩
def lit (m : Mat) (x : Vec) (j : Int) := hit x (row m j)
def prod (m : Mat) (x : Vec) (v : Vec) := (v.map (lit m x)).prod
def sum (m : Mat) (x : Vec) (ps : List Corner) :=
  (ps.map fun p => sign p.neg * prod m x p.lits).sum

theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> rfl
theorem lit_toggle (m : Mat) (x : Vec) (j : Int) :
    lit m x (toggle j) = 1 - lit m x j := by
  have hh : toggle (toggle j)=j := by unfold toggle; omega
  unfold lit row
  rw [hh]
  by_cases h : j < 0
  · have ht : ¬toggle j < 0 := by unfold toggle;omega
    simp [ht,h,hit_mirror]
  · have ht : toggle j < 0 := by unfold toggle;omega
    simp [ht,h,hit_mirror]

theorem prod_eq (m : Mat) (x : Vec) (v : Vec) :
    prod m x v = ind x (v.map (row m)) := by simp [prod,ind,Function.comp_def];rfl
theorem sum_eq (m : Mat) (x : Vec) (ps : List Corner) :
    sum m x ps = costs x (ps.map (interp m)) := by
  simp [sum,costs,interp,cost,prod_eq,Function.comp_def]

theorem prod_app (m : Mat) (x : Vec) (v u : Vec) :
    prod m x (v++u) = prod m x v * prod m x u := by simp [prod]
theorem sum_app (m : Mat) (x : Vec) (p q : List Corner) :
    sum m x (p++q) = sum m x p + sum m x q := by simp [sum]

def jumps (s : Bool) (prev keep : Vec) : Vec → List Corner
  | [] => []
  | j::js => ⟨s,prev++js++keep⟩ :: jumps (!s) (toggle j::prev) keep js

theorem jump_eq (m : Mat) (x : Vec) (s : Bool) (prev keep js : Vec)
    (h : prod m x ((js.map toggle) ++ prev ++ keep) = 0) :
    sum m x (jumps s prev keep js) = sign s * prod m x prev * prod m x js * prod m x keep := by
  induction js generalizing s prev with
  | nil =>
    simp only [List.map_nil,List.nil_append,prod_app] at h
    simp [jumps,sum,prod] at h ⊢
    rcases h with h|h <;> simp [h]
  | cons j js ih =>
    have ht : prod m x ((js.map toggle) ++ toggle j :: prev ++ keep) = 0 := by
      have e : ((js.map toggle) ++ toggle j :: prev ++ keep).Perm
          (((j::js).map toggle) ++ prev ++ keep) := by
        exact (((List.perm_middle).trans (List.Perm.refl _))).append_right keep
      exact ((e.map (lit m x)).prod_eq).trans h
    rw [jumps]
    change sign s * prod m x (prev++js++keep) +
      sum m x (jumps (!s) (toggle j::prev) keep js) = _
    rw [ih _ _ ht,prod_app,prod_app,sign_not]
    change _ + -sign s * (lit m x (toggle j) * prod m x prev) * prod m x js * prod m x keep =
      sign s * prod m x prev * (lit m x j * prod m x js) * prod m x keep
    rw [lit_toggle]
    ring

structure Switch where
  change : Vec
  fixed : Vec
  den : Int
  weights : Vec
  extra : Int

def Switch.last (s : Switch) := s.change.map toggle ++ s.fixed

def Switch.valid (s : Switch) (m : Mat) (r : Vec) (p : Corner) : Bool :=
  decide ((s.change++s.fixed).Perm p.lits ∧ 0 < s.den ∧ 0 ≤ s.extra ∧
    (∀ k ∈ s.weights, 0 ≤ k) ∧
    scale s.den r = add [s.extra] (combine s.weights (s.last.map (row m))))

theorem dot_nonneg {u v : Vec} (hu : nonnegative u) (hv : nonnegative v) :
    0 ≤ dot u v := by
  induction u generalizing v with
  | nil => simp [dot]
  | cons a u ih =>
    cases v with
    | nil => simp [dot]
    | cons b v =>
      rw [dot]
      exact Int.add_nonneg (Int.mul_nonneg (hu _ (by simp)) (hv _ (by simp)))
        (ih (fun j hj => hu _ (List.mem_cons_of_mem a hj))
          (fun j hj => hv _ (List.mem_cons_of_mem b hj)))

theorem switch_eq {s : Switch} {p : Corner} {m : Mat} {r x : Vec}
    (h : s.valid m r p = true) (hr : value r x < 0) :
    sum m x (jumps p.neg [] s.fixed s.change) = sign p.neg * prod m x p.lits := by
  unfold Switch.valid at h
  obtain ⟨hp,hd,he,hw,hc⟩ := of_decide_eq_true h
  have zero : prod m x (s.change.map toggle ++ [] ++ s.fixed) = 0 := by
    rw [List.append_nil,prod_eq,ind_iff]
    split
    · rename_i hs
      have h1 := congrArg (fun t => dot t (1::x)) hc
      simp only [dot_add,dot_scale,dot_combine] at h1
      rw [show dot [s.extra] (1::x)=s.extra by simp [dot]] at h1
      have ht : 0 ≤ dot s.weights (lin (s.last.map (row m)) (1::x)) := dot_nonneg hw hs
      have hn : s.den * dot r (1::x) < 0 := Int.mul_neg_of_pos_of_neg hd hr
      omega
    · rfl
  rw [jump_eq _ _ _ _ _ _ zero,show prod m x [] = 1 by rfl,mul_one,mul_assoc,← prod_app]
  exact congrArg (sign p.neg * ·) ((hp.map (lit m x)).prod_eq)

def emit (q : Corner × Switch) := jumps q.1.neg [] q.2.fixed q.2.change

theorem aggregate {m : Mat} {r x : Vec} (qs : List (Corner × Switch))
    (h : qs.all (fun q => q.2.valid m r q.1) = true) (hr : value r x < 0) :
    sum m x (qs.flatMap emit) = sum m x (qs.map Prod.fst) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.all_cons] at h
    obtain ⟨hq,ht⟩ := Bool.and_eq_true_iff.mp h
    rw [List.flatMap_cons,sum_app,emit,switch_eq hq hr,ih ht]
    rfl

end TwinCone.Polar
end
section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace TwinCone.Polar

def canonical (v : Vec) : Vec := v.insertionSort (· ≤ ·)
def lex : Vec → Vec → Bool
  | [],_ => true
  | _,[] => false
  | a::as,b::bs => if a=b then lex as bs else decide (a<b)

def order : Nat → List Vec → List Vec
  | 0,l => l.insertionSort (fun a b => lex a b = true)
  | _+1,[] => []
  | n+1,a::l =>
    order n (l.filter (fun b => lex b a)) ++ a :: order n (l.filter (fun b => !lex b a))

theorem order_perm (n : Nat) (l : List Vec) : (order n l).Perm l := by
  induction n generalizing l with
  | zero => exact List.perm_insertionSort _ _
  | succ n ih =>
    cases l with
    | nil => exact List.Perm.refl []
    | cons a l =>
      rw [order]
      have hp := List.filter_append_perm (fun b => lex b a) l
      exact ((ih _).append ((ih _).cons _)).trans (List.perm_middle.trans (hp.cons a))
def norm := order 25

def select (s : Bool) (l : List Corner) : Mat :=
  ((l.filter (fun p => p.neg == s)).map (fun p => canonical p.lits))

theorem select_eq (m : Mat) (x : Vec) (l : List Corner) :
    sum m x l = ((select false l).map (prod m x)).sum - ((select true l).map (prod m x)).sum := by
  induction l with
  | nil => simp [sum,select]
  | cons p l ih =>
    have h : prod m x (canonical p.lits) = prod m x p.lits :=
      ((List.perm_insertionSort (· ≤ ·) p.lits).map (lit m x)).prod_eq
    change sign p.neg * prod m x p.lits + sum m x l = _
    rw [ih]
    cases hp : p.neg <;> simp [sign,select,hp,h] <;> ring

def cancellation (l : List Corner) : Bool :=
  decide (norm (select false l) = norm (select true l))

theorem cancel (m : Mat) (x : Vec) (l : List Corner)
    (h : cancellation l = true) : sum m x l = 0 := by
  unfold cancellation at h
  rw [select_eq]
  have h1 : (norm (select false l)).Perm (select false l) := order_perm _ _
  have h2 : (norm (select true l)).Perm (select true l) := order_perm _ _
  rw [of_decide_eq_true h] at h1
  exact sub_eq_zero.mpr (((h1.symm.trans h2).map (prod m x)).sum_eq)

def test (m : Mat) (r : Vec) (ps : List Corner) (cs : List Switch) : Bool :=
  let qs := ps.zip cs
  decide (qs.map Prod.fst = ps) &&
    (qs.all fun q => q.2.valid m r q.1) && cancellation (qs.flatMap emit)

theorem exterior {m : Mat} {r x : Vec} {ps : List Corner} {cs : List Switch}
    (h : test m r ps cs = true) (hr : value r x < 0) : sum m x ps = 0 := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  have e := aggregate _ h.1.2 hr
  rw [h.1.1] at e
  exact e.symm.trans (cancel _ _ _ h.2)

def internal (ps : List Corner) : Int :=
  (ps.map fun p => sign p.neg * prod [] [] p.lits).sum

theorem liteq (m : Mat) (x : Vec) (h : nonnegative (aff m x)) (j : Int) :
    lit m x j = lit [] [] j := by
  have good (i : Nat) : hit x (m[i]?.getD []) = 1 := by
    cases he : m[i]? with
    | none => simp [hit,value,dot]
    | some v =>
      have hv : v ∈ m := List.mem_of_getElem? he
      have hh : 0 ≤ value v x := h _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
      simp [hit,hh]
  unfold lit row
  split <;> simp [hit_mirror,good,show hit [] [] = 1 by rfl]

theorem interior (m : Mat) (x : Vec) (ps : List Corner)
    (h : nonnegative (aff m x)) (e : internal ps = 1) : sum m x ps = 1 := by
  simpa only [sum,prod,funext (liteq m x h)] using (show sum [] [] ps = 1 from e)

theorem polar (m : Mat) (x : Vec) (ps : List Corner)
    (h : ∀ r ∈ m, ∃ cs : List Switch, test m r ps cs = true)
    (e : internal ps = 1) :
    costs x (ps.map (interp m)) = ind x m := by
  rw [← sum_eq,ind_iff]
  split
  · rename_i hi
    exact interior _ _ _ hi e
  · rename_i ho
    by_contra bad
    apply ho
    intro i hi
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
    obtain ⟨cs,hs⟩ := h r hr
    exact le_of_not_gt (fun hn => bad (exterior hs hn))

end TwinCone.Polar
end
section
set_option autoImplicit false
namespace TwinCone
open Jet4Geometry Jet4Geometry.Todd

def Supply (d : Nat) (w : Vec) (L : Int) (P : Func) (roots : List Cone) (price : Int) : Prop :=
  ∃ ps : List Leaf, checked d w L ps = true ∧ evaluate L P ps = price ∧
    ∀ x : Vec, total ps x = costs x roots

theorem supply_nil (d : Nat) (w : Vec) (L : Int) (P : Func) :
    Supply d w L P [] 0 := ⟨[],rfl,rfl,fun _ => rfl⟩

theorem supply_cons {d : Nat} {w : Vec} {L : Int} {P : Func} {b : Batch} {bs : List Cone}
    {p q : Int} (hb : b.ready w d L = true) (hp : evaluate L P (b.output w) = p)
    (hs : Supply d w L P bs q) :
    Supply d w L P (b.roots ++ bs) (p+q) := by
  obtain ⟨xs,hx,hq,he⟩ := hs
  have hcheck := (Bool.and_eq_true_iff.mp hb).2
  refine ⟨b.output w ++ xs,?_,?_,?_⟩
  · unfold checked at *
    rw [List.all_append,hcheck,hx];rfl
  · unfold evaluate at *
    rw [List.map_append,List.sum_append,hp,hq]
  · intro x
    have app (ys zs : List Leaf) : total (ys++zs) x = total ys x + total zs x := by
      simp [total]
    rw [app,he,Batch.sound hb,costs_append]

theorem supply_count5 {w : Vec} {L : Int} {roots : List Cone} {n : Nat}
    (hL : L ≠ 0) (hs : Supply 5 w L p5 roots (n*(360*(-2*L)^5)))
    (S : Finset Vec) (hd : ∀ x ∈ S, (x : Vec).length=5)
    (hc : ∀ x : Vec, x.length=5 → costs x roots = if x ∈ S then 1 else 0) :
    S.card = n := by
  obtain ⟨ps,hp,he,hz⟩ := hs
  exact count5 hL hp he S hd (fun x hx => (hz x).trans (hc x hx))

theorem supply_count6 {w : Vec} {L : Int} {roots : List Cone} {n : Nat}
    (hL : L ≠ 0) (hs : Supply 6 w L p6 roots (n*(45360*(-2*L)^6)))
    (S : Finset Vec) (hd : ∀ x ∈ S, (x : Vec).length=6)
    (hc : ∀ x : Vec, x.length=6 → costs x roots = if x ∈ S then 1 else 0) :
    S.card = n := by
  obtain ⟨ps,hp,he,hz⟩ := hs
  exact count6 hL hp he S hd (fun x hx => (hz x).trans (hc x hx))

end TwinCone
end
section
set_option autoImplicit false
namespace TwinCone.Polar

def Cover (m : Mat) (ps : List Corner) (rs : Mat) : Prop :=
  ∀ r ∈ rs, ∃ cs : List Switch, test m r ps cs = true

theorem empty (m : Mat) (ps : List Corner) : Cover m ps [] := by simp [Cover]

theorem enter {m rs : Mat} {r : Vec} {ps : List Corner} {cs : List Switch}
    (hr : test m r ps cs = true) (hs : Cover m ps rs) : Cover m ps (r::rs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|h
  · exact ⟨cs,hr⟩
  · exact hs y h

theorem full5 {m : Mat} {w : Vec} {L : Int} {ps : List Corner} {n : Nat}
    (h1 : Cover m ps m) (h2 : internal ps = 1)
    (hL : L ≠ 0) (hs : Supply 5 w L Jet4Geometry.Todd.p5
      (ps.map (interp m)) (n*(360*(-2*L)^5)))
    (S : Finset Vec) (hd : ∀ x ∈ S, (x : Vec).length=5)
    (hc : ∀ x : Vec, x.length=5 → ind x m = if x ∈ S then 1 else 0) :
    S.card = n :=
  supply_count5 hL hs S hd (fun x hx => (polar m x ps h1 h2).trans (hc x hx))

theorem full6 {m : Mat} {w : Vec} {L : Int} {ps : List Corner} {n : Nat}
    (h1 : Cover m ps m) (h2 : internal ps = 1)
    (hL : L ≠ 0) (hs : Supply 6 w L Jet4Geometry.Todd.p6
      (ps.map (interp m)) (n*(45360*(-2*L)^6)))
    (S : Finset Vec) (hd : ∀ x ∈ S, (x : Vec).length=6)
    (hc : ∀ x : Vec, x.length=6 → ind x m = if x ∈ S then 1 else 0) :
    S.card = n :=
  supply_count6 hL hs S hd (fun x hx => (polar m x ps h1 h2).trans (hc x hx))
end TwinCone.Polar
end
section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace TwinBudget

structure V where
  a : Int
  b : Int
  c : Int
  f : Int
  r : Int
  u : Int
  v : Int
  g : Int
  deriving DecidableEq

def add (x y : V) : V := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.f+y.f,x.r+y.r,x.u+y.u,x.v+y.v,x.g+y.g⟩
def mul (n : Int) (x : V) : V := ⟨n*x.a,n*x.b,n*x.c,n*x.f,n*x.r,n*x.u,n*x.v,n*x.g⟩
def dot (x y : V) : Int :=
  x.a*y.a+x.b*y.b+x.c*y.c+x.f*y.f+x.r*y.r+x.u*y.u+x.v*y.v+x.g*y.g
def zero : V := ⟨0,0,0,0,0,0,0,0⟩
def ea : V := ⟨1,0,0,0,0,0,0,0⟩
def eb : V := ⟨0,1,0,0,0,0,0,0⟩
def ec : V := ⟨0,0,1,0,0,0,0,0⟩
def ef : V := ⟨0,0,0,1,0,0,0,0⟩
def er : V := ⟨0,0,0,0,1,0,0,0⟩
def eu : V := ⟨0,0,0,0,0,1,0,0⟩
def ev : V := ⟨0,0,0,0,0,0,1,0⟩
def eg : V := ⟨0,0,0,0,0,0,0,1⟩

theorem add_shuffle (a b c d : V) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  simp only [add,V.mk.injEq]
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
theorem mul_add (n : Int) (a b : V) : mul n (add a b) = add (mul n a) (mul n b) := by
  simp [mul,add,_root_.mul_add]
theorem mul_mul (n m : Int) (a : V) : mul n (mul m a) = mul (n*m) a := by
  simp [mul,mul_assoc]
theorem add_mul (n m : Int) (a : V) : mul (n+m) a = add (mul n a) (mul m a) := by
  simp [mul,add,_root_.add_mul]
theorem dot_add (x y z : V) : dot x (add y z) = dot x y + dot x z := by
  simp only [dot,add];ring
theorem dot_mul (x y : V) (n : Int) : dot x (mul n y) = n * dot x y := by
  simp only [dot,mul];ring
theorem dot_update (x y z : V) (n : Int) :
    dot (add x (mul n y)) z = dot x z + n*dot y z := by
  simp only [dot,add,mul];ring

structure Row where
  ray : V
  coord : V
  height : Int

def combine : List Row → V → V
  | [],_ => zero
  | t::ts,x => add (mul (dot t.coord x) t.ray) (combine ts x)

theorem combine_add (ts : List Row) (x y : V) :
    combine ts (add x y) = add (combine ts x) (combine ts y) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [combine,dot_add,add_mul,ih,combine,combine,add_shuffle]

theorem combine_mul (ts : List Row) (n : Int) (x : V) :
    combine ts (mul n x) = mul n (combine ts x) := by
  induction ts with
  | nil => simp [combine,mul,zero]
  | cons t ts ih => rw [combine,dot_mul,ih,combine,mul_add,mul_mul]

def reco (ts : List Row) : Bool :=
  decide (combine ts ea = ea ∧ combine ts eb = eb ∧ combine ts ec = ec ∧
    combine ts ef = ef ∧ combine ts er = er ∧ combine ts eu = eu ∧
    combine ts ev = ev ∧ combine ts eg = eg)

theorem expand (x : V) :
    x = add (mul x.a ea) (add (mul x.b eb) (add (mul x.c ec) (add (mul x.f ef)
      (add (mul x.r er) (add (mul x.u eu) (add (mul x.v ev) (mul x.g eg))))))) := by
  simp [ea,eb,ec,ef,er,eu,ev,eg,add,mul]

theorem recover (ts : List Row) (h : reco ts = true) (x : V) : combine ts x = x := by
  unfold reco at h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := of_decide_eq_true h
  rw [expand x]
  simp only [combine_add,combine_mul,h1,h2,h3,h4,h5,h6,h7,h8]

structure Cell where
  price : V
  rows : List Row

def admissible (rays facets prices : List V) (p : V) (r : Row) : Bool :=
  decide (r.ray ∈ rays ∧ (r.coord ∈ facets ∨
    (0 < r.height ∧ add p (mul r.height r.coord) ∈ prices)))

def check (rays facets : List V) (cells : List Cell) : Bool :=
  !cells.isEmpty && cells.all fun c =>
    reco c.rows && c.rows.all (admissible rays facets (cells.map Cell.price) c.price)

theorem min_price (cells : List Cell) (hne : cells.isEmpty = false) (x : V) :
    ∃ c ∈ cells, ∀ p ∈ cells.map Cell.price, dot c.price x ≤ dot p x := by
  induction cells with
  | nil => simp at hne
  | cons c cells ih =>
    cases hs : cells.isEmpty with
    | true =>
      have he : cells = [] := List.isEmpty_iff.mp hs
      subst cells
      exact ⟨c,by simp,by simp⟩
    | false =>
      obtain ⟨d,hd,hmin⟩ := ih hs
      by_cases h : dot c.price x ≤ dot d.price x
      · refine ⟨c,by simp,?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl|hm
        · exact le_rfl
        · exact h.trans (hmin p hm)
      · refine ⟨d,List.mem_cons_of_mem c hd,?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl|hm
        · omega
        · exact hmin p hm

theorem repeated (P : V → Prop) (hz : P zero) (ha : ∀ x y, P x → P y → P (add x y))
    (v : V) (hv : P v) (n : Int) (hn : 0 ≤ n) : P (mul n v) := by
  have aux (m : Nat) : P (mul m v) := by
    induction m with
    | zero => simpa [zero,mul] using hz
    | succ m ih =>
      rw [Int.natCast_succ,add_mul]
      exact ha _ _ ih (by simpa [mul] using hv)
  simpa [Int.toNat_of_nonneg hn] using aux n.toNat

/-- Choose a minimum-price chart. Its coordinate forms are nonnegative
by either a defining constraint or comparison to an adjacent chart. -/
theorem complete (rays facets : List V) (cells : List Cell)
    (test : check rays facets cells = true)
    (x : V) (hx : ∀ a ∈ facets, 0 ≤ dot a x)
    (P : V → Prop) (hz : P zero) (ha : ∀ x y, P x → P y → P (add x y))
    (base : ∀ v ∈ rays, P v) : P x := by
  unfold check at test
  obtain ⟨hne,hcells⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨c,hc,hmin⟩ := min_price cells (by simpa using hne) x
  obtain ⟨hrec,hrows⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcells c hc)
  have aux (ts : List Row) (ht : ∀ t ∈ ts, admissible rays facets (cells.map Cell.price) c.price t = true) :
      P (combine ts x) := by
    induction ts with
    | nil => exact hz
    | cons t ts ih =>
      have hh := ht t (by simp)
      unfold admissible at hh
      obtain ⟨hR,hF⟩ := of_decide_eq_true hh
      rw [combine]
      apply ha
      · refine repeated P hz ha t.ray (base _ hR) _ ?_
        rcases hF with h|⟨hp,hm⟩
        · exact hx _ h
        · have h := hmin _ hm
          rw [dot_update] at h
          by_contra hn
          have := Int.mul_neg_of_pos_of_neg hp (show dot t.coord x < 0 by omega)
          omega
      · exact ih (fun q hq => ht q (List.mem_cons_of_mem _ hq))
  rw [← recover c.rows hrec x]
  exact aux c.rows (List.all_eq_true.mp hrows)

end TwinBudget
end
section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
namespace TwinBudget

def rays : List V := [
  ⟨1,0,0,0,1,0,0,1⟩,
  ⟨1,0,0,0,2,1,1,2⟩,
  ⟨1,0,0,0,3,1,2,3⟩,
  ⟨1,1,0,0,1,1,1,2⟩,
  ⟨1,1,0,0,2,1,2,3⟩,
  ⟨1,0,1,0,2,1,1,3⟩,
  ⟨2,0,1,0,1,0,1,2⟩,
  ⟨1,3,0,0,1,2,2,3⟩,
  ⟨2,3,0,0,3,3,4,6⟩,
  ⟨2,1,0,1,1,1,0,2⟩,
  ⟨1,0,0,0,0,0,0,0⟩,
  ⟨0,1,0,0,0,0,0,0⟩,
  ⟨0,0,1,0,0,0,0,0⟩,
  ⟨0,0,0,1,0,0,0,0⟩,
  ⟨0,0,0,0,1,0,0,0⟩,
  ⟨0,0,0,0,0,1,0,0⟩,
  ⟨0,0,0,0,0,0,1,0⟩,
  ⟨0,0,0,0,0,0,0,-1⟩]
def facets : List V := [
  ⟨1,0,0,0,0,0,0,0⟩,
  ⟨0,1,0,0,0,0,0,0⟩,
  ⟨0,0,1,0,0,0,0,0⟩,
  ⟨0,0,0,1,0,0,0,0⟩,
  ⟨0,0,0,0,1,0,0,0⟩,
  ⟨0,0,0,0,0,1,0,0⟩,
  ⟨0,0,0,0,0,0,1,0⟩,
  ⟨0,0,0,0,1,1,1,-1⟩,
  ⟨0,0,0,0,5,1,1,-3⟩,
  ⟨0,0,0,0,4,0,1,-2⟩,
  ⟨0,0,0,0,4,1,0,-2⟩,
  ⟨0,0,0,0,3,0,0,-1⟩,
  ⟨0,0,0,1,1,0,1,-1⟩,
  ⟨0,0,1,0,1,1,0,-1⟩,
  ⟨0,1,0,0,7,0,1,-4⟩,
  ⟨0,1,0,0,6,0,0,-3⟩,
  ⟨0,1,1,0,3,0,0,-2⟩,
  ⟨0,1,0,0,1,0,1,-1⟩,
  ⟨0,1,1,0,1,0,0,-1⟩,
  ⟨1,2,1,0,6,0,1,-5⟩,
  ⟨3,4,0,0,16,0,4,-13⟩,
  ⟨1,0,0,0,2,2,2,-3⟩,
  ⟨3,0,0,0,8,4,4,-9⟩,
  ⟨1,0,1,0,2,2,1,-3⟩,
  ⟨3,4,0,0,12,0,0,-9⟩,
  ⟨3,0,0,0,4,0,4,-5⟩,
  ⟨3,0,0,0,4,4,0,-5⟩,
  ⟨1,0,0,0,0,0,2,-1⟩,
  ⟨1,0,0,0,0,2,0,-1⟩,
  ⟨1,0,1,0,0,0,1,-1⟩,
  ⟨3,0,0,0,0,0,0,-1⟩]
def cells : List Cell := [
  ⟨⟨0,0,4,0,1,0,7,-1⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨0,0,0,0,0,0,-2,1⟩,1⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,0,0,0,0,0,1,0⟩,0⟩,⟨⟨1,0,0,0,0,0,0,0⟩,⟨1,0,0,0,0,0,1,-1⟩,10⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨0,1,0,0,0,0,-1,0⟩,6⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0,0⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,1,0,0,0⟩,⟨0,0,0,0,1,0,1,-1⟩,1⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,0,0,0,0,1,-1,0⟩,6⟩]⟩,
  ⟨⟨0,0,4,0,1,0,5,0⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,0,0,0,0,0,1,0⟩,0⟩,⟨⟨1,0,0,0,0,0,0,0⟩,⟨1,0,0,0,0,0,-1,0⟩,4⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨0,1,0,0,0,0,-1,0⟩,4⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0,0⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,1,0,0,0⟩,⟨0,0,0,0,1,0,-1,0⟩,4⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,0,0,0,0,1,-1,0⟩,4⟩,⟨⟨0,0,0,0,0,0,0,-1⟩,⟨0,0,0,0,0,0,2,-1⟩,1⟩]⟩,
  ⟨⟨0,0,4,0,2,0,8,-2⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨0,0,0,0,2,0,0,-1⟩,10⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,0,0,0,0,0,1,0⟩,0⟩,⟨⟨2,1,0,1,1,1,0,2⟩,⟨0,0,0,0,-1,0,-1,1⟩,1⟩,⟨⟨1,0,0,0,0,0,0,0⟩,⟨1,0,0,0,0,0,1,-1⟩,10⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨0,1,0,0,1,0,0,-1⟩,10⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0,0⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,1,0,1,-1⟩,0⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,0,0,0,1,1,0,-1⟩,11⟩]⟩,
  ⟨⟨20,0,4,0,22,0,28,-32⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨3,0,0,0,4,0,4,-5⟩,0⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨-1,0,0,0,0,0,-1,1⟩,20⟩,⟨⟨1,3,0,0,1,2,2,3⟩,⟨-1,0,0,0,-2,0,-1,2⟩,10⟩,⟨⟨2,1,0,1,1,1,0,2⟩,⟨0,0,0,0,-1,0,-1,1⟩,20⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨0,1,0,0,3,0,0,-2⟩,31⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨1,0,1,0,0,0,1,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,1,0,1,-1⟩,0⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,0,0,0,1,1,0,-1⟩,31⟩]⟩,
  ⟨⟨19,7,4,0,15,0,1,-18⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨3,0,0,0,0,0,0,-1⟩,0⟩,⟨⟨1,1,0,0,2,1,2,3⟩,⟨0,1,0,0,3,0,0,-2⟩,23⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨0,-1,0,0,-1,0,0,1⟩,1⟩,⟨⟨2,3,0,0,3,3,4,6⟩,⟨-1,0,0,0,-1,0,0,1⟩,13⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,1,1,0,1,0,0,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,0,0,0,1,1,0,-1⟩,23⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨1,-1,0,0,-1,0,1,0⟩,1⟩]⟩,
  ⟨⟨6,7,4,0,2,0,1,-5⟩,[⟨⟨1,0,0,0,3,1,2,3⟩,⟨1,0,0,0,1,0,0,-1⟩,13⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨3,0,0,0,0,0,0,-1⟩,0⟩,⟨⟨1,1,0,0,2,1,2,3⟩,⟨-3,1,0,0,0,0,0,1⟩,1⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨0,-1,0,0,-1,0,0,1⟩,1⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,1,1,0,1,0,0,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨-1,0,0,0,0,1,0,0⟩,3⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨1,-1,0,0,-1,0,1,0⟩,1⟩]⟩,
  ⟨⟨13,0,4,0,2,0,1,-5⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨3,0,0,0,0,0,0,-1⟩,0⟩,⟨⟨1,1,0,0,2,1,2,3⟩,⟨-1,0,0,0,1,0,0,0⟩,13⟩,⟨⟨1,3,0,0,1,2,2,3⟩,⟨-1,0,0,0,-1,0,0,1⟩,1⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨1,1,0,0,2,0,0,-2⟩,6⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0,0⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,0,0,0,1,1,0,-1⟩,24⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨1,0,0,0,0,0,1,-1⟩,7⟩]⟩,
  ⟨⟨6,6,4,0,1,0,1,-4⟩,[⟨⟨1,0,0,0,3,1,2,3⟩,⟨1,-1,0,0,0,0,0,0⟩,6⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨3,0,0,0,0,0,0,-1⟩,0⟩,⟨⟨1,1,0,0,2,1,2,3⟩,⟨-3,1,0,0,0,0,0,1⟩,1⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0,0⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,1,0,0,0⟩,⟨0,1,0,0,1,0,0,-1⟩,1⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨-1,0,0,0,0,1,0,0⟩,3⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨1,0,0,0,0,0,1,-1⟩,1⟩]⟩,
  ⟨⟨12,0,4,0,1,0,1,-4⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨3,0,0,0,0,0,0,-1⟩,0⟩,⟨⟨1,1,0,0,2,1,2,3⟩,⟨-2,0,0,0,0,0,0,1⟩,4⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨-1,1,0,0,0,0,0,0⟩,6⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0,0⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,1,0,0,0⟩,⟨1,0,0,0,1,0,0,-1⟩,1⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨-1,0,0,0,0,1,0,0⟩,9⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨1,0,0,0,0,0,1,-1⟩,7⟩]⟩,
  ⟨⟨19,6,4,0,14,0,1,-17⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨3,0,0,0,0,0,0,-1⟩,0⟩,⟨⟨1,1,0,0,2,1,2,3⟩,⟨0,1,0,0,3,0,0,-2⟩,24⟩,⟨⟨1,3,0,0,1,2,2,3⟩,⟨0,1,0,0,1,0,0,-1⟩,1⟩,⟨⟨2,3,0,0,3,3,4,6⟩,⟨-1,-1,0,0,-2,0,0,2⟩,6⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0,0⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,0,0,0,1,1,0,-1⟩,24⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨1,0,0,0,0,0,1,-1⟩,1⟩]⟩,
  ⟨⟨19,0,4,0,1,0,8,-11⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨3,0,0,0,0,0,0,-1⟩,0⟩,⟨⟨1,1,0,0,2,1,2,3⟩,⟨-1,0,0,0,0,0,1,0⟩,9⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨-1,0,0,0,0,0,-1,1⟩,7⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨-2,1,0,0,0,0,-1,1⟩,6⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨1,0,1,0,0,0,1,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,1,0,0,0⟩,⟨1,0,0,0,1,0,0,-1⟩,1⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨-1,0,0,0,0,1,0,0⟩,9⟩]⟩,
  ⟨⟨20,0,4,0,2,0,8,-12⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨3,0,0,0,0,0,0,-1⟩,0⟩,⟨⟨1,1,0,0,2,1,2,3⟩,⟨0,0,0,0,1,0,1,-1⟩,20⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨-1,0,0,0,0,0,-1,1⟩,7⟩,⟨⟨1,3,0,0,1,2,2,3⟩,⟨-1,0,0,0,-1,0,0,1⟩,1⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨0,1,0,0,2,0,-1,-1⟩,6⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨1,0,1,0,0,0,1,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,0,0,0,1,1,0,-1⟩,31⟩]⟩,
  ⟨⟨7,6,4,0,1,0,2,-5⟩,[⟨⟨1,0,0,0,3,1,2,3⟩,⟨2,-1,0,0,0,0,1,-1⟩,6⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨3,0,0,0,0,0,0,-1⟩,0⟩,⟨⟨1,1,0,0,2,1,2,3⟩,⟨-3,1,0,0,0,0,0,1⟩,1⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨-1,0,0,0,0,0,-1,1⟩,1⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨1,0,1,0,0,0,1,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,1,0,0,0⟩,⟨-1,1,0,0,1,0,-1,0⟩,1⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨-1,0,0,0,0,1,0,0⟩,3⟩]⟩,
  ⟨⟨20,6,4,0,14,0,2,-18⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨3,0,0,0,0,0,0,-1⟩,0⟩,⟨⟨1,1,0,0,2,1,2,3⟩,⟨0,1,0,0,3,0,0,-2⟩,25⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨-1,0,0,0,0,0,-1,1⟩,1⟩,⟨⟨1,3,0,0,1,2,2,3⟩,⟨-1,1,0,0,1,0,-1,0⟩,1⟩,⟨⟨2,3,0,0,3,3,4,6⟩,⟨0,-1,0,0,-2,0,1,1⟩,6⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨1,0,1,0,0,0,1,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,0,0,0,1,1,0,-1⟩,25⟩]⟩,
  ⟨⟨0,0,4,0,33,11,8,-23⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,0,0,0,5,1,1,-3⟩,0⟩,⟨⟨2,0,1,0,1,0,1,2⟩,⟨0,0,0,0,-1,-1,0,1⟩,11⟩,⟨⟨1,3,0,0,1,2,2,3⟩,⟨0,0,0,0,-2,0,0,1⟩,10⟩,⟨⟨2,1,0,1,1,1,0,2⟩,⟨0,0,0,0,-1,0,-1,1⟩,7⟩,⟨⟨1,0,0,0,0,0,0,0⟩,⟨1,0,0,0,1,1,1,-2⟩,20⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨0,1,0,0,2,-1,0,-1⟩,11⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,1,1,0,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,1,0,1,-1⟩,0⟩]⟩,
  ⟨⟨10,0,4,0,13,21,8,-23⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨1,0,0,0,2,1,0,-2⟩,10⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨1,0,0,0,0,2,0,-1⟩,0⟩,⟨⟨1,1,0,0,2,1,2,3⟩,⟨0,0,0,0,1,0,1,-1⟩,10⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨-1,0,0,0,-1,-1,-1,2⟩,7⟩,⟨⟨2,0,1,0,1,0,1,2⟩,⟨0,0,0,0,-1,-1,0,1⟩,12⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨-1,1,0,0,-1,-2,-1,2⟩,7⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨1,0,1,0,2,2,1,-3⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩]⟩,
  ⟨⟨3,0,4,0,1,9,1,-4⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨1,0,0,0,0,-1,0,0⟩,9⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨1,0,0,0,0,2,0,-1⟩,0⟩,⟨⟨1,1,0,0,2,1,2,3⟩,⟨-1,0,0,0,0,-1,0,1⟩,3⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨0,1,0,0,0,-1,0,0⟩,6⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0,0⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,1,0,0,0⟩,⟨0,0,0,0,1,1,0,-1⟩,5⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨1,0,0,0,0,0,1,-1⟩,7⟩]⟩,
  ⟨⟨3,6,4,0,1,3,1,-4⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨1,0,0,0,0,-1,0,0⟩,3⟩,⟨⟨1,0,0,0,3,1,2,3⟩,⟨0,-1,0,0,0,1,0,0⟩,6⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨1,0,0,0,0,2,0,-1⟩,0⟩,⟨⟨1,1,0,0,2,1,2,3⟩,⟨-1,1,0,0,0,-2,0,1⟩,1⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0,0⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,1,0,0,0⟩,⟨0,1,0,0,1,0,0,-1⟩,1⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨1,0,0,0,0,0,1,-1⟩,1⟩]⟩,
  ⟨⟨10,0,4,0,1,9,8,-11⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨1,0,0,0,0,-1,0,0⟩,9⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨1,0,0,0,0,2,0,-1⟩,0⟩,⟨⟨1,1,0,0,2,1,2,3⟩,⟨0,0,0,0,0,-1,1,0⟩,9⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨-1,0,0,0,0,0,-1,1⟩,7⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨-1,1,0,0,0,-1,-1,1⟩,6⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨1,0,1,0,0,0,1,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,1,0,0,0⟩,⟨0,0,0,0,1,1,0,-1⟩,12⟩]⟩,
  ⟨⟨4,6,4,0,1,3,2,-5⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨1,0,0,0,0,-1,0,0⟩,3⟩,⟨⟨1,0,0,0,3,1,2,3⟩,⟨1,-1,0,0,0,1,1,-1⟩,6⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨1,0,0,0,0,2,0,-1⟩,0⟩,⟨⟨1,1,0,0,2,1,2,3⟩,⟨-1,1,0,0,0,-2,0,1⟩,1⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨-1,0,0,0,0,0,-1,1⟩,1⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨1,0,1,0,0,0,1,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,1,0,0,0⟩,⟨-1,1,0,0,1,0,-1,0⟩,1⟩]⟩,
  ⟨⟨3,0,4,0,6,14,1,-9⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨1,0,0,0,2,1,0,-2⟩,10⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨1,0,0,0,0,2,0,-1⟩,0⟩,⟨⟨1,1,0,0,2,1,2,3⟩,⟨-1,0,0,0,0,-1,0,1⟩,3⟩,⟨⟨2,0,1,0,1,0,1,2⟩,⟨0,0,0,0,-1,-1,0,1⟩,5⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨0,1,0,0,0,-1,0,0⟩,7⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,1,1,0,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨1,0,0,0,1,1,1,-2⟩,7⟩]⟩,
  ⟨⟨3,7,4,0,2,3,1,-5⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨1,0,0,0,0,-1,0,0⟩,3⟩,⟨⟨1,0,0,0,3,1,2,3⟩,⟨0,0,0,0,1,1,0,-1⟩,4⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨1,0,0,0,0,2,0,-1⟩,0⟩,⟨⟨1,1,0,0,2,1,2,3⟩,⟨-1,1,0,0,0,-2,0,1⟩,1⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨0,-1,0,0,-1,0,0,1⟩,1⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,1,1,0,1,0,0,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨1,-1,0,0,-1,0,1,0⟩,1⟩]⟩,
  ⟨⟨3,7,4,0,6,7,1,-9⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨1,0,0,0,2,1,0,-2⟩,16⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨1,0,0,0,0,2,0,-1⟩,0⟩,⟨⟨1,1,0,0,2,1,2,3⟩,⟨-1,1,0,0,0,-2,0,1⟩,3⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨0,-1,0,0,0,1,0,0⟩,7⟩,⟨⟨2,0,1,0,1,0,1,2⟩,⟨0,0,0,0,-1,-1,0,1⟩,4⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,1,1,0,1,0,0,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨1,-1,0,0,1,2,1,-2⟩,7⟩]⟩,
  ⟨⟨0,0,4,0,26,11,1,-16⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,0,0,0,4,1,0,-2⟩,0⟩,⟨⟨2,0,1,0,1,0,1,2⟩,⟨0,0,0,0,-1,-1,0,1⟩,11⟩,⟨⟨1,3,0,0,1,2,2,3⟩,⟨0,0,0,0,-2,0,0,1⟩,10⟩,⟨⟨1,0,0,0,0,0,0,0⟩,⟨1,0,0,0,0,1,0,-1⟩,13⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨0,1,0,0,2,-1,0,-1⟩,11⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,1,1,0,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨0,0,0,0,1,0,1,-1⟩,7⟩]⟩,
  ⟨⟨4,0,4,0,1,0,1,0⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨1,0,0,0,0,0,0,0⟩,0⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨-1,1,0,0,0,0,0,0⟩,4⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0,0⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,1,0,0,0⟩,⟨-1,0,0,0,1,0,0,0⟩,4⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨-1,0,0,0,0,1,0,0⟩,4⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨-1,0,0,0,0,0,1,0⟩,4⟩,⟨⟨0,0,0,0,0,0,0,-1⟩,⟨2,0,0,0,0,0,0,-1⟩,4⟩]⟩,
  ⟨⟨0,0,4,0,13,11,8,-13⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨0,0,0,0,2,0,0,-1⟩,10⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,0,0,0,1,1,1,-1⟩,0⟩,⟨⟨2,0,1,0,1,0,1,2⟩,⟨0,0,0,0,-1,-1,0,1⟩,11⟩,⟨⟨2,1,0,1,1,1,0,2⟩,⟨0,0,0,0,-1,0,-1,1⟩,7⟩,⟨⟨1,0,0,0,0,0,0,0⟩,⟨1,0,0,0,1,1,1,-2⟩,10⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨0,1,0,0,0,-1,0,0⟩,10⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,1,1,0,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,1,0,1,-1⟩,0⟩]⟩,
  ⟨⟨0,0,4,0,22,0,8,-12⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,0,0,0,4,0,1,-2⟩,0⟩,⟨⟨1,3,0,0,1,2,2,3⟩,⟨0,0,0,0,-2,0,0,1⟩,10⟩,⟨⟨2,1,0,1,1,1,0,2⟩,⟨0,0,0,0,-1,0,-1,1⟩,7⟩,⟨⟨1,0,0,0,0,0,0,0⟩,⟨1,0,0,0,0,0,1,-1⟩,20⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨0,1,0,0,3,0,0,-2⟩,11⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0,0⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,1,0,1,-1⟩,0⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,0,0,0,1,1,0,-1⟩,11⟩]⟩,
  ⟨⟨0,0,4,0,1,4,1,0⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,0,0,0,0,1,0,0⟩,0⟩,⟨⟨1,0,0,0,0,0,0,0⟩,⟨1,0,0,0,0,-1,0,0⟩,4⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨0,1,0,0,0,-1,0,0⟩,4⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0,0⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,1,0,0,0⟩,⟨0,0,0,0,1,-1,0,0⟩,4⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨0,0,0,0,0,-1,1,0⟩,4⟩,⟨⟨0,0,0,0,0,0,0,-1⟩,⟨0,0,0,0,0,2,0,-1⟩,1⟩]⟩,
  ⟨⟨0,0,4,0,1,6,1,-1⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨0,0,0,0,0,-2,0,1⟩,1⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,0,0,0,0,1,0,0⟩,0⟩,⟨⟨1,0,0,0,0,0,0,0⟩,⟨1,0,0,0,0,1,0,-1⟩,3⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨0,1,0,0,0,-1,0,0⟩,6⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0,0⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,1,0,0,0⟩,⟨0,0,0,0,1,1,0,-1⟩,5⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨0,0,0,0,0,-1,1,0⟩,6⟩]⟩,
  ⟨⟨0,0,4,0,6,11,1,-6⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨0,0,0,0,2,0,0,-1⟩,10⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,0,0,0,0,1,0,0⟩,0⟩,⟨⟨2,0,1,0,1,0,1,2⟩,⟨0,0,0,0,-1,-1,0,1⟩,5⟩,⟨⟨1,0,0,0,0,0,0,0⟩,⟨1,0,0,0,0,1,0,-1⟩,3⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨0,1,0,0,0,-1,0,0⟩,10⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,1,1,0,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨0,0,0,0,1,0,1,-1⟩,7⟩]⟩,
  ⟨⟨0,0,4,0,15,0,1,-5⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,0,0,0,3,0,0,-1⟩,0⟩,⟨⟨1,3,0,0,1,2,2,3⟩,⟨0,0,0,0,-2,0,0,1⟩,5⟩,⟨⟨1,0,0,0,0,0,0,0⟩,⟨1,0,0,0,-1,0,0,0⟩,13⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨0,1,0,0,3,0,0,-2⟩,11⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0,0⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,0,0,0,1,1,0,-1⟩,11⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨0,0,0,0,1,0,1,-1⟩,7⟩]⟩,
  ⟨⟨0,11,4,0,55,0,8,-34⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,1,0,0,7,0,1,-4⟩,0⟩,⟨⟨2,0,1,0,1,0,1,2⟩,⟨0,-1,0,0,-3,0,0,2⟩,11⟩,⟨⟨1,3,0,0,1,2,2,3⟩,⟨0,0,0,0,-2,0,0,1⟩,20⟩,⟨⟨2,1,0,1,1,1,0,2⟩,⟨0,0,0,0,-1,0,-1,1⟩,7⟩,⟨⟨1,0,0,0,0,0,0,0⟩,⟨1,1,0,0,3,0,1,-3⟩,20⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,1,1,0,3,0,0,-2⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,1,0,1,-1⟩,0⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,-1,0,0,-2,1,0,1⟩,11⟩]⟩,
  ⟨⟨3,7,4,0,1,1,2,-4⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨1,0,0,0,0,-1,0,0⟩,1⟩,⟨⟨1,0,0,0,2,1,1,2⟩,⟨1,-1,0,0,0,2,0,-1⟩,1⟩,⟨⟨1,0,0,0,3,1,2,3⟩,⟨0,0,0,0,0,-1,1,0⟩,1⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,1,0,0,0,0,0,0⟩,0⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨-1,0,0,0,0,0,-1,1⟩,1⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨1,0,1,0,0,0,1,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,1,0,0,0⟩,⟨-1,1,0,0,1,0,-1,0⟩,1⟩]⟩,
  ⟨⟨4,7,4,0,1,0,2,-4⟩,[⟨⟨1,0,0,0,2,1,1,2⟩,⟨3,-1,0,0,0,0,0,-1⟩,1⟩,⟨⟨1,0,0,0,3,1,2,3⟩,⟨-1,0,0,0,0,0,1,0⟩,1⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,1,0,0,0,0,0,0⟩,0⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨-1,0,0,0,0,0,-1,1⟩,1⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨1,0,1,0,0,0,1,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,1,0,0,0⟩,⟨-1,1,0,0,1,0,-1,0⟩,1⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨-1,0,0,0,0,1,0,0⟩,1⟩]⟩,
  ⟨⟨3,7,4,0,1,0,3,-4⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨1,0,0,0,0,0,-1,0⟩,1⟩,⟨⟨1,0,0,0,2,1,1,2⟩,⟨1,-1,0,0,0,0,2,-1⟩,7⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,1,0,0,0,0,0,0⟩,0⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨-1,0,0,0,0,0,-1,1⟩,2⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨1,0,1,0,0,0,1,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,1,0,0,0⟩,⟨-1,1,0,0,1,0,-1,0⟩,2⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,0,0,0,0,1,-1,0⟩,1⟩]⟩,
  ⟨⟨0,10,4,0,5,0,1,-5⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨0,1,0,0,3,0,0,-2⟩,1⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,1,0,0,0,0,0,0⟩,0⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨0,-1,0,0,-1,0,0,1⟩,4⟩,⟨⟨1,0,0,0,0,0,0,0⟩,⟨1,-1,0,0,-2,0,0,1⟩,1⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,1,1,0,1,0,0,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,0,0,0,1,1,0,-1⟩,1⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨0,0,0,0,1,0,1,-1⟩,7⟩]⟩,
  ⟨⟨2,8,4,0,2,1,1,-4⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨1,0,0,0,0,-1,0,0⟩,1⟩,⟨⟨1,0,0,0,2,1,1,2⟩,⟨1,-1,0,0,0,2,0,-1⟩,1⟩,⟨⟨1,0,0,0,3,1,2,3⟩,⟨-1,1,0,0,1,-1,0,0⟩,1⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,1,0,0,0,0,0,0⟩,0⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨0,-1,0,0,-1,0,0,1⟩,1⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,1,1,0,1,0,0,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨1,-1,0,0,-1,0,1,0⟩,1⟩]⟩,
  ⟨⟨3,8,4,0,2,0,1,-4⟩,[⟨⟨1,0,0,0,2,1,1,2⟩,⟨3,-1,0,0,0,0,0,-1⟩,1⟩,⟨⟨1,0,0,0,3,1,2,3⟩,⟨-2,1,0,0,1,0,0,0⟩,1⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,1,0,0,0,0,0,0⟩,0⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨0,-1,0,0,-1,0,0,1⟩,1⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,1,1,0,1,0,0,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨-1,0,0,0,0,1,0,0⟩,1⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨1,-1,0,0,-1,0,1,0⟩,1⟩]⟩,
  ⟨⟨1,9,4,0,3,0,1,-4⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨2,-1,0,0,-1,0,0,0⟩,1⟩,⟨⟨1,0,0,0,2,1,1,2⟩,⟨-1,1,0,0,2,0,0,-1⟩,1⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,1,0,0,0,0,0,0⟩,0⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨0,-1,0,0,-1,0,0,1⟩,2⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,1,1,0,1,0,0,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨1,-1,0,0,-1,1,0,0⟩,1⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨1,-1,0,0,-1,0,1,0⟩,2⟩]⟩,
  ⟨⟨0,11,4,0,8,0,1,-7⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,1,0,0,0,0,0,0⟩,0⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨0,0,0,0,2,0,0,-1⟩,20⟩,⟨⟨2,0,1,0,1,0,1,2⟩,⟨0,-1,0,0,-3,0,0,2⟩,1⟩,⟨⟨1,0,0,0,0,0,0,0⟩,⟨1,1,0,0,4,0,0,-3⟩,19⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,1,1,0,1,0,0,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,-1,0,0,-2,1,0,1⟩,1⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨0,0,0,0,1,0,1,-1⟩,7⟩]⟩,
  ⟨⟨0,10,4,0,6,1,1,-6⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨0,1,0,0,2,-1,0,-1⟩,1⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,1,0,0,0,0,0,0⟩,0⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨0,-1,0,0,0,1,0,0⟩,10⟩,⟨⟨2,0,1,0,1,0,1,2⟩,⟨0,0,0,0,-1,-1,0,1⟩,1⟩,⟨⟨1,0,0,0,0,0,0,0⟩,⟨1,-1,0,0,0,2,0,-1⟩,3⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,1,1,0,1,0,0,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨0,0,0,0,1,0,1,-1⟩,7⟩]⟩,
  ⟨⟨0,6,4,0,1,0,1,-1⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨0,-2,0,0,0,0,0,1⟩,1⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,1,0,0,0,0,0,0⟩,0⟩,⟨⟨1,0,0,0,0,0,0,0⟩,⟨1,1,0,0,0,0,0,-1⟩,1⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0,0⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,1,0,0,0⟩,⟨0,1,0,0,1,0,0,-1⟩,4⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,-1,0,0,0,1,0,0⟩,6⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨0,-1,0,0,0,0,1,0⟩,6⟩]⟩,
  ⟨⟨2,7,4,0,1,1,1,-3⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨1,0,0,0,0,-1,0,0⟩,1⟩,⟨⟨1,0,0,0,2,1,1,2⟩,⟨1,-1,0,0,0,2,0,-1⟩,1⟩,⟨⟨1,0,0,0,3,1,2,3⟩,⟨-1,0,0,0,0,-1,0,1⟩,1⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,1,0,0,0,0,0,0⟩,0⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0,0⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,1,0,0,0⟩,⟨0,1,0,0,1,0,0,-1⟩,1⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨1,0,0,0,0,0,1,-1⟩,1⟩]⟩,
  ⟨⟨3,7,4,0,1,0,1,-3⟩,[⟨⟨1,0,0,0,2,1,1,2⟩,⟨3,-1,0,0,0,0,0,-1⟩,1⟩,⟨⟨1,0,0,0,3,1,2,3⟩,⟨-2,0,0,0,0,0,0,1⟩,1⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,1,0,0,0,0,0,0⟩,0⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0,0⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,1,0,0,0⟩,⟨0,1,0,0,1,0,0,-1⟩,1⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨-1,0,0,0,0,1,0,0⟩,1⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨1,0,0,0,0,0,1,-1⟩,1⟩]⟩,
  ⟨⟨1,7,4,0,1,0,1,-2⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨2,0,0,0,0,0,0,-1⟩,1⟩,⟨⟨1,0,0,0,2,1,1,2⟩,⟨-1,-1,0,0,0,0,0,1⟩,1⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,1,0,0,0,0,0,0⟩,0⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0,0⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,1,0,0,0⟩,⟨0,1,0,0,1,0,0,-1⟩,2⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨1,0,0,0,0,1,0,-1⟩,1⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨1,0,0,0,0,0,1,-1⟩,2⟩]⟩,
  ⟨⟨0,4,4,0,1,0,1,0⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,1,0,0,0,0,0,0⟩,0⟩,⟨⟨1,0,0,0,0,0,0,0⟩,⟨1,-1,0,0,0,0,0,0⟩,4⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0,0⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,1,0,0,0⟩,⟨0,-1,0,0,1,0,0,0⟩,4⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,-1,0,0,0,1,0,0⟩,4⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨0,-1,0,0,0,0,1,0⟩,4⟩,⟨⟨0,0,0,0,0,0,0,-1⟩,⟨0,2,0,0,0,0,0,-1⟩,1⟩]⟩,
  ⟨⟨20,31,4,0,115,0,28,-94⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨3,4,0,0,16,0,4,-13⟩,0⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨-1,-1,0,0,-3,0,-1,3⟩,20⟩,⟨⟨2,0,1,0,1,0,1,2⟩,⟨0,-1,0,0,-3,0,0,2⟩,31⟩,⟨⟨1,3,0,0,1,2,2,3⟩,⟨-1,-1,0,0,-5,0,-1,4⟩,20⟩,⟨⟨2,1,0,1,1,1,0,2⟩,⟨0,0,0,0,-1,0,-1,1⟩,26⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨1,2,1,0,6,0,1,-5⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,1,0,1,-1⟩,0⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,-1,0,0,-2,1,0,1⟩,31⟩]⟩,
  ⟨⟨0,11,4,0,48,0,1,-27⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,1,0,0,6,0,0,-3⟩,0⟩,⟨⟨2,0,1,0,1,0,1,2⟩,⟨0,-1,0,0,-3,0,0,2⟩,11⟩,⟨⟨1,3,0,0,1,2,2,3⟩,⟨0,0,0,0,-2,0,0,1⟩,20⟩,⟨⟨1,0,0,0,0,0,0,0⟩,⟨1,1,0,0,2,0,0,-2⟩,19⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,1,1,0,3,0,0,-2⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,-1,0,0,-2,1,0,1⟩,11⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨0,0,0,0,1,0,1,-1⟩,7⟩]⟩,
  ⟨⟨10,0,4,0,2,0,18,-12⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨1,0,0,0,2,0,1,-2⟩,10⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨1,0,0,0,0,0,2,-1⟩,0⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨-1,0,0,0,0,0,-1,1⟩,10⟩,⟨⟨2,1,0,1,1,1,0,2⟩,⟨0,0,0,0,-1,0,-1,1⟩,1⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨-1,1,0,0,1,0,-1,0⟩,10⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨1,0,1,0,0,0,1,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,1,0,1,-1⟩,0⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,0,0,0,1,1,0,-1⟩,21⟩]⟩,
  ⟨⟨10,0,4,0,1,0,17,-11⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨1,0,0,0,0,0,-1,0⟩,9⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨1,0,0,0,0,0,2,-1⟩,0⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨-1,0,0,0,0,0,-1,1⟩,10⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨-1,1,0,0,0,0,-2,1⟩,7⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨1,0,1,0,0,0,1,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,1,0,0,0⟩,⟨0,0,0,0,1,0,1,-1⟩,1⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,0,0,0,0,1,-1,0⟩,9⟩]⟩,
  ⟨⟨0,11,4,0,15,0,8,-14⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,1,0,0,1,0,1,-1⟩,0⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨0,0,0,0,2,0,0,-1⟩,20⟩,⟨⟨2,0,1,0,1,0,1,2⟩,⟨0,-1,0,0,-3,0,0,2⟩,1⟩,⟨⟨2,1,0,1,1,1,0,2⟩,⟨0,0,0,0,-1,0,-1,1⟩,7⟩,⟨⟨1,0,0,0,0,0,0,0⟩,⟨1,1,0,0,5,0,1,-4⟩,20⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,1,1,0,1,0,0,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,1,0,1,-1⟩,0⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,-1,0,0,-2,1,0,1⟩,1⟩]⟩,
  ⟨⟨0,10,4,0,12,0,8,-12⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨0,1,0,0,3,0,0,-2⟩,1⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,1,0,0,1,0,1,-1⟩,0⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨0,-1,0,0,-1,0,0,1⟩,10⟩,⟨⟨2,1,0,1,1,1,0,2⟩,⟨0,0,0,0,-1,0,-1,1⟩,7⟩,⟨⟨1,0,0,0,0,0,0,0⟩,⟨1,-1,0,0,-1,0,1,0⟩,10⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,1,1,0,1,0,0,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,1,0,1,-1⟩,0⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,0,0,0,1,1,0,-1⟩,1⟩]⟩,
  ⟨⟨0,10,4,0,13,1,8,-13⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨0,1,0,0,2,-1,0,-1⟩,1⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,1,0,0,1,0,1,-1⟩,0⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨0,-1,0,0,0,1,0,0⟩,10⟩,⟨⟨2,0,1,0,1,0,1,2⟩,⟨0,0,0,0,-1,-1,0,1⟩,1⟩,⟨⟨2,1,0,1,1,1,0,2⟩,⟨0,0,0,0,-1,0,-1,1⟩,7⟩,⟨⟨1,0,0,0,0,0,0,0⟩,⟨1,-1,0,0,1,2,1,-2⟩,10⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,1,1,0,1,0,0,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,1,0,1,-1⟩,0⟩]⟩,
  ⟨⟨20,6,4,0,39,25,2,-43⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨3,0,0,0,4,4,0,-5⟩,0⟩,⟨⟨1,1,0,0,2,1,2,3⟩,⟨0,1,0,0,2,-1,0,-1⟩,25⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨-1,0,0,0,-1,-1,-1,2⟩,1⟩,⟨⟨2,0,1,0,1,0,1,2⟩,⟨0,0,0,0,-1,-1,0,1⟩,25⟩,⟨⟨1,3,0,0,1,2,2,3⟩,⟨-1,1,0,0,-1,-2,-1,2⟩,1⟩,⟨⟨2,3,0,0,3,3,4,6⟩,⟨0,-1,0,0,-1,1,1,0⟩,6⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨1,0,1,0,2,2,1,-3⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩]⟩,
  ⟨⟨20,0,4,0,33,31,8,-43⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨3,0,0,0,4,4,0,-5⟩,0⟩,⟨⟨1,1,0,0,2,1,2,3⟩,⟨0,0,0,0,1,0,1,-1⟩,20⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨-1,0,0,0,-1,-1,-1,2⟩,7⟩,⟨⟨2,0,1,0,1,0,1,2⟩,⟨0,0,0,0,-1,-1,0,1⟩,31⟩,⟨⟨1,3,0,0,1,2,2,3⟩,⟨-1,0,0,0,-2,-1,0,2⟩,10⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨0,1,0,0,1,-1,-1,0⟩,6⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨1,0,1,0,2,2,1,-3⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩]⟩,
  ⟨⟨19,7,4,0,38,23,1,-41⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨3,0,0,0,4,4,0,-5⟩,0⟩,⟨⟨1,1,0,0,2,1,2,3⟩,⟨0,1,0,0,2,-1,0,-1⟩,23⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨0,-1,0,0,0,1,0,0⟩,1⟩,⟨⟨2,0,1,0,1,0,1,2⟩,⟨0,0,0,0,-1,-1,0,1⟩,23⟩,⟨⟨2,3,0,0,3,3,4,6⟩,⟨-1,0,0,0,-2,-1,0,2⟩,16⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,1,1,0,1,0,0,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨1,-1,0,0,1,2,1,-2⟩,1⟩]⟩,
  ⟨⟨13,0,4,0,26,24,1,-29⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨3,0,0,0,4,4,0,-5⟩,0⟩,⟨⟨1,1,0,0,2,1,2,3⟩,⟨-1,0,0,0,0,-1,0,1⟩,13⟩,⟨⟨2,0,1,0,1,0,1,2⟩,⟨0,0,0,0,-1,-1,0,1⟩,24⟩,⟨⟨1,3,0,0,1,2,2,3⟩,⟨-1,0,0,0,-2,-1,0,2⟩,10⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨1,1,0,0,2,0,0,-2⟩,6⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,1,1,0,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨1,0,0,0,1,1,1,-2⟩,7⟩]⟩,
  ⟨⟨19,6,4,0,38,24,1,-41⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨3,0,0,0,4,4,0,-5⟩,0⟩,⟨⟨1,1,0,0,2,1,2,3⟩,⟨0,1,0,0,2,-1,0,-1⟩,24⟩,⟨⟨2,0,1,0,1,0,1,2⟩,⟨0,0,0,0,-1,-1,0,1⟩,24⟩,⟨⟨1,3,0,0,1,2,2,3⟩,⟨0,1,0,0,0,-1,0,0⟩,1⟩,⟨⟨2,3,0,0,3,3,4,6⟩,⟨-1,-1,0,0,-2,0,0,2⟩,6⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,1,1,0,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨1,0,0,0,1,1,1,-2⟩,1⟩]⟩,
  ⟨⟨20,0,4,0,53,31,28,-63⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨3,0,0,0,8,4,4,-9⟩,0⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨-1,0,0,0,-1,-1,-1,2⟩,20⟩,⟨⟨2,0,1,0,1,0,1,2⟩,⟨0,0,0,0,-1,-1,0,1⟩,31⟩,⟨⟨1,3,0,0,1,2,2,3⟩,⟨-1,0,0,0,-3,-1,-1,3⟩,10⟩,⟨⟨2,1,0,1,1,1,0,2⟩,⟨0,0,0,0,-1,0,-1,1⟩,20⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨0,1,0,0,2,-1,0,-1⟩,31⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨1,0,1,0,2,2,1,-3⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,1,0,1,-1⟩,0⟩]⟩,
  ⟨⟨10,0,4,0,23,21,18,-33⟩,[⟨⟨1,0,0,0,1,0,0,1⟩,⟨1,0,0,0,3,1,1,-3⟩,10⟩,⟨⟨1,1,0,0,1,1,1,2⟩,⟨1,0,0,0,2,2,2,-3⟩,0⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨-1,0,0,0,-1,-1,-1,2⟩,10⟩,⟨⟨2,0,1,0,1,0,1,2⟩,⟨0,0,0,0,-1,-1,0,1⟩,21⟩,⟨⟨2,1,0,1,1,1,0,2⟩,⟨0,0,0,0,-1,0,-1,1⟩,10⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨-1,1,0,0,-1,-2,-1,2⟩,10⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨1,0,1,0,2,2,1,-3⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,1,0,1,-1⟩,0⟩]⟩,
  ⟨⟨0,0,4,0,5,0,1,0⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨0,0,0,0,1,0,0,0⟩,0⟩,⟨⟨1,0,0,0,0,0,0,0⟩,⟨1,0,0,0,-1,0,0,0⟩,4⟩,⟨⟨0,1,0,0,0,0,0,0⟩,⟨0,1,0,0,-1,0,0,0⟩,4⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0,0⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,0,0,0,-1,1,0,0⟩,4⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨0,0,0,0,-1,0,1,0⟩,4⟩,⟨⟨0,0,0,0,0,0,0,-1⟩,⟨0,0,0,0,2,0,0,-1⟩,5⟩]⟩,
  ⟨⟨19,30,4,0,84,0,1,-64⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨3,4,0,0,12,0,0,-9⟩,0⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨0,0,0,0,2,0,0,-1⟩,1⟩,⟨⟨2,0,1,0,1,0,1,2⟩,⟨0,-1,0,0,-3,0,0,2⟩,23⟩,⟨⟨2,3,0,0,3,3,4,6⟩,⟨-1,-1,0,0,-4,0,0,3⟩,19⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,1,1,0,1,0,0,-1⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,-1,0,0,-2,1,0,1⟩,23⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨1,1,0,0,5,0,1,-4⟩,1⟩]⟩,
  ⟨⟨20,31,4,0,89,0,2,-68⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨3,4,0,0,12,0,0,-9⟩,0⟩,⟨⟨1,0,1,0,2,1,1,3⟩,⟨-1,-1,0,0,-3,0,-1,3⟩,1⟩,⟨⟨2,0,1,0,1,0,1,2⟩,⟨0,-1,0,0,-3,0,0,2⟩,25⟩,⟨⟨1,3,0,0,1,2,2,3⟩,⟨-1,-1,0,0,-5,0,-1,4⟩,1⟩,⟨⟨2,3,0,0,3,3,4,6⟩,⟨0,0,0,0,1,0,1,-1⟩,26⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨1,2,1,0,6,0,1,-5⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,-1,0,0,-2,1,0,1⟩,25⟩]⟩,
  ⟨⟨19,30,4,0,86,0,1,-65⟩,[⟨⟨1,1,0,0,1,1,1,2⟩,⟨3,4,0,0,12,0,0,-9⟩,0⟩,⟨⟨2,0,1,0,1,0,1,2⟩,⟨0,-1,0,0,-3,0,0,2⟩,24⟩,⟨⟨1,3,0,0,1,2,2,3⟩,⟨0,0,0,0,-2,0,0,1⟩,1⟩,⟨⟨2,3,0,0,3,3,4,6⟩,⟨-1,-1,0,0,-2,0,0,2⟩,19⟩,⟨⟨0,0,1,0,0,0,0,0⟩,⟨0,1,1,0,3,0,0,-2⟩,0⟩,⟨⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩,0⟩,⟨⟨0,0,0,0,0,1,0,0⟩,⟨0,-1,0,0,-2,1,0,1⟩,24⟩,⟨⟨0,0,0,0,0,0,1,0⟩,⟨1,1,0,0,3,0,1,-3⟩,1⟩]⟩]

theorem verified : check rays facets cells = true := by decide +kernel
theorem pack (x : V) (hx : ∀ a ∈ facets, 0 ≤ dot a x)
    (P : V → Prop) (hz : P zero) (ha : ∀ x y, P x → P y → P (add x y))
    (base : ∀ v ∈ rays, P v) : P x :=
  complete rays facets cells verified x hx P hz ha base

end TwinBudget
end
section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
namespace TwinCone.Fixed

def signs (a b c f r u v : Int) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ f ∧ 0 ≤ r ∧ 0 ≤ u ∧ 0 ≤ v

def good (a b c f r u v g : Int) : Prop :=
  ∀ w ∈ TwinBudget.facets, 0 ≤ TwinBudget.dot w ⟨a,b,c,f,r,u,v,g⟩

instance decGood (a b c f r u v g : Int) : Decidable (good a b c f r u v g) := by
  unfold good
  infer_instance

theorem good_signs {a b c f r u v g : Int} (h : good a b c f r u v g) :
    signs a b c f r u v := by
  simp only [good,TwinBudget.facets,List.forall_mem_cons] at h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,_⟩ := h
  simpa [signs,TwinBudget.dot] using And.intro h1
    (And.intro h2 (And.intro h3 (And.intro h4 (And.intro h5 (And.intro h6 h7)))))

def gate (k : Bool) (q b c f x d : Int) : Prop :=
  0 ≤ x-1 ∧ 0 ≤ 23992-q+b+c+f-x ∧
  if k then good (d-b-c-f) b c f (13920-b-2*c-3*f) (6049-c-f) (7679-c-2*f) x
  else signs (d-b-c-f) b c f (13920-b-2*c-3*f) (6049-c-f) (7679-c-2*f)

theorem relax {q b c f x d : Int} (h : gate true q b c f x d) :
    gate false q b c f x d := ⟨h.1,h.2.1,good_signs h.2.2⟩

def low (k : Bool) : Vec → Prop
  | [q,b,c,f,x] => 0 ≤ q ∧ 0 ≤ 27599-q ∧ gate k q b c f x q
  | _ => False

def high (k : Bool) : Vec → Prop
  | [q,b,c,f,x,d] => 0 ≤ q-27600 ∧ 0 ≤ 32160-q ∧
      0 ≤ x-1 ∧ 0 ≤ 23992-q+b+c+f-x ∧
      0 ≤ 1041100-26*q-25*d ∧ 0 ≤ 24-1041100+26*q+25*d ∧
      if k then good (d-b-c-f) b c f (13920-b-2*c-3*f) (6049-c-f) (7679-c-2*f) x
      else signs (d-b-c-f) b c f (13920-b-2*c-3*f) (6049-c-f) (7679-c-2*f)
  | _ => False

def region (k : Bool) (l : Vec) := low k l ∨ high k l

theorem length5 (x : Vec) (h : x.length=5) : ∃ q b c f t : Int, x=[q,b,c,f,t] := by
  obtain _|⟨q,x⟩ := x
  · simp at h
  obtain _|⟨b,x⟩ := x
  · simp at h
  obtain _|⟨c,x⟩ := x
  · simp at h
  obtain _|⟨f,x⟩ := x
  · simp at h
  obtain _|⟨t,x⟩ := x
  · simp at h
  obtain _|⟨i,x⟩ := x
  · exact ⟨q,b,c,f,t,rfl⟩
  · simp at h

theorem length6 (x : Vec) (h : x.length=6) : ∃ q b c f t d : Int, x=[q,b,c,f,t,d] := by
  obtain _|⟨q,x⟩ := x
  · simp at h
  obtain ⟨b,c,f,t,d,e⟩ := length5 x (by simpa using h)
  subst x
  exact ⟨q,b,c,f,t,d,rfl⟩

theorem low_len {k : Bool} {x : Vec} (h : low k x) : x.length=5 := by
  unfold low at h
  split at h
  · rfl
  · contradiction

theorem high_len {k : Bool} {x : Vec} (h : high k x) : x.length=6 := by
  unfold high at h
  split at h
  · rfl
  · contradiction

def bounded (d : Nat) (x : Vec) := x.length=d ∧ ∀ i ∈ x, 0 ≤ i ∧ i ≤ 65535

theorem low_bounds {k : Bool} {x : Vec} (h : low k x) : bounded 5 x := by
  unfold bounded
  obtain ⟨q,b,c,f,t,rfl⟩ := length5 x (low_len h)
  change 0 ≤ q ∧ 0 ≤ 27599-q ∧ gate k q b c f t q at h
  have hg : gate false q b c f t q := by cases k; exact h.2.2; exact relax h.2.2
  simp only [gate,Bool.false_eq_true,ite_false,signs] at hg
  refine ⟨rfl,?_⟩
  simp
  omega

theorem high_bounds {k : Bool} {x : Vec} (h : high k x) : bounded 6 x := by
  unfold bounded
  obtain ⟨q,b,c,f,t,d,rfl⟩ := length6 x (high_len h)
  rw [high] at h
  have hs : signs (d-b-c-f) b c f (13920-b-2*c-3*f) (6049-c-f) (7679-c-2*f) := by
    cases k
    · exact h.2.2.2.2.2.2
    · exact good_signs h.2.2.2.2.2.2
  unfold signs at hs
  refine ⟨rfl,?_⟩
  simp
  omega

theorem have_lattice (d : Nat) (m : Mat) :
    ∃ S : Finset Vec, ∀ x : Vec, x ∈ S ↔ bounded d x ∧ nonnegative (aff m x) := by
  refine ⟨(cube d 65535).filter (fun x => nonnegative (aff m x)),?_⟩
  intro x
  rw [Finset.mem_filter,cube_mem]
  simp [bounded]

noncomputable def lattice (d : Nat) (m : Mat) : Finset Vec :=
  Classical.choose (have_lattice d m)

theorem lattice_mem (d : Nat) (m : Mat) (x : Vec) :
    x ∈ lattice d m ↔ bounded d x ∧ nonnegative (aff m x) :=
  Classical.choose_spec (have_lattice d m) x

theorem lattice_dim {d : Nat} {m : Mat} {x : Vec} (h : x ∈ lattice d m) : x.length=d :=
  ((lattice_mem _ _ _).mp h).1.1

theorem lattice_ind (d : Nat) (m : Mat) (h : ∀ x : Vec, x.length=d →
      nonnegative (aff m x) → bounded d x)
    (x : Vec) (hx : x.length=d) :
    ind x m = if x ∈ lattice d m then 1 else 0 := by
  rw [ind_iff]
  simp only [lattice_mem,and_iff_right_of_imp (h _ hx)]

theorem lattice_iff (d : Nat) (m : Mat) (p : Vec → Prop)
    (hp : ∀ x, x.length = d → (nonnegative (aff m x) ↔ p x))
    (hb : ∀ {x}, p x → bounded d x) (x : Vec) :
    x ∈ lattice d m ↔ p x := by
  rw [lattice_mem]
  constructor
  · rintro ⟨hx, h⟩
    exact (hp x hx.1).mp h
  · intro hx
    exact ⟨hb hx, (hp x (hb hx).1).mpr hx⟩

theorem lattice_count (d : Nat) (m : Mat) (p : Vec → Prop) (n : Nat)
    (hp : ∀ x, x.length = d → (nonnegative (aff m x) ↔ p x))
    (hb : ∀ {x}, p x → bounded d x)
    (hc : ∀ (S : Finset Vec), (∀ x ∈ S, (x : Vec).length=d) →
     (∀ x : Vec, x.length=d → ind x m = if x ∈ S then 1 else 0) → S.card = n) :
    (lattice d m).card = n :=
  hc _ (fun _ h => lattice_dim h) (lattice_ind d m (fun x hx h => hb ((hp x hx).mp h)))

theorem forall_empty {α : Type} (p : α → Prop) : (∀ x ∈ ([]:List α), p x) ↔ True := by simp

attribute [irreducible] lattice
end TwinCone.Fixed
end

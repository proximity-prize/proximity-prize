import ProximityPrize.SubmissionLower.Proof08Core

/-!
Endpoint comparisons for retained positive-top shapes.
All chart bounds refer to the same slots of the public mixed volume.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
namespace Koala6979.Proof08
noncomputable section

open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore (shape4 B_A bentGraph77 bentLift77)
open Part28 (mass supportSize)

section NatPrice

/- Separate the two signs through the whole inclusion-exclusion sum. -/
private def pos (b j t h:ℕ):ℕ:=
  160*t^2*h^3 + 540*t^4*h + 960*j*h^4 + 960*j*t^2*h^2 +
  840*j^2*t^2*h + 240*j^3*h^2 + 640*b*t*h^3 + 1440*b*t^3*h +
  640*b*j*h^3 + 960*b*j*t*h^2 + 480*b*j^2*t*h

private def neg (b j t h:ℕ):ℕ:=
  576*h^5 + 480*t^3*h^2 + 320*j*t*h^3 + 1200*j*t^3*h +
  480*j^2*h^3 + 480*j^2*t*h^2 + 240*j^3*t*h + 960*b*h^4 +
  1440*b*t^2*h^2 + 1440*b*j*t^2*h + 480*b*j^2*h^2

private theorem integral_eq (b j t h:ℕ) :
    Contact83Low48Price.bentIntegral b j t h = (pos b j t h:ℤ) - neg b j t h:=by
  unfold Contact83Low48Price.bentIntegral pos neg
  push_cast
  ring

private def net (p:ℕ × ℕ):ℤ:= (p.1:ℤ) - (p.2:ℤ)

private def update (p:ℕ × ℕ) (xs:List Contact83Low48Price.BentCap):ℕ × ℕ:=
  let z:=xs.foldl Contact83Low48Price.addBent (⟨0,0,0⟩,0)
  let a:=pos z.1.b z.1.j z.1.t z.2
  let b:=neg z.1.b z.1.j z.1.t z.2
  if (-1:ℤ)^(5-xs.length) = 1 then (p.1+a,p.2+b) else (p.1+b,p.2+a)

private def updateZ (p:ℤ) (xs:List Contact83Low48Price.BentCap):ℤ:=
  let z:=xs.foldl Contact83Low48Price.addBent (⟨0,0,0⟩,0)
  p + (-1:ℤ)^(5-xs.length) * Contact83Low48Price.bentIntegral z.1.b z.1.j z.1.t z.2

private theorem sign_cases (n:ℕ): (-1:ℤ)^n = 1 ∨ (-1:ℤ)^n = -1:=by
  induction n with
  | zero => exact Or.inl (pow_zero _)
  | succ n ih => rcases ih with h | h <;> rw [pow_succ,h] <;> norm_num

private theorem net_update (p:ℕ × ℕ) (xs:List Contact83Low48Price.BentCap) :
    net (update p xs) = updateZ (net p) xs:=by
  simp only [update,updateZ]
  rw [integral_eq]
  rcases sign_cases (5-xs.length) with h | h
  · rw [h,if_pos rfl]
    simp only [net,Nat.cast_add]
    ring
  · rw [h,if_neg (by decide: (-1:ℤ) ≠ 1)]
    simp only [net,Nat.cast_add]
    ring

private theorem net_fold (p:ℕ × ℕ) (ys:List (List Contact83Low48Price.BentCap)) :
    net (ys.foldl update p) = ys.foldl updateZ (net p):=by
  induction ys generalizing p with
  | nil => rfl
  | cons a ys ih =>
    rw [List.foldl_cons,List.foldl_cons,ih,net_update]

private def natMix (xs:List Contact83Low48Price.BentCap):ℕ:=
  let r:=xs.sublists.foldl update (0,0)
  r.1 - r.2

private theorem natMix_eq (xs:List Contact83Low48Price.BentCap) :
    Contact83Low48Price.ambientMix xs = natMix xs:=by
  have h:=net_fold (0,0) xs.sublists
  rw [show net (0,0) = 0 by decide] at h
  change (xs.sublists.foldl updateZ 0).toNat = _
  rw [← h]
  unfold net natMix
  dsimp only
  omega

def naturalCost (g s q:Shape):ℕ:=
  natMix [(s,0),(q,0),bentGraph77 g,bentLift77 (K1_13.taylorLength-4) g,
    bentLift77 (K1_13.taylorLength-3) g]

theorem naturalCost_eq (g s q:Shape) :
    B_A g s q = naturalCost g s q:=natMix_eq _

def fastPrice (s q:Shape):ℕ:=naturalCost (Part41.chart s) s q

theorem fastPrice_eq (s q:Shape) :
    B_A (Part41.chart s) s q = fastPrice s q:=
  natMix_eq _

end NatPrice

section Tiles

/-- For prefix prices u is zero. Otherwise p and r are the total-degree
and index coordinates of the dual vector, and a/13920 limits the first slot. -/
structure Plan where
  «X» :ℕ
  «Y» :ℕ
  «Z» :ℕ
  M:ℕ
  v:ℕ
  cut:Shape
  u:ℕ
  a:ℕ
  p:ℕ
  r:ℕ
  limit:ℕ

def full:Plan:=
  ⟨348,69,23,348,0,⟨0,0,0⟩,1,4858080,1840000000000000000,9849999999999998080,0⟩

def divided:Plan:=
  ⟨348,69,23,348,0,⟨0,0,0⟩,1,4858080,580000000000000000,14099999999999998080,0⟩

def pref (b j «X» «Y» «Z» limit:ℕ):Plan:=
  ⟨«X»,«Y»,«Z»,«X»+5*«Y»,b+5*j,⟨b,j,Part28.third b j⟩,0,0,0,0,limit⟩

def quota (p:Plan) (x y:ℕ):ℕ:=
  p.p * min x (p.a*y/13920) + p.r*y

/-- The division here precedes the index comparison in the prefix case. -/
def fee (p:Plan) (s:Shape) (e:ℕ):ℕ:=
  fastPrice s (Part41.clip (Part41.residual p.cut (e-14))) / (1920*(e-3))

def Allows (p:Plan) (x y n:ℕ):Prop:=
  (p.u = 0 ∧ p.«Y»*n < y*(p.limit+1)) ∨
  (0 < p.u ∧ 1920*p.u*n ≤ quota p x y)

theorem Allows.mono {p:Plan} {x y n «X» «Y» N:ℕ}
    (ha:Allows p x y n) (hx:x ≤ «X») (hy:y ≤ «Y») (hn:N ≤ n) :
    Allows p «X» «Y» N:=by
  rcases ha with ⟨hu,h⟩ | ⟨hu,h⟩
  · exact Or.inl ⟨hu,lt_of_le_of_lt (Nat.mul_le_mul_left _ hn)
      (lt_of_lt_of_le h (Nat.mul_le_mul_right _ hy))⟩
  · refine Or.inr ⟨hu,((Nat.mul_le_mul_left _ hn).trans h).trans ?_⟩
    exact Nat.add_le_add (Nat.mul_le_mul_left _
      (min_le_min hx (Nat.div_le_div_right (Nat.mul_le_mul_left _ hy))))
      (Nat.mul_le_mul_left _ hy)

def cap (p:Plan) (x y:ℕ):Shape:= ⟨x,y,min p.«Z» (y/3)⟩

/-- Certificate at the exact shape. The chart can be enlarged at will. -/
def Paid (p:Plan) (x y:ℕ):Prop:=
  ∃ (e:ℕ) (s:Shape),10 < e ∧ (e ≤ certifiedDelay x y p.v ∨
      (310 ≤ x+5*y ∧ e = 244 ∧ p.cut = ⟨0,0,0⟩)) ∧
    InBox (cap p x y) s ∧ Allows p x y (fee p s e)

/-- A closed rectangle intersected with the three oblique shape constraints. -/
def Eligible84 (p:Plan) (x y:ℕ):Prop :=
  p.u = 1 → x+4*y < 999 ∧ x+7*y < 999

/-- Boundary points handled by the sharper mixed-degree computation.
Only the unit-rate unconditioned schedules need that computation. -/
def ridgeList99 (j:ℕ) : List ℕ :=
  if j=6 then [48, 49, 50] else
  if j=9 then [29, 30, 31, 32, 33, 34, 35, 36] else
  if j=10 then [29, 30, 31] else
  if j=11 then [25] else
  if j=12 then [17, 18, 19, 20, 21, 22] else
  if j=15 then [5, 6, 7] else
  if j=30 then [154, 155, 156, 157, 158, 159, 197, 198] else
  if j=33 then [133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183] else
  if j=34 then [135, 136, 137, 138, 139, 171, 172, 173, 174, 175, 176, 177, 178] else
  if j=35 then [172, 173] else
  if j=36 then [115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168] else
  if j=37 then [116, 117, 118, 119, 120, 121, 122, 123, 124, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163] else
  if j=38 then [117, 118, 119, 152, 153, 154, 155, 156, 157, 158] else
  if j=39 then [95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153] else
  if j=40 then [96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148] else
  if j=41 then [96, 97, 98, 99, 100, 101, 102, 103, 104, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] else
  if j=42 then [81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] else
  if j=43 then [83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] else
  if j=44 then [84, 85, 86, 87, 88, 89, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] else
  if j=45 then [72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] else
  if j=46 then [73, 74, 75, 76, 77, 78, 79, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] else
  if j=47 then [74, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] else
  if j=48 then [64, 65, 66, 67, 68, 69, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] else
  if j=49 then [86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] else
  if j=50 then [86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] else
  if j=51 then [76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] else
  if j=52 then [76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] else
  if j=53 then [77, 78, 79, 80, 81, 82, 83] else
  if j=54 then [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78] else
  if j=55 then [29, 30, 31, 32, 33, 34, 69, 70, 71, 72, 73] else
  if j=57 then [19, 20, 21, 22, 23, 24, 62, 63] else
  if j=60 then [27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] else
  if j=61 then [27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43] else
  if j=62 then [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] else
  if j=63 then [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] else
  if j=64 then [22, 23, 24, 25, 26, 27, 28] else
  if j=65 then [22, 23] else []

def ridge91 (b j : ℕ) : Prop := b ∈ ridgeList99 j

def Covers (p:Plan) (a i b j:ℕ):Prop:=
  ∀ x y,a ≤ x → i ≤ y → x ≤ b → y ≤ j →
    y ≤ 3*x → y ≤ 2*x+p.«Z» → x+5*y ≤ p.M → Eligible84 p x y → (p.u=1 → ¬ ridge91 x y) → Paid p x y

def Certified (p:Plan):Prop:=Covers p 1 3 p.«X» p.«Y»

private theorem corner_mono {a i x y:ℕ} (hx:a ≤ x) (hy:i ≤ y) :
    corner a i ≤ corner x y:=by
  exact le_rfl

private theorem delay_cut {a i j x y v e:ℕ} (hx:a ≤ x) (hy:i ≤ y) (hj:y≤j)
    (hn:0 < x+5*y) (hv:v ≤ 80)
    (he:(e ≤ floor85 i ∧ (e ≤ 14 ∨ j < 11 ∨ 11 < i)) ∨ e ≤ corner a i ∨
      allowance < (a+5*i)*(mass-(e-1)*supportSize)+v*(mass-14*supportSize)) :
    e ≤ certifiedDelay x y v:=by
  unfold certifiedDelay
  rcases he with he | he | he
  · have hh:e ≤ floor85 y:=by unfold floor85 at *; split_ifs at * <;> omega
    exact hh.trans (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact (he.trans (corner_mono hx hy)).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  · apply le_trans _ (le_max_left _ _)
    by_contra bad
    have ht:delay (x+5*y) v ≤ e-1:=by omega
    have hu:= (allowance_iff _).mp ((delay_exact hn hv).mp ht).2
    exact he.not_ge ((Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (by omega:a+5*i ≤ x+5*y)) _).trans hu)

/-- The lower corner pays for the delay and gives the smaller quota.
The upper corner provides the enlarged equations and common chart. -/
theorem tile {p:Plan} {a i b j:ℕ} (e:ℕ)
    (h:0 < a ∧ p.v ≤ 80 ∧ 10 < e ∧ ((e ≤ floor85 i ∧ (e ≤ 14 ∨ j < 11 ∨ 11 < i)) ∨ e ≤ corner a i ∨
      allowance < (a+5*i)*(mass-(e-1)*supportSize)+p.v*(mass-14*supportSize)))
    (hf:Allows p a i (fee p (cap p b j) e)):Covers p a i b j:=by
  intro x y hx hy hb hj _ _ _ _ _
  obtain ⟨ha,hv,he,hd⟩:=h
  refine ⟨e,cap p b j,he,Or.inl (delay_cut hx hy hj (by omega) hv hd),?_,hf.mono hx hy le_rfl⟩
  exact ⟨hb,hj,min_le_min le_rfl (Nat.div_le_div_right hj)⟩

theorem EscapeTile {p:Plan} {a i b j:ℕ}
    (h:310 ≤ a+5*i ∧ p.cut.b = 0 ∧ p.cut.j = 0 ∧ p.cut.t = 0)
    (hf:Allows p a i (fee p (cap p b j) 244)):Covers p a i b j:=by
  intro x y hx hy hb hj _ _ _ _ _
  obtain ⟨ha,hb',hj',ht'⟩:=h
  have eq:p.cut = ⟨0,0,0⟩:=by cases heq:p.cut; rw [heq] at hb' hj' ht'; simp_all
  refine ⟨244,cap p b j,by decide,Or.inr ⟨by omega,rfl,eq⟩,?_,hf.mono hx hy le_rfl⟩
  exact ⟨hb,hj,min_le_min le_rfl (Nat.div_le_div_right hj)⟩

theorem separate91 {p:Plan} {b j:ℕ} (h:p.u=1) (hcell:ridge91 b j) :
    Covers p b j b j:=by
  intro x y hx hy hb hj _ _ _ _ keep
  have r:=keep h
  rw [le_antisymm hb hx,le_antisymm hj hy] at r
  exact (r hcell).elim

theorem empty_tile {p:Plan} {a i b j:ℕ}
    (h:3*b < i ∨ 2*b+p.«Z» < i ∨ p.M < a+5*i ∨ p.u = 1 ∧ (999 ≤ a+4*i ∨ 999 ≤ a+7*i)):Covers p a i b j:=by
  unfold Covers Eligible84
  intros
  exfalso
  omega

theorem byTotal {p:Plan} {a i b j:ℕ} (r:ℕ)
    (hl:Covers p a i r j) (hr:Covers p (r+1) i b j):Covers p a i b j:=by
  intro x y hx hy hb hj
  by_cases h:x ≤ r
  · exact hl x y hx hy h hj
  · exact hr x y (by omega) hy hb hj

theorem byIndex {p:Plan} {a i b j:ℕ} (r:ℕ)
    (hl:Covers p a i b r) (hr:Covers p a (r+1) b j):Covers p a i b j:=by
  intro x y hx hy hb hj
  by_cases h:y ≤ r
  · exact hl x y hx hy hb h
  · exact hr x y hx (by omega) hb hj

end Tiles



end

noncomputable section
section Lower

open MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore (shape4 B_A shape4_mul_eq B_A_mono_left)

def lowerFee (b j:ℕ):ℕ:=
  let s:Shape:= ⟨b,j,0⟩
  naturalCost (Part41.chart (Part41.lowerBox s)) (Part41.ch s)
    (Part41.clip (Part41.lowerBox s)) / 1920

def LowerPaid (p:Plan) (x y:ℕ):Prop:=
  ∃ b j,x ≤ b ∧ y ≤ j ∧ Allows p x y (lowerFee b j)

def LowCovers (p:Plan) (a i b j:ℕ):Prop:=
  ∀ x y,a ≤ x → i ≤ y → x ≤ b → y ≤ j →
    y ≤ 2*x → x+5*y ≤ p.M → Eligible84 p x y → LowerPaid p x y

def LowCertified (p:Plan):Prop:=LowCovers p 1 2 p.«X» p.«Y»

theorem lowTile {p:Plan} {a i b j:ℕ}
    (hf:Allows p a i (lowerFee b j)):LowCovers p a i b j:=
  fun _ _ hx hy hb hj _ _ _ => ⟨b,j,hb,hj,hf.mono hx hy le_rfl⟩

theorem lowEmpty {p:Plan} {a i b j:ℕ}
    (h:2*b < i ∨ p.M < a+5*i ∨ p.u = 1 ∧ (999 ≤ a+4*i ∨ 999 ≤ a+7*i)):LowCovers p a i b j:=by
  unfold LowCovers Eligible84
  intros
  exfalso
  omega

theorem lowTotal {p:Plan} {a i b j:ℕ} (r:ℕ)
    (hl:LowCovers p a i r j) (hr:LowCovers p (r+1) i b j):LowCovers p a i b j:=by
  intro x y hx hy hb hj
  by_cases h:x ≤ r
  · exact hl x y hx hy h hj
  · exact hr x y (by omega) hy hb hj

theorem lowIndex {p:Plan} {a i b j:ℕ} (r:ℕ)
    (hl:LowCovers p a i b r) (hr:LowCovers p a (r+1) b j):LowCovers p a i b j:=by
  intro x y hx hy hb hj
  by_cases h:y ≤ r
  · exact hl x y hx hy hb h
  · exact hr x y hx (by omega) hb hj

variable {F:Type} [Field F] {ι:Type*} {D:Part41.Surfaces F ι} {f:Jets F}

def Lift (D:Part41.Surfaces F ι) (f:Jets F):Prop:=
  ∃ L:Jets F,(shape4 L).t = 1 ∧ InBox (shape4 L) (Part41.lowerBox (shape4 f)) ∧
    ∀ i ∈ D.T,f ∈ D.P i → L ∈ D.P i ∧ pderiv 3 L ∉ D.P i

private theorem top_irreducible {L:Jets F} (hn:L ≠ 0) (ht:0 < (shape4 L).t) :
    ∃ g:Jets F,Irreducible g ∧ 0 < (shape4 g).t ∧ g ∣ L:=by
  induction L using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn rfl).elim
  | h₂ u hu =>
    obtain ⟨v,hv⟩:=hu.exists_right_inv
    have hvn:v ≠ 0:=fun hz => by simp [hz] at hv
    have h:= (shape4_mul_eq hn hvn).2.2
    rw [hv,show (shape4 (1:Jets F)).t = 0 from degreeOf_one 3] at h
    omega
  | h₃ a p ha hp ih =>
    by_cases h:0 < (shape4 p).t
    · exact ⟨p,hp.irreducible,h,dvd_mul_right _ _⟩
    have he:= (shape4_mul_eq hp.ne_zero ha).2.2
    obtain ⟨g,hg,htg,hga⟩:=ih ha (by omega)
    exact ⟨g,hg,htg,hga.trans (dvd_mul_left _ _)⟩

/-- A proper primitive factor of the linear lift is common to all incidences,
even if the content of the given lift is nonconstant. -/
theorem Lift.primitive (hl:Lift D f) (hn:f ≠ 0) (ht: (shape4 f).t = 0) :
    ∃ g:Jets F,Irreducible g ∧ (shape4 g).t = 1 ∧ IsRelPrime f g ∧
      InBox (shape4 g) (Part41.lowerBox (shape4 f)) ∧
      ∀ i ∈ Part41.through D f,g ∈ D.P i:=by
  obtain ⟨L,hL,hb,hinc⟩:=hl
  have hnL:L ≠ 0:=fun h => by simp [h,shape4] at hL
  obtain ⟨g,hg,hgt,q,hq⟩:=top_irreducible hnL (by omega)
  have hnq:q ≠ 0:=fun h => hnL (by rw [hq,h,mul_zero])
  have he:=shape4_mul_eq hg.ne_zero hnq
  rw [← hq] at he
  have hq₃:q.degreeOf 3 = 0:=by
    change (shape4 q).t = 0
    omega
  refine ⟨g,hg,by omega,?_,?_,?_⟩
  · apply IsRelPrime.symm
    apply hg.isRelPrime_iff_not_dvd.mpr
    rintro ⟨r,hr⟩
    have hnr:r ≠ 0:=fun h => hn (by rw [hr,h,mul_zero])
    have h:= (shape4_mul_eq hg.ne_zero hnr).2.2
    rw [← hr] at h
    omega
  · unfold InBox at hb ⊢
    omega
  · intro i hi
    obtain ⟨hiT,hif⟩:= (Part41.mem_through D).mp hi
    obtain ⟨hmem,hout⟩:=hinc i hiT hif
    have hdiv:q ∣ pderiv 3 L:=by
      rw [hq,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero hq₃,mul_zero,add_zero]
      exact dvd_mul_left _ _
    rw [hq] at hmem
    exact ((D.prime i hiT).mem_or_mem hmem).resolve_right
      (fun h => hout ((D.P i).mem_of_dvd hdiv h))

theorem lower_price (mix:Part41.MixedPairs D) (hi:Irreducible f)
    (ht: (shape4 f).t = 0) (hl:Lift D f) {b j:ℕ}
    (hb: (shape4 f).b ≤ b) (hj: (shape4 f).j ≤ j) :
    Part41.mass D D.T f ≤ lowerFee b j:=by
  obtain ⟨g,hg,hgt,hcop,hbox,hmem⟩:=hl.primitive hi.ne_zero ht
  let s:Shape:= ⟨b,j,0⟩
  let q:=Part41.lowerBox s
  have hsub:Part41.through D f ⊆ D.T:=fun _ hx => ((Part41.mem_through D).mp hx).1
  have hq:InBox (shape4 g) q:=
    ⟨hbox.1.trans (Nat.add_le_add_right hb 1),hbox.2.1.trans
      (Nat.add_le_add_right hj 1),hbox.2.2⟩
  have hc:Part41.CommonChart D (Part41.through D f) (Part41.chart q):=by
    refine ⟨le_max_right _ _,le_rfl,le_max_right _ _,g,hg,by omega,?_,
      ⟨hq.1.trans (le_max_left _ _),hq.2.1.trans (le_max_left _ _),hq.2.2⟩,hmem⟩
    rw [hgt]
    decide
  have hp:1920 * 1 * Part41.mass D (Part41.through D f) f ≤
      B_A (Part41.chart q) (Part41.ch (shape4 f)) (Part41.clip q):=by
    refine Part41.price_of_companion D mix hsub hc hi.ne_zero hg.ne_zero hcop hq (r:=1) ?_
    intro i hiT
    have _:=D.prime i (hsub hiT)
    exact (Koala6977.HigherDetect.sym_one (P:=D.P i) (f:=g)).mpr (hmem i hiT)
  have hh:B_A (Part41.chart q) (Part41.ch (shape4 f)) (Part41.clip q) ≤
      B_A (Part41.chart q) (Part41.ch s) (Part41.clip q):=by
    refine B_A_mono_left hc.1 hc.2.1 hc.2.2.1 ?_ ?_
    · unfold Part41.clip
      refine ⟨le_max_right _ _,?_⟩
      dsimp only
      have h:=min_le_right q.t (q.j / 3)
      omega
    · exact ⟨max_le_max hb hj,hj,ht.le⟩
  have h:=hp.trans hh
  rw [Part41.mass_through D,mul_one,Nat.mul_comm 1920,naturalCost_eq] at h
  exact (Nat.le_div_iff_mul_le (by decide:0 < 1920)).mpr h

theorem low_price_of_table (mix:Part41.MixedPairs D) {p:Plan} (tab:LowCertified p)
    (hi:Irreducible f) (ht: (shape4 f).t = 0) (hl:Lift D f)
    (hidx:2 ≤ (shape4 f).j)
    (hf:InBox (shape4 f) ⟨p.«X»,p.«Y»,p.«Z»⟩) (hw:Part42.weight f ≤ p.M)
    (hext:Eligible84 p (shape4 f).b (shape4 f).j) :
    Allows p (shape4 f).b (shape4 f).j (Part41.mass D D.T f):=by
  have hh: (shape4 f).j ≤ 2*(shape4 f).b:=by
    change f.support.sup (fun m => Finsupp.weight (fun i:Fin 4 => i.val) m) ≤ _
    refine Finset.sup_le fun m hm => ?_
    have h₁:m.sum (fun _ k => k) ≤ f.totalDegree:=MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_four] at h₁
    have h₂:m 3 ≤ (shape4 f).t:=by
      change m 3 ≤ f.degreeOf 3
      rw [degreeOf_eq_sup]
      exact Finset.le_sup (f:=fun v:Part28.Exp4 => v 3) hm
    rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (fun _ => by simp),Fin.sum_univ_four]
    simp only [smul_eq_mul,Fin.val_zero,Fin.val_one,Fin.val_two]
    change _ ≤ 2*f.totalDegree
    omega
  obtain ⟨b,j,hb,hj,h⟩:=tab _ _ (by omega:1 ≤ (shape4 f).b) hidx hf.1 hf.2.1 hh hw hext
  exact h.mono le_rfl le_rfl (lower_price mix hi ht hl hb hj)

end Lower
end

end Koala6979.Proof08

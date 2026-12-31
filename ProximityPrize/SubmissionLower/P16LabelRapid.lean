import ProximityPrize.SubmissionLower.P17Vale6x11Group
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Port
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact Biv Banner
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x : Shape} {P : Labels k}
  {fam : Family} {ρ : K →+* k} {z : K}
  {D : Polynomial k} {S : Axis k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable {ξ : K→+*E} {J : K→Coord→E}
  {T T₁ T₂ : Finset K} {U : Submodule E (Scroll E)} {p₀ : Scroll E}
  {L L₁ L₂ : JetRing E}
open Tests Swell
variable {α β γ A W I B : ℕ} {x₀ y₀ x₁ y₁ θ : ℚ}
variable {χ ψ : ℤ}

namespace Flex

namespace Rapid

def forceN {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.casesOn x (f 0) (fun n => f n.succ)
theorem forceN_eq {α : Type} (x : ℕ) (f : ℕ → α) : forceN x f = f x := by cases x <;> rfl



def av (x a : ℕ) := Nat.shiftRight (Nat.add a (Nat.div x a)) 1
def r0 (x start : ℕ) :=
  forceN (av x start) fun a =>
  forceN (av x a) fun a =>
  forceN (av x a) fun a =>
  forceN (av x a) fun a =>
  forceN (av x a) fun a =>
  forceN (av x a) fun b =>
  if Nat.ble a b then a else b

def initial (x : ℕ) :=
  if Nat.ble x 16777216 then
    if Nat.ble x 65536 then
      if Nat.ble x 256 then 16 else if Nat.ble x 4096 then 64 else 256
    else if Nat.ble x 1048576 then 1024 else 4096
  else if Nat.ble x 4294967296 then
    if Nat.ble x 268435456 then 16384 else 65536
  else if Nat.ble x 68719476736 then 262144 else 1048576

def root (x : ℕ) := forceN x fun x => forceN (initial x) fun a => r0 x a

def edge (c m n k : ℕ) :=
  forceN (1+(m+n*k)/(c*k)) fun y =>
  (k+y+root (((k-y)+(y-k))^2+4*47234*m/(1069*c)))/2+2

def draw {α : Type} (p m n w q i : ℕ) (done : Line → α) :=
  forceN (720*(p-i)) fun c => forceN (2*i*m) fun x => forceN (i*n) fun y =>
  forceN (root (x/c)+1) fun k => forceN (max k ((q*w+5)/6)) fun r =>
  forceN (edge c x y r) fun z =>
  forceN (edge c x y k) fun j =>
  done ⟨k,j,r,z⟩

def optionRate (p m n w q j C D : ℕ) :=
  forceN (max j ((q*w+5)/6 + max 1500 (q*w/45))) fun i =>
  draw p m n w q i fun L =>
    if L.r ≤ i then factor p m n w q j i C D L else
      forceN (L.r*105/100+4) fun I =>
      draw p m n w q I fun M => factor p m n w q j I C D M

def charges (p m n w q C D j : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | r+1 => addBlock j (charges p m n w q C D j r)
    (optionRate p m n w q (r*j+j) C D)

def chooseRate (b u p a w q C D j r : ℕ) :=
  charges p (Tests.fee b u a w) (Tests.fee b u (b-1) (u-2)) w q C D j r

theorem optionRate_ok {Q₀ C D : ℕ} (hW : 0<W) (ht : t≤W) (hp : 0<p) (hq : q≤Q₀)
    (hm : Tests.fee b u a w≤m) (hn : Tests.fee b u (b-1) (u-2)≤n) (hi : i<j) :
    let x := optionRate p m n W Q₀ j C D
    Admits b u p a w q i t (x.1+x.2*t) := by
  simp only [optionRate,draw,forceN_eq,edge]
  split <;> dsimp only [factor] <;> split <;>
    exact rate_sound hW ht hp hq hm hn hi _ _ _

theorem charges_ok {Q₀ : ℕ} (hW : 0<W) (ha : a≤A) (hw : w≤W)
    (hp : 0<p) (hq : q≤Q₀) (b u C D j r : ℕ) :
    let optR := chooseRate b u p A W Q₀ C D j r
    Bills b u p a w q (r*j) optR.1 optR.2 := by
  dsimp only [chooseRate]
  induction r with
  | zero =>
    rw [zero_mul,charges]
    exact ⟨fun _ => 0, fun _ => 0, by simp, by simp, by simp⟩
  | succ r ih =>
    rw [charges,Nat.succ_mul]
    exact ih.add fun _ hi _ ht =>
      optionRate_ok hW (ht.trans hw) hp hq (fee_mono ha hw _ _) le_rfl hi


def speedBill (b u p a w q C D j r : ℕ) :=
  forceN (Tests.fee b u a w) fun m => forceN (Tests.fee b u (b-1) (u-2)) fun n =>
  forceN p fun p => forceN C fun C => forceN D fun D =>
  charges p m n w q C D j r

theorem bill_eq (b u p a w q C D j r : ℕ) :
    speedBill b u p a w q C D j r = chooseRate b u p a w q C D j r := by
  simp only [speedBill,forceN_eq,chooseRate]

end Rapid

end Flex

end Pine71.Port
end

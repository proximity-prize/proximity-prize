import ProximityPrize.SubmissionLower.QuinticSupply
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Iris71.Geo.Radial.Quintic
open Finset
namespace FoldMom18
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
def radix:ℕ:=0x100000000000000000000000000000000
def tri(d:ℕ):=d *ₙ (d +ₙ 1) *ₙ (d +ₙ 2)
def jj(d w:ℕ):=
 bif Nat.ble (2 *ₙ d) w then tri d else
  3 *ₙ ((w +ₙ 1) /ₙ 2) *ₙ ((w +ₙ 2) /ₙ 2) *ₙ (2 *ₙ d +ₙ 1 -ₙ w) +ₙ tri (w -ₙ d -ₙ 1)
theorem joe(d w:ℕ):jj d w=jets6 d w:=by
 unfold jj jets6
 cases h:Nat.ble (2 *ₙ d) w with
 | true=>rw[if_pos (show 2*d≤w from Nat.ble_eq.mp h)];rfl
 | false=>
   rw[if_neg (show ¬(2*d≤w) from fun ht=>by have he:=Nat.ble_eq.mpr ht; change Nat.ble (2 *ₙ d) w=true at he;rw[h] at he;contradiction)]
   rfl
def val(D W A x a n i:ℕ):=
 let j:=n +ₙ i +ₙ 1
 jj (D +ₙ 1 -ₙ x *ₙ j) (W +ₙ 1 -ₙ j) *ₙ (A -ₙ a *ₙ j) *ₙ (radix +ₙ j)
theorem ve(D W A x a n i:ℕ):
 val D W A x a n i=radix*driftCore D W A x a (n+i)+driftCore D W A x a (n+i)*(n+i+1):=by
 rw[mul_comm radix,←Nat.mul_add]
 unfold val driftCore
 rw[←joe]
 rfl
theorem sep{r s t u v z:ℕ}(he:r*u+v=r*s+t)(hv:v≤z*u)(ht:t<r)(hc:z*s<r):
 u=s∧v=t:=by
 have hu:u≤s:=by
  by_contra! h
  have h':=Nat.mul_le_mul_left r h
  rw[Nat.mul_succ] at h'
  omega
 have hl:s≤u:=by
  by_contra! h
  have h':=Nat.mul_le_mul_left r h
  rw[Nat.mul_succ] at h'
  have hh:=Nat.mul_le_mul_left z hu
  omega
 have e:=le_antisymm hu hl
 exact ⟨e,Nat.add_left_cancel (e ▸ he: r*s+v=r*s+t)⟩
theorem extend{D W A x a n u v:ℕ}(h:DriftSums D W A x a n u v)(m s t:ℕ)
 (hs:blocks (val D W A x a n) m=radix*s+t)(ht:t<radix∧(n+m)*s<radix):
 DriftSums D W A x a (n+m) (u+s) (v+t):=by
 apply DriftSums.extend h m s t
 all_goals
  have he:=hs
  rw[blocks_eq] at he
  simp only[ve,sum_add_distrib,←Finset.mul_sum] at he
  have h₁:(∑i∈range m,driftCore D W A x a (n+i)*(n+i+1))≤(n+m)*∑i∈range m,driftCore D W A x a (n+i):=by
   rw[Finset.mul_sum]
   apply sum_le_sum
   intro j hj
   rw[mul_comm (n+m)]
   exact Nat.mul_le_mul_left _ (by have:=mem_range.mp hj;omega)
  rw[blocks_eq]
  first|exact (sep he h₁ ht.1 ht.2).1|exact (sep he h₁ ht.1 ht.2).2
end FoldMom18
end Iris71.Geo.Radial.Quintic

import ProximityPrize.SubmissionBinaryLower.G2Ledger77PartBase
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Push
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Ledger77
/-- All the price signs and the two-sided normalization of the selected
    denominator, kept separate from the strict win and debt tests. -/
structure Line (t n m v db dt du ix back j l g boost cut q h ds Y F E : ℚ) : Prop extends Cost t n m v db dt du ix back j l g boost cut q h ds Y F E 0 where
 dn:db<=g+ds
 qn:0<=q
 hn:0<=h
 hits:1476740<=Y+l+j
 zt:0<=t
 zn:0<=n
 zm:0<=m
 zv:0<=v
 zdb:0<=db
 zdt:0<=dt
 zdu:0<=du
 zix:0<=ix
 zback:0<=back
 zj:0<=j
 zl:0<=l
 zg:0<=g
 zboost:0<=boost
section
variable {t n m v db dt du ix back j l g boost cut q h ds Y F E : ℚ} (b : Line t n m v db dt du ix back j l g boost cut q h ds Y F E)
include b
theorem Line.qs:q+boost/50<=dt:=by
 linear_combination b.qDeg+b.bt/50
theorem Line.sp:F+20000000*(back-du-9*dt)+100000000*(20*db+9*du+19*dt+6*q+9*h)
 + 3870250000*n+1420000000*m+2580250000*j<=
 100000000*(4*(t+5242874)+5*(t+4194300)-20*1048575+20*ix)
 + 3870250000*2097152+3229750000*v:=by
 linear_combination b.spend
theorem Line.credit (rate:ℚ) (lo:0<=rate) (hi:rate<=40500) (yn:0<=Y) :
 10000*(t+4194300+4*(ds+dt+ix))+rate*(1476740-l-j)+9500*v<=
  E+10000*(4*db+du+4*dt+q+h):=by
 have a:=mul_le_mul_of_nonneg_left b.hits lo
 have u:=mul_nonneg (sub_nonneg.mpr hi) yn
 linear_combination b.earn+a+u
end
/-- The arithmetic works at every level through the rational ceiling, so
    the integer floor used by the dimension argument is an admissible choice. -/
def Purchase (n m j l g E den amount cl mg head budget:ℚ):Prop:=
 ∀ L:ℚ,den*L ≤ amount->
  5*L < 2*E+5*(cl*l+40000*j+mg*g)/\
  L+head*n+12000*(m-j)<=budget
theorem Purchase.floor {n m j l g E den amount cl mg head budget:ℚ}
 (p:Purchase n m j l g E den amount cl mg head budget) (hd:0 < den) :
 let L:ℚ:=↑⌊amount/den⌋
 5*L < 2*E+5*(cl*l+40000*j+mg*g)/\
 L+head*n+12000*(m-j)<=budget:=by
 apply p
 rw [mul_comm]
 exact (le_div_iff₀ hd).mp (Int.floor_le _)
/-- Inputs in the order and units of zcJ and right after substituting
    card C = n and charge = 0. No row or failed price is assumed. -/
theorem ofPole {w n m v db dt du ix back j l g boost cut q h ds Y F E:ℕ}
 (wf:5242874<=w)
 (sd:g+ds<=db) (qd:q+cut<=dt) (lc:h<=4*ix) (bt:boost<=50*cut)
 (sp:F+20000000*back+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
  3050000000*n+1420000000*m+2580250000*j+820250000*n<=
  10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (er:10000*(w-1048574+4*(ds+dt+ix))+40500*Y+9500*v<=
  E+10000*(4*db+du+4*dt+q+h)) :
 Cost ((w:ℚ)-5242874) n m v db dt du ix ((back+(du+9*dt):ℕ):ℚ)
  j l g boost cut q h ds Y F E 0:=by
 have sm:1048574<=w:=by omega
 have big:20*1048575<=4*w+5*(w-1048574):=by omega
 refine ⟨by exact_mod_cast (show ds+g<=db by omega),by exact_mod_cast qd,
  by exact_mod_cast lc,Nat.cast_nonneg _,by exact_mod_cast bt,Nat.cast_nonneg _,Nat.cast_nonneg _,?_,?_⟩
 ·have s:=Nat.cast_le (α:=ℚ) |>.mpr sp
  rw [Nat.cast_add,Nat.cast_add] at s
  push_cast [big,sm] at s ⊢
  linear_combination s
 ·have e:=Nat.cast_le (α:=ℚ) |>.mpr er
  push_cast [sm] at e
  linear_combination e
theorem toLine {w n m v db dt du ix back j l g boost cut q h ds Y F E:ℕ}
 (wf:5242874<=w)
 (c:Cost ((w:ℚ)-5242874) n m v db dt du ix ((back+(du+9*dt):ℕ):ℚ)
  j l g boost cut q h ds Y F E 0)
 (degree:db<=g+ds) (hits:1476740<=Y+l+j) :
 Line ((w:ℚ)-5242874) n m v db dt du ix ((back+(du+9*dt):ℕ):ℚ)
  j l g boost cut q h ds Y F E:=by
 refine ⟨c,by exact_mod_cast degree,Nat.cast_nonneg _,Nat.cast_nonneg _,
  by exact_mod_cast hits,sub_nonneg.mpr (by exact_mod_cast wf),?_,?_,?_,?_,?_,
  ?_,?_,?_,?_,?_,?_,?_⟩ <;> exact Nat.cast_nonneg _
theorem ofPole44 {w n m v db dt du ix back j l g boost cut q h ds Y F E:ℕ}
 (wf:5242874<=w)
 (sd:g+ds<=db) (qd:q+cut<=dt) (lc:h<=4*ix) (bt:boost<=50*cut)
 (sp:F+20000000*back+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
  3050000000*n+1402000000*m+2598250000*j+820250000*n<=
  10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (er:10000*(w-1048574+4*(ds+dt+ix))+40500*Y+9500*v<=
  E+10000*(4*db+du+4*dt+q+h)) :
 Cost ((w:ℚ)-5242874) n m v db dt du ix ((back+(du+9*dt):ℕ):ℚ)
  j l g boost cut q h ds Y F E 18000000:=by
 have sm:1048574<=w:=by omega
 have big:20*1048575<=4*w+5*(w-1048574):=by omega
 refine ⟨by exact_mod_cast (show ds+g<=db by omega),by exact_mod_cast qd,
  by exact_mod_cast lc,Nat.cast_nonneg _,by exact_mod_cast bt,Nat.cast_nonneg _,Nat.cast_nonneg _,?_,?_⟩
 ·have s:=Nat.cast_le (α:=ℚ) |>.mpr sp
  rw [Nat.cast_add,Nat.cast_add] at s
  push_cast [big,sm] at s ⊢
  linear_combination s
 ·have e:=Nat.cast_le (α:=ℚ) |>.mpr er
  push_cast [sm] at e
  linear_combination e
end ProximityPrize.SubmissionBinaryLower.Ledger77
end

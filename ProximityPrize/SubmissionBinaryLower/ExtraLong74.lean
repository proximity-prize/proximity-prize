import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.TMoveAt69
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.CutSumF
set_option maxHeartbeats 3500000
set_option maxRecDepth 6400
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh

private theorem u4V {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
 (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3≤j) :
 let h:ℤ:=2^l
 let d:=h*D
 let t:=k-r+w
 0<h ∧ -h≤d ∧ 8*h∣g ∧ h∣d ∧ h∣t ∧
 (t≤ -h ∨ h≤t ∨ t=0) ∧ (d<0 → (t≤ -3*h ∨ 3*h≤t ∨ t=h ∨ t= -h) ∧ 2*h∣t-h) := by
 let h:ℤ:=2^l
 have hp:0<h:=by unfold h;positivity
 have hd:8*h∣(2:ℤ)^j:=by
   change (2:ℤ)^3*2^l ∣ _
   rw [mul_comm,←pow_add];exact pow_dvd_pow _ lj
 have zz:h∣z:=(show h∣8*h from dvd_mul_left _ _).trans (hd.trans ft.zd)
 obtain ⟨v₀,hz⟩:=zz
 have hc:h*(u-v₀)=k-r+w:=by rw[mul_sub,←hz];have ho:=ft.ord;change h*u=_ at ho;omega
 have lo : -h ≤ h*D := by
  have h₁:D≥ -1:=by have:=ft.lo;omega
  simpa only[mul_neg_one] using mul_le_mul_of_nonneg_left h₁ hp.le
 refine ⟨hp,lo,hd.trans ft.gd,dvd_mul_right _ _,⟨u-v₀,hc.symm⟩,?_,?_⟩
 ·rw [←hc]
  rcases lt_trichotomy (u-v₀) 0 with h0|h0|h0
  ·left; simpa only[mul_neg_one] using mul_le_mul_of_nonneg_left (show u-v₀≤ -1 by omega) hp.le
  ·right;right;rw[h0,mul_zero]
  ·right;left;simpa only[mul_one] using mul_le_mul_of_nonneg_left (show 1≤u-v₀ by omega) hp.le
 ·intro neg
  have nd:D<0:=lt_of_not_ge (fun dn=>not_lt.mpr (mul_nonneg hp.le dn) neg)
  have hmod:u%2=1:=by have:=ft.lo;omega
  obtain ⟨b₀,hb⟩:=hd.trans ft.zd
  have ev:v₀=8*b₀:=by apply mul_left_cancel₀ hp.ne';rw [←hz,hb,mul_assoc, mul_left_comm]
  rw [←hc]
  constructor
  ·rcases (show u-v₀≤ -3 ∨ 3≤u-v₀ ∨ u-v₀=1 ∨ u-v₀= -1 by omega) with h0|h0|h0|h0
   ·left;simpa only[mul_comm h (-3)] using mul_le_mul_of_nonneg_left h0 hp.le
   ·right;left;simpa only[mul_comm h 3] using mul_le_mul_of_nonneg_left h0 hp.le
   ·right;right;left;rw[h0,mul_one]
   ·right;right;right;rw[h0,mul_neg_one]
  ·have he:2∣u-v₀-1:=by omega
   rw[mul_comm 2]
   simpa only[mul_sub,mul_one] using mul_dvd_mul_left h he

def uAUr : ueU := ⟨3,10,0,2,-10,14,0,10,0⟩
theorem uCVQ {j l:ℕ} (lj:l+3≤j) (hl:l=6) : uAUr.Good72 1 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l≤g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,uAUr,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
def uAA9 : ueU := ⟨13,13,15,-2,-13,28,-50,13,0⟩
theorem uA8S {j l:ℕ} (lj:l+3≤j) (hl:l=2 ∨ l=3) : uAA9.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l≤g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=4 ∨ (2:ℤ)^l=8:=by rcases hl with rfl|rfl <;> decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,uAA9,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 ∨ e=1 := by clear * - en eu; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | grind -ring (liaSteps := 2400)
 ·omega
def uABA : ueU := ⟨14,14,-15,-3,-13,17,-56,14,0⟩
theorem uA8T {j l:ℕ} (lj:l+3≤j) (hl:l=2 ∨ l=3) : uABA.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l≤g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=4 ∨ (2:ℤ)^l=8:=by rcases hl with rfl|rfl <;> decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,uABA,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 ∨ e=1 := by clear * - en eu; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | (have hw : w≤0 ∨ 1≤w:=(by omega); rcases hw with hw|hw <;> by_cases ht:r≤3 <;> omega)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 ∨ e=1 := by clear * - en eu; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | grind -ring (liaSteps := 2400)
 ·have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 ∨ e=1 := by clear * - en eu; omega
  have hgg : g=32 ∨ g=64 ∨ g≥96:=(by clear * - gd ge;omega)
  have pp : (2:ℤ)^l=8 → 8∣k-r+w:=by intro h8; rw[←h8];exact tt
  clear * - hb74 he74 hgg an so wm wv wp va ve bn bi er td lo lh upp floor pos pp
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> rcases hgg with gg|gg|gg
  ·by_cases h3:r≤20
   ·omega
   ·omega
  ·rcases lh with hl4|hl8
   ·omega
   ·specialize pp hl8
    by_cases h4:r≤42
    ·omega
    ·omega
  ·omega
  ·by_cases h3:r≤21
   ·omega
   ·by_cases h4:k-r+w≤36
    ·omega
    ·omega
  ·rcases lh with hl4|hl8
   ·omega
   ·specialize pp hl8
    by_cases h4:r≤41
    ·omega
    ·by_cases h5:k-r+w≤80
     ·omega
     ·omega
  ·omega
  ·omega
  ·omega
  ·omega
  ·by_cases h3:k-r+w≤40
   ·by_cases h4:r≤23
    ·omega
    ·by_cases h5:k-r+w≤36
     ·by_cases h6:r≤25
      ·omega
      ·omega
     ·omega
   ·omega
  ·rcases lh with hl4|hl8
   ·omega
   ·specialize pp hl8
    by_cases h4:r≤43
    ·omega
    ·by_cases h5:k-r+w≤80
     ·by_cases h6:r≤45
      ·omega
      ·by_cases h7:k-r+w≤72
       ·omega
       ·omega
     ·omega
  ·omega
  ·by_cases h3:r≤20
   ·omega
   ·omega
  ·rcases lh with hl4|hl8
   ·omega
   ·specialize pp hl8
    by_cases h4:r≤42
    ·omega
    ·omega
  ·omega
  ·by_cases h3:k-r+w≤40
   ·by_cases h4:r≤21
    ·omega
    ·by_cases h5:k-r+w≤36
     ·by_cases h6:r≤23
      ·omega
      ·omega
     ·omega
   ·omega
  ·rcases lh with hl4|hl8
   ·omega
   ·specialize pp hl8
    by_cases h4:r≤41
    ·omega
    ·by_cases h5:k-r+w≤80
     ·by_cases h6:r≤43
      ·omega
      ·by_cases h7:k-r+w≤72
       ·omega
       ·omega
     ·omega
  ·omega
def uAUs : ueU := ⟨5,5,-6,-1,-5,14,-2,5,0⟩
theorem uCVR {j l:ℕ} (lj:l+3≤j) (hl:l=2) : uAUs.Good72 1 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l≤g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have lh:(2:ℤ)^l=4:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,uAUs,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 ∨ e=1 := by clear * - en eu; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | grind -ring (liaSteps := 2400)
 ·have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 ∨ e=1 := by clear * - en eu; omega
  have hgg : g=32 ∨ g=64 ∨ g≥96:=(by clear * - gd ge;omega)
  have pp:(2:ℤ)^l*D<0 → 8∣k-r+w-4 := by intro hn; specialize parity hn; rw[lh] at parity; exact parity
  clear * - hb74 he74 hgg an so wm wv wp va ve bn bi er td lo lh upp floor pos pp
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> rcases hgg with gg|gg|gg
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    by_cases h4:r≤20
    ·omega
    ·by_cases h5:k-r+w≤36
     ·omega
     ·by_cases h6:r≤22
      ·by_cases h7:a≤1
       ·omega
       ·omega
      ·omega
   ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    omega
   ·omega
  ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    by_cases h4:r≤21
    ·omega
    ·by_cases h5:k-r+w≤36
     ·by_cases h6:r≤23
      ·omega
      ·by_cases h7:k-r+w≤28
       ·omega
       ·omega
     ·omega
   ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    by_cases h4:r≤41
    ·omega
    ·by_cases h5:k-r+w≤84
     ·by_cases h6:r≤43
      ·omega
      ·omega
     ·omega
   ·omega
  ·omega
  ·omega
  ·omega
  ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    omega
   ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    omega
   ·omega
  ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    by_cases h4:r≤20
    ·omega
    ·omega
   ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    omega
   ·omega
  ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    by_cases h4:k-r+w≤36
    ·by_cases h5:r≤23
     ·omega
     ·omega
    ·omega
   ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    omega
   ·omega
  ·omega
def uAUt : ueU := ⟨3,13,0,3,-13,58,0,13,0⟩
theorem uCVS {j l:ℕ} (lj:l+3≤j) (hl:l=4) : uAUt.Good72 2 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l≤g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=16:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [ueU.value,uAUt,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
def uAUu : ueU := ⟨3,13,0,3,-13,13,-14,13,5⟩
theorem uCVT {j l:ℕ} (lj:l+3≤j) (hl:l=6) : uAUu.Good72 4 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l≤g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [ueU.value,uAUu,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 ∨ e=1 := by clear * - en eu; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | grind -ring (liaSteps := 2400)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
def uAUv : ueU := ⟨7,7,-7,-1,-7,8,-28,7,0⟩
theorem uCVU {j l:ℕ} (lj:l+3≤j) (hl:4≤l) : uAUv.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l≤g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(16:ℤ)≤2^l:=show (2:ℤ)^4≤2^l from pow_le_pow_right₀ (by decide) hl
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [ueU.value,uAUv,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 ∨ e=1 := by clear * - en eu; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | (have hw : w≤0 ∨ 1≤w:=(by omega); rcases hw with hw|hw <;> by_cases ht:r≤3 <;> omega)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
def uAUw : ueU := ⟨7,7,-6,-1,-7,8,-28,7,0⟩
theorem uCVV {j l:ℕ} (lj:l+3≤j) (hl:4≤l) : uAUw.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l≤g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(16:ℤ)≤2^l:=show (2:ℤ)^4≤2^l from pow_le_pow_right₀ (by decide) hl
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [ueU.value,uAUw,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 ∨ e=1 := by clear * - en eu; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | (have hw : w≤0 ∨ 1≤w:=(by omega); rcases hw with hw|hw <;> by_cases ht:r≤3 <;> omega)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
set_option maxHeartbeats 12000000
def T75L83 : ueU  :=  ⟨3399,3403,-2230,-680,-3397,8746,-9999,3398,0⟩
theorem T75gL83 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=2) : T75L83.Good72 0 j l  :=  by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩ := u4V ft lj
 have pd:4∣(2:ℤ)^l := show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l := dvd_trans (by decide : (2:ℤ)∣4) pd
 have gd:32∣g := (mul_dvd_mul_left 8 pd).trans gg
 have td := pd.trans tt
 have ds := pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g := fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0)  :=  (ng hn).1
 have lh:(2:ℤ)^l=4 := by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0)  :=  (ng hn).2
 have cs := ft.cases
 have an := ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩ := ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L83,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd := node g0
  have sh := sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:4 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 4 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 4*((k-r+w)/4) ∧ 4*((k-r+w)/4) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*4*(g/32) ∧ 8*4*(g/32) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 4*(((2:ℤ)^l*D)/4) ∧ 4*(((2:ℤ)^l*D)/4) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:g ≤ 0 ∧ 0 ≤ g := by clear * - g0 ii iv vn eu en;omega
  have rr20:w ≤ r+i := by clear * - wi ii iv vn eu en;omega
  have rr21:0 ≤ w ∨ -w ≤ k := by clear * - zero ii iv vn eu en;omega
  have rr22:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0 := by clear * - z3 ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k := by clear * - z3 ii iv vn eu en;omega
  have rr24:i+v ≤ 0 ∨ e ≤ 0 := by clear * - nd ii iv vn eu en;omega
  have rr25:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w ∨ k ≤ 1 := by clear * - sh ii iv vn eu en;omega
  have rr26:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D) := by clear * - zl ii iv vn eu en;omega
  have rr27:g-((2:ℤ)^l*D) ≤ 4*((g-(2:ℤ)^l*D)/4) ∧ 4*((g-(2:ℤ)^l*D)/4) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr28:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr30:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-4 ≤ 2*4*((k-r+w-4)/8) ∧ 2*4*((k-r+w-4)/8) ≤ k-r+w-4 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(3399)*k+(3403)*r+(-2230)*e+(-680)*w+(-3397)*g+(8746)*i+(-9999)*v+(3398)*((2:ℤ)^l*D) ≤ 0 := by clear * - hn g0;omega
  exact _go 120 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (v))) (_B 3 (_L (e)) (_B 4 (_L (r)) (_L (k))))) (_B 8 (_B 6 (_L (w)) (_B 7 (_L (((2:ℤ)^l))) (_L (((2:ℤ)^l*D))))) (_B 9 (_L ((r-e)/2)) (_B 10 (_L (g)) (_L ((k-r+w-4)/8)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_a (_v 0) (_v 1)) (_n 1))))) (_B 5 (_B 4 (_L (_le (_n 0) (_v 2))) (_L (_le (_v 2) (_n 1)))) (_B 6 (_L (_le (_n 0) (_v 3))) (_L (_le (_n 0) (_a (_v 4) (_v 0))))))) (_B 10 (_B 8 (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 4)) (_v 5)))) (_B 9 (_L (_le (_g (_v 6)) (_v 7))) (_L (_le (_n 4) (_v 6))))) (_B 12 (_B 11 (_L (_le (_v 6) (_n 4))) (_L (_le (_s (_v 3) (_v 2)) (_m 2 (_v 8))))) (_B 13 (_L (_le (_m 2 (_v 8)) (_s (_v 3) (_v 2)))) (_L (_al (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_g (_v 6))) (_al (_le (_v 6) (_a (_s (_v 4) (_v 3)) (_v 5))) (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 0)) (_le (_n 0) (_a (_s (_v 4) (_v 3)) (_v 5))))))))))) (_B 21 (_B 17 (_B 15 (_L (_le (_v 9) (_n 0))) (_B 16 (_L (_le (_n 0) (_v 9))) (_L (_le (_v 5) (_a (_v 3) (_v 0)))))) (_B 19 (_B 18 (_L (_al (_le (_n 0) (_v 5)) (_le (_g (_v 5)) (_v 4)))) (_L (_al (_le (_v 1) (_n 0)) (_bo (_le (_n 2) (_v 3)) (_le (_v 5) (_n 0)))))) (_B 20 (_L (_al (_le (_v 1) (_n 0)) (_al (_le (_n 0) (_v 5)) (_le (_s (_n 1) (_v 5)) (_v 4))))) (_L (_al (_le (_a (_v 0) (_v 1)) (_n 0)) (_le (_v 2) (_n 0))))))) (_B 24 (_B 22 (_L (_al (_le (_s (_s (_v 3) (_v 4)) (_v 5)) (_v 7)) (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_v 7)))) (_B 23 (_L (_al (_le (_n 0) (_v 7)) (_bo (_le (_s (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 4)) (_m 8 (_v 10))) (_le (_m 8 (_v 10)) (_s (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 4)))))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 3399 (_v 4))) (_m 3403 (_v 3))) (_m (-2230) (_v 2))) (_m (-680) (_v 5))) (_m (-3397) (_v 9))) (_m 8746 (_v 0))) (_m (-9999) (_v 1))) (_m 3398 (_v 7))) (_n 0))))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_J 21 (_J 20 (_J 17 (_E (_v 8) (-1) (_V 4 0x1050104010b0218) (_V 10 0x10703db0a146a302954e1a0a507f6c2901a8a0a3845b028c72900a008b602980217)) (_E (_v 8) (-1) (_V 4 0x1050104010b0218) (_V 10 0x10703db0a146a302954e1a0a507f6c2901a8a0a3845b028c72900a008b602980217))) (_J 22 (_J 18 (_V 9 0xfef0a1cbf602851fdb0a581fdc2951a220a50d5c429227cf0a38dac42800317) (_V 9 0xfef0a1c7f6c29607f70a5468882942fd80a48d5c428227cf0a39b0882800317)) (_J 13 (_V 10 0x3fbc2872fd80a149f482951a220a50d5c428227cf0a387f6c28d1fdb0a25b0882800317) (_J 13 (_J 18 (_V 10 0x2a8c2850d460a5422d8294270f0a483fbc2900d450a380434042448ec2800117) (_V 10 0x351829508b60a503fbc2991a920a489c3c2820d450a380434042524e42800117)) (_J 18 (_V 9 0xfef0a1cbf6028527d20a54688829435710a489f3c28e1fdb0a34dac42800317) (_V 9 0xfef0a1c9f482951a220a50bf6029235710a089f3c28e1fdb0a35b0882800317)))))) (_J 17 (_J 20 (_E (_v 8) (-1) (_V 4 0x1050104010b0218) (_J 22 (_V 10 0x23b828708b10a58125429503570a502b6c2910d450a3822d828c0ab70a0045b02980117) (_J 13 (_E (_v 2) 0 (_V 10 0xba9c287278c0a19097829508af0a518f5829142590a3864346424ae3829a0517) (_E (_v 8) 1 (_V 9 0x106010401140111010d010b01090101021b) (_V 11 0xd470a1c640829407f70a446a2828e1a960a306a3028a1a8c0a20d604280352c0a6c24a829a0217))) (_J 13 (_V 11 0x1ed0a143518295270f0a503fbc2900d450a386a3428d08b60a306a34289394a0a0045b02980117) (_V 10 0x23b82870d460a540d5c2940adb0a44351428e08b10a6822d828c0ab70a0045b02980117))))) (_J 22 (_V 9 0x270f0a1c70a82851c160a58640829522d80a50d5c429135140a384dec2800417) (_J 13 (_E (_v 0) 0 (_V 10 0x9c3c2871c2a0a18d46029522d80a51466c29135140a385034502422bc2990417) (_V 10 0x6a482860d460a5422d82940aa30a449c3c2820d450a3814341424ba9c2990117)) (_J 13 (_V 10 0x2a8c2850d460a5422d82940fef0a409c3c2820d450a386a3428d1a8d0a24e5282800117) (_V 9 0x270f0a1c4dec28608af0a14d46029522d80a5123b029135140a38226c2990417))))) (_J 20 (_E (_v 8) (-1) (_V 4 0x1050104010b0218) (_J 22 (_V 10 0x3fbc2870dbf0a149f4829635710a501fdc29127cf0a38688828c6c220a00d1102980317) (_J 13 (_E (_v 8) 1 (_V 6 0x1040111010d010b0109021a) (_V 11 0xfef0a1c36fc29535710a5056d829127cf0a38688828c1a130a28684c2886c220a00d11029a0317)) (_J 13 (_V 11 0x1ed0a143518295270f0a503fbc2900d450a386a3428d08b60a306a34289394a0a0045b02980117) (_V 10 0x3fbc28727d20a54d5c429415b60a449f3c28e1a130a68688828c6c220a00d1102980317))))) (_J 18 (_V 9 0x3fbc2870f0527d20a54688829435710a48bf2429127cf0a38dac42800317) (_J 22 (_V 9 0xfef0a1c9f482961a220a509f8429207f70a44d5c428227cf0a39b0882800317) (_J 13 (_J 19 (_V 10 0x3fbc28727d20a54688829435710a4cbf6029127cf0a383c343c24dac42800317) (_J 19 (_V 10 0x9c3c287137b0a18d46029522d80a5123b029308af0a44d45028e140d14090417) (_E (_v 1) 0 (_V 10 0x351829508b60a506a482930fef0a60351428e050d0509222a0a009c3c29a0117) (_E (_v 8) 2 (_V 6 0x1140113010d010b0109021b) (_V 11 0xfef0a1c36fc28307f70a4cd5c428227cf0a389f8428c27d20a289f482886c220a013f0829b0317))))) (_J 13 (_V 10 0x351829508b60a503fbc2981a920a489c3c2820d450a386a3428d1a8d0a2524e42800117) (_V 9 0xfef0a1c9f482951a220a50bf6029235710a089f3c28e2fc90a69b0882800317)))))))) 24 ⟨⟨⟨⟨rr0,⟨rr1,rr2⟩⟩,⟨⟨rr3,rr4⟩,⟨rr5,rr6⟩⟩⟩,⟨⟨rr7,⟨rr11,rr12.1⟩⟩,⟨⟨rr12.2,rr13.1⟩,⟨rr13.2,rr17⟩⟩⟩⟩,⟨⟨⟨rr19.1,⟨rr19.2,rr20⟩⟩,⟨⟨rr21,rr22⟩,⟨rr23,rr24⟩⟩⟩,⟨⟨rr26,⟨rr30,bad⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g := by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:4 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 4 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 4*((k-r+w)/4) ∧ 4*((k-r+w)/4) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*4*(g/32) ∧ 8*4*(g/32) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 4*(((2:ℤ)^l*D)/4) ∧ 4*(((2:ℤ)^l*D)/4) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:g ≤ r := by clear * - gr ii iv vn eu en;omega
  have rr22:2*g ≤ w+r ∨ 2*g-i ≤ r := by clear * - far ii iv vn eu en;omega
  have rr23:5*g ≤ 4*r ∨ 2*g ≤ w+r := by clear * - fd ii iv vn eu en;omega
  have rr24:w ≤ r+i ∨ w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wf ii iv vn eu en;omega
  have rr25:w ≤ 2*r+i := by clear * - wc ii iv vn eu en;omega
  have rr26:g-((2:ℤ)^l*D) ≤ 4*((g-(2:ℤ)^l*D)/4) ∧ 4*((g-(2:ℤ)^l*D)/4) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr27:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-4 ≤ 2*4*((k-r+w-4)/8) ∧ 2*4*((k-r+w-4)/8) ≤ k-r+w-4 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(3399)*k+(3403)*r+(-2230)*e+(-680)*w+(-3397)*g+(8746)*i+(-9999)*v+(3398)*((2:ℤ)^l*D) ≤ 0 := by clear * - hn;omega
  obtain rr22|rr22 := rr22
  ·linarith only[bad,rr0,rr11,rr12,rr19,rr20,rr21,rr22,rr4,rr7]
  ·linarith only[bad,rr0,rr11,rr12,rr19,rr20,rr22,rr4,rr6,rr7]
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:4 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 4 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 4*((k-r+w)/4) ∧ 4*((k-r+w)/4) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*4*(g/32) ∧ 8*4*(g/32) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 4*(((2:ℤ)^l*D)/4) ∧ 4*(((2:ℤ)^l*D)/4) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:k ≤ r-w ∧ r-w ≤ k := by clear * - kn ii iv vn eu en;omega
  have rr22:g-((2:ℤ)^l*D) ≤ r+i := by clear * - lg ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 2 ≤ r := by clear * - vr ii iv vn eu en;omega
  have rr24:g-((2:ℤ)^l*D) ≤ 4*((g-(2:ℤ)^l*D)/4) ∧ 4*((g-(2:ℤ)^l*D)/4) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr25:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr26:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-4 ≤ 2*4*((k-r+w-4)/8) ∧ 2*4*((k-r+w-4)/8) ≤ k-r+w-4 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(3399)*k+(3403)*r+(-2230)*e+(-680)*w+(-3397)*g+(8746)*i+(-9999)*v+(3398)*((2:ℤ)^l*D) ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (v))) (_B 3 (_L (e)) (_B 4 (_L (r)) (_L (k))))) (_B 8 (_B 6 (_L (w)) (_B 7 (_L (((2:ℤ)^l))) (_L ((r-e)/2)))) (_B 9 (_L (g)) (_B 10 (_L (((2:ℤ)^l*D))) (_L ((g-((2:ℤ)^l*D))/4)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_a (_v 0) (_v 1)) (_n 1))))) (_B 5 (_B 4 (_L (_le (_v 2) (_n 1))) (_L (_le (_n 0) (_v 3)))) (_B 6 (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 4)) (_v 5)))) (_L (_le (_n 4) (_v 6)))))) (_B 10 (_B 8 (_L (_le (_v 6) (_n 4))) (_B 9 (_L (_le (_s (_v 3) (_v 2)) (_m 2 (_v 7)))) (_L (_le (_m 2 (_v 7)) (_s (_v 3) (_v 2)))))) (_B 12 (_B 11 (_L (_le (_m 8 (_v 6)) (_v 8))) (_L (_le (_v 1) (_v 2)))) (_B 13 (_L (_le (_v 4) (_s (_v 3) (_v 5)))) (_L (_le (_s (_v 3) (_v 5)) (_v 4))))))) (_B 21 (_B 17 (_B 15 (_L (_le (_s (_v 8) (_v 9)) (_a (_v 3) (_v 0)))) (_B 16 (_L (_al (_le (_v 1) (_n 0)) (_le (_n 2) (_v 3)))) (_L (_le (_s (_v 8) (_v 9)) (_m 4 (_v 10)))))) (_B 19 (_B 18 (_L (_le (_m 4 (_v 10)) (_s (_v 8) (_v 9)))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 3399 (_v 4))) (_m 3403 (_v 3))) (_m (-2230) (_v 2))) (_m (-680) (_v 5))) (_m (-3397) (_v 8))) (_m 8746 (_v 0))) (_m (-9999) (_v 1))) (_m 3398 (_v 9))) (_n 0)))) (_B 20 (_L _0) (_L _0)))) (_B 25 (_B 23 (_B 22 (_L _0) (_L _0)) (_B 24 (_L _0) (_L _0))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_E (_v 7) (-1) (_V 4 0x104010301080213) (_J 15 (_E (_v 2) 0 (_V 10 0x3fbc28508060a10d5c428f27d20a381fdc28d030a18060edf0a0068882940312) (_E (_v 4) (-1) (_V 8 0x105010d030201090701031501140213) (_E (_v 0) 0 (_E (_v 4) 0 (_V 8 0x105010d010904010317031601140213) (_E (_v 7) 0 (_V 11 0xb590a0c9c3c28f0d460a380aa028c010a02a30a202018539028005460a603fbc2970112) (_E (_v 10) 0 (_V 12 0xaa02850d460a4071bc28f010a0d4b0a24201868c828035180a646a5829807f70a5c12542940112) (_V 11 0xfef0a14688828308060a44d5c428f2fd80a381fdc28d030a180606d90a0080602990312)))) (_V 10 0x2a30a1422d82831c830a3c351828e050c010a08060cfb0a5820182950112)))) (_E (_v 0) 0 (_E (_v 7) 0 (_V 4 0x103010f01080215) (_E (_v 1) 0 (_E (_v 2) 0 (_V 10 0x3fbc28508060a3c9f4828e07f70a340c2860183b7c2801a220a5cd5c42960312) (_E (_v 10) 0 (_V 12 0x3fbc28527d20a401fdc28d030a2fd80a246018dac42809f480a6056d829735710a597ec02950312) (_V 11 0xfef0a14688828308060a44bf6028e07f70a340c2860181b6428020180a60d5c42960312))) (_E (_v 4) 2 (_V 8 0x105010d010b01090317051602150314) (_E (_v 10) 0 (_V 12 0x351829002a80a3007b428b25220a0804282a8c2890806474c0a00d4602980fef0a5c55182950112) (_E (_v 7) 1 (_V 7 0x1030111010e0108021904180114) (_E (_v 10) 1 (_V 12 0x3fbc28527d20a401fdc28d15b60a2c7eec282030a2fd80a24601959b02809f480a697ec02990312) (_E (_v 7) 3 (_V 7 0x1030111010e0108021b041a0114) (_E (_v 4) 4 (_V 8 0x105010d010b0109021b05160314031c) (_V 10 0x2a30a1422d82830d460a381430720c282010a0806297e0a00201829c0112))))))))) (_V 10 0x3fbc2851a220a0c201828f27d20a381fdc28d35710a080c28601911402940312)))) 19 ⟨⟨⟨⟨rr0,⟨rr1,rr2⟩⟩,⟨⟨rr4,rr5⟩,⟨rr7,rr12.1⟩⟩⟩,⟨⟨rr12.2,⟨rr13.1,rr13.2⟩⟩,⟨⟨rr19,rr20⟩,⟨rr21.1,rr21.2⟩⟩⟩⟩,⟨⟨⟨rr22,⟨rr23,rr24.1⟩⟩,⟨⟨rr24.2,bad⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:4 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 4 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 4*((k-r+w)/4) ∧ 4*((k-r+w)/4) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*4*(g/32) ∧ 8*4*(g/32) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 4*(((2:ℤ)^l*D)/4) ∧ 4*(((2:ℤ)^l*D)/4) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wm ii iv vn eu en;omega
  have rr22:w ≤ 2*r+i-4*v := by clear * - wv ii iv vn eu en;omega
  have rr23:5*w ≤ 4*g+4*r-2*e+5*i+2 := by clear * - wp ii iv vn eu en;omega
  have rr24:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a := by clear * - va ii iv vn eu en;omega
  have rr25:g-((2:ℤ)^l*D) ≤ 4*((g-(2:ℤ)^l*D)/4) ∧ 4*((g-(2:ℤ)^l*D)/4) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr26:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-4 ≤ 2*4*((k-r+w-4)/8) ∧ 2*4*((k-r+w-4)/8) ≤ k-r+w-4 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(3399)*k+(3403)*r+(-2230)*e+(-680)*w+(-3397)*g+(8746)*i+(-9999)*v+(3398)*((2:ℤ)^l*D) ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 7 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (v)) (_L (e)))) (_B 5 (_B 4 (_L (k)) (_L (w))) (_B 6 (_L (a)) (_L (((2:ℤ)^l)))))) (_B 10 (_B 8 (_L (((2:ℤ)^l*D))) (_B 9 (_L (r)) (_L ((r-e)/2)))) (_B 12 (_B 11 (_L ((k-r+w)/4)) (_L (g))) (_B 13 (_L (g/32)) (_L ((k-r+w-4)/8)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_v 1)))) (_B 3 (_L (_le (_a (_v 0) (_v 1)) (_n 1))) (_L (_le (_n 0) (_v 2))))) (_B 6 (_B 5 (_L (_le (_v 2) (_n 1))) (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 3)) (_v 4))))) (_B 7 (_L (_le (_n 0) (_v 5))) (_L (_le (_g (_v 6)) (_v 7)))))) (_B 12 (_B 10 (_B 9 (_L (_le (_n 4) (_v 6))) (_L (_le (_v 6) (_n 4)))) (_B 11 (_L (_le (_s (_v 8) (_v 2)) (_m 2 (_v 9)))) (_L (_le (_m 2 (_v 9)) (_s (_v 8) (_v 2)))))) (_B 14 (_B 13 (_L (_le (_a (_s (_v 3) (_v 8)) (_v 4)) (_m 4 (_v 10)))) (_L (_le (_m 4 (_v 10)) (_a (_s (_v 3) (_v 8)) (_v 4))))) (_B 15 (_L (_le (_v 11) (_m 32 (_v 12)))) (_B 16 (_L (_le (_m 32 (_v 12)) (_v 11))) (_L (_le (_m 8 (_v 6)) (_v 11)))))))) (_B 25 (_B 21 (_B 19 (_B 18 (_L (_le (_v 1) (_v 2))) (_L (_le (_v 4) (_s (_a (_m 2 (_v 11)) (_v 5)) (_v 8))))) (_B 20 (_L (_le (_s (_a (_m 2 (_v 11)) (_v 5)) (_v 8)) (_v 4))) (_L (_le (_v 4) (_s (_a (_m 2 (_v 8)) (_v 0)) (_m 4 (_v 1))))))) (_B 23 (_B 22 (_L (_le (_m 5 (_v 4)) (_a (_a (_s (_a (_m 4 (_v 11)) (_m 4 (_v 8))) (_m 2 (_v 2))) (_m 5 (_v 0))) (_n 2)))) (_L (_al (_le (_v 1) (_n 0)) (_bo (_le (_v 5) (_n 1)) (_le (_n 1) (_v 5)))))) (_B 24 (_L (_al (_le (_n 0) (_v 7)) (_bo (_le (_s (_a (_s (_v 3) (_v 8)) (_v 4)) (_n 4)) (_m 8 (_v 13))) (_le (_m 8 (_v 13)) (_s (_a (_s (_v 3) (_v 8)) (_v 4)) (_n 4)))))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 3399 (_v 3))) (_m 3403 (_v 8))) (_m (-2230) (_v 2))) (_m (-680) (_v 4))) (_m (-3397) (_v 11))) (_m 8746 (_v 0))) (_m (-9999) (_v 1))) (_m 3398 (_v 7))) (_n 0)))))) (_B 29 (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0))) (_B 31 (_B 30 (_L _0) (_L _0)) (_B 32 (_L _0) (_B 33 (_L _0) (_L _0))))))) (_J 23 (_V 11 0x351c285119a0a106a3029706350a5038b02932e1101ce0a4039c02880e2c0a1859282800218) (_E (_v 10) 10 (_E (_v 13) 4 (_E (_v 0) 0 (_E (_v 2) 0 (_V 12 0xaa04285129f0a5cbf6029319470a44755c290a85a0a2109782872fd80a18ad3c28044d50a7653e029b0518) (_E (_v 9) 11 (_V 12 0x1050504021703130610050a3008030604010a1e031c101b) (_J 22 (_E (_v 12) 1 (_V 13 0xd470a14640829607f70a4c2a7028e129f0a2c6a302891a8c0a1c1fdc2861c7f0a00054e0039f253e0a7804cc29d0218) (_V 13 0x2a810a14ae38284129f0a5c651c2962fd80a4c755c28f425e0a2509782872fd80a18ad3c28003aae00e7e53e029b0518)) (_E (_v 1) 0 (_V 13 0x2d230a145bb42840a9c0a5c9f3c29f27cf0a4c755c28b4fa40a253e9028745930a00d7382a03aae0a79538029b0618) (_E (_v 9) 12 (_V 12 0x10505040217031f03130610050a30080a210420031c101b) (_V 13 0x2d230a1532ec2840a9c0a5c9f3c29f27cf0a4cd7382911d570a2d3e902894fa40a1d164c2803aae0a85538029b0618)))))) (_V 12 0xaa042852b8e0a104a7c2972fd80a4c651c2821d570a42a168288425e0a1cbf6028644960a7253e029b0518)) (_V 4 0x119010c081b041a)) (_E (_v 0) 0 (_E (_v 9) 10 (_V 9 0x704011505130610090a30080506121c051b) (_E (_v 3) 22 (_E (_v 12) 1 (_V 10 0x3030115040e050d010b801e051d021c051b141a) (_V 10 0x2050113020f010d01060801401e051d061b041a)) (_J 22 (_E (_v 12) 1 (_V 12 0x238a0a5a20540e142910f650a382cac28b0d460a2435182871f820a0007b28039e0d470a74595829c0118) (_E (_v 2) 0 (_V 12 0xd470a14b85818d42940e2c0a4c073828f1a8c0a246a302870e2c0a185928280116c0a7ce70029e0218) (_E (_v 10) 21 (_V 13 0x2a810a14ae3828419470a58bf602931d570a3c4a7c28c425e0a2509782872fd80a18ad3c2804a7c0a800eab8039e0518) (_E (_v 12) 2 (_V 13 0x171a0a10177c295270f0a5012b829343340a38d47028d35180a24d46028704ae0a1910f82800866800e8751c02a00418) (_V 12 0xd470a1445b02842e1606350a5038b029301ce0a3c6a302891a8c0a1c38b0286164a0a00e7002a10218))))) (_E (_v 1) 0 (_E (_v 12) 1 (_V 13 0x2a80a580aa0292073d0a444a5428e0ff30a2c35182890d460a1c88a82800252a00e807f4829f0d470a747f9829c0118) (_V 12 0x9f5428527da0a10dbb829e06350a54dbb8293056a0a3d3e902894fa40a1cd9d0280ad400a812c1829f0618)) (_E (_v 12) 1 (_V 13 0x8b60a1007102960e2b0a50071029210cd0a38351c28d0d460a24351828713ff0a000866803a0119d0a7cd47029a0118) (_V 12 0xd470a1445b02840e2c0a7818d42940e2c0a4cb808073828f1a8c0a246a3028716780a00e7002a00218)))))) (_E (_v 12) 1 (_V 12 0x6f20a1388542e1429410cd0a38351c28d0d460a24351828707050a0408668039c123b0a6cd47029a0118) (_V 12 0xd470a1445b028406350a5038b02932e0201ce0a3c6a302891a8c0a1c38b028639c00a7059e029b0218))))) 25 ⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr2,rr3⟩⟩,⟨⟨rr4,rr7⟩,⟨rr10,rr11⟩⟩⟩,⟨⟨⟨rr12.1,rr12.2⟩,⟨rr13.1,rr13.2⟩⟩,⟨⟨rr14.1,rr14.2⟩,⟨rr15.1,⟨rr15.2,rr19⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr20,rr21.1⟩,⟨rr21.2,rr22⟩⟩,⟨⟨rr23,rr24⟩,⟨rr28,bad⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

def T75L183 : ueU  :=  ⟨2501,2504,-4999,-482,-2499,6332,-9999,2500,7019⟩
theorem T75gL183 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=5) : T75L183.Good72 0 j l  :=  by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩ := u4V ft lj
 have pd:32∣(2:ℤ)^l := show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l := dvd_trans (by decide : (2:ℤ)∣32) pd
 have gd:256∣g := (mul_dvd_mul_left 8 pd).trans gg
 have td := pd.trans tt
 have ds := pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g := fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0)  :=  (ng hn).1
 have lh:(2:ℤ)^l=32 := by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0)  :=  (ng hn).2
 have cs := ft.cases
 have an := ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩ := ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L183,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd := node g0
  have sh := sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:32 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 32 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 32*((k-r+w)/32) ∧ 32*((k-r+w)/32) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*32*(g/256) ∧ 8*32*(g/256) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 32*(((2:ℤ)^l*D)/32) ∧ 32*(((2:ℤ)^l*D)/32) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:g ≤ 0 ∧ 0 ≤ g := by clear * - g0 ii iv vn eu en;omega
  have rr20:w ≤ r+i := by clear * - wi ii iv vn eu en;omega
  have rr21:0 ≤ w ∨ -w ≤ k := by clear * - zero ii iv vn eu en;omega
  have rr22:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0 := by clear * - z3 ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k := by clear * - z3 ii iv vn eu en;omega
  have rr24:i+v ≤ 0 ∨ e ≤ 0 := by clear * - nd ii iv vn eu en;omega
  have rr25:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w ∨ k ≤ 1 := by clear * - sh ii iv vn eu en;omega
  have rr26:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D) := by clear * - zl ii iv vn eu en;omega
  have rr27:g-((2:ℤ)^l*D) ≤ 32*((g-(2:ℤ)^l*D)/32) ∧ 32*((g-(2:ℤ)^l*D)/32) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr28:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr30:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-32 ≤ 2*32*((k-r+w-32)/64) ∧ 2*32*((k-r+w-32)/64) ≤ k-r+w-32 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6332)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*0 ≤ 0 := by clear * - hn g0;omega
  exact _go 120 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (v))) (_B 3 (_L (e)) (_B 4 (_L (r)) (_L (k))))) (_B 8 (_B 6 (_L (w)) (_B 7 (_L (((2:ℤ)^l))) (_L (((2:ℤ)^l*D))))) (_B 9 (_L ((r-e)/2)) (_B 10 (_L (g)) (_L ((k-r+w-32)/64)))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_a (_v 0) (_v 1)) (_n 1))))) (_B 5 (_B 4 (_L (_le (_v 2) (_n 1))) (_L (_le (_n 0) (_v 3)))) (_B 6 (_L (_le (_n 0) (_a (_v 4) (_v 0)))) (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 4)) (_v 5))))))) (_B 11 (_B 9 (_B 8 (_L (_le (_g (_v 6)) (_v 7))) (_L (_le (_n 32) (_v 6)))) (_B 10 (_L (_le (_v 6) (_n 32))) (_L (_le (_s (_v 3) (_v 2)) (_m 2 (_v 8)))))) (_B 13 (_B 12 (_L (_le (_m 2 (_v 8)) (_s (_v 3) (_v 2)))) (_L (_al (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_g (_v 6))) (_al (_le (_v 6) (_a (_s (_v 4) (_v 3)) (_v 5))) (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 0)) (_le (_n 0) (_a (_s (_v 4) (_v 3)) (_v 5)))))))) (_B 14 (_L (_al (_le (_n 0) (_v 7)) (_al (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_m (-3) (_v 6))) (_al (_le (_m 3 (_v 6)) (_a (_s (_v 4) (_v 3)) (_v 5))) (_al (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_v 6)) (_le (_v 6) (_a (_s (_v 4) (_v 3)) (_v 5)))) (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_g (_v 6))) (_le (_g (_v 6)) (_a (_s (_v 4) (_v 3)) (_v 5))))))))) (_L (_le (_v 9) (_n 0))))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L (_le (_n 0) (_v 9))) (_L (_le (_v 5) (_a (_v 3) (_v 0))))) (_B 18 (_L (_al (_le (_n 0) (_v 5)) (_le (_g (_v 5)) (_v 4)))) (_L (_al (_le (_v 1) (_n 0)) (_bo (_le (_n 2) (_v 3)) (_le (_v 5) (_n 0))))))) (_B 21 (_B 20 (_L (_al (_le (_v 1) (_n 0)) (_al (_le (_n 0) (_v 5)) (_le (_s (_n 1) (_v 5)) (_v 4))))) (_L (_al (_le (_a (_v 0) (_v 1)) (_n 0)) (_le (_v 2) (_n 0))))) (_B 22 (_L (_al (_le (_v 3) (_n 0)) (_al (_le (_n 2) (_v 3)) (_al (_le (_v 5) (_n 0)) (_al (_le (_n 2) (_v 5)) (_le (_v 4) (_n 1))))))) (_L (_al (_le (_s (_s (_v 3) (_v 4)) (_v 5)) (_v 7)) (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_v 7))))))) (_B 27 (_B 25 (_B 24 (_L (_al (_le (_n 0) (_v 7)) (_bo (_le (_s (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 32)) (_m 64 (_v 10))) (_le (_m 64 (_v 10)) (_s (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 32)))))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2501 (_v 4))) (_m 2504 (_v 3))) (_m (-4999) (_v 2))) (_m (-482) (_v 5))) (_m (-2499) (_v 9))) (_m 6332 (_v 0))) (_m (-9999) (_v 1))) (_m 2500 (_v 7))) (_m 7019 (_n 0))) (_n 0)))) (_B 26 (_L _0) (_L _0))) (_B 29 (_B 28 (_L _0) (_L _0)) (_B 30 (_L _0) (_L _0)))))) (_J 23 (_J 17 (_J 20 (_E (_v 8) (-1) (_V 4 0x1040103010a0219) (_J 12 (_V 10 0xb0f828609450a15868c28330d40a5c494c29453bc0a44c33c28e30e80a30c3a02880518) (_J 12 (_V 10 0x1f9828413870a0c2710297270f0a502e9c29009c30a38271428c09c50a20d0902800118) (_E (_v 2) 0 (_V 9 0x91d0a18054c28409c40a5c0a6c2940fb00a44270c28e08750a304e1c29b0118) (_E (_v 4) 0 (_V 8 0x1060314011a010b0701031c011b0219) (_V 10 0x2e8428309c40a5c9c3c29409c30a38078828c07e60a2cff2c2800ba70a703f302990118)))))) (_J 18 (_V 9 0x9c50a184e4028413880a5c9c38294270a0a48180429113860a3850a42800218) (_V 9 0x9c50a184e20297270e0a504e4029206010a449c2828213860a38eccc2800218))) (_J 20 (_E (_v 8) (-1) (_V 4 0x1040103010a0219) (_J 12 (_V 10 0x2e9c2863a950a0c753029746910a508d642911d490a38756028c1d580a21b7402800318) (_J 12 (_V 10 0x1f9828413870a0c2710297270f0a502e9c29009c30a38271428c09c50a20d0902800118) (_E (_v 2) 0 (_V 9 0xba70a1875602841d4c0a5d1a4429406010a44752428e6dd00a00ea5429b0318) (_E (_v 4) 0 (_V 8 0x1060314011a010b0701031c011b0219) (_V 10 0x2e8428309c40a5c9c3c29409c30a38078828c07e60a2cff2c2800ba70a703f302990118)))))) (_J 18 (_V 9 0xba70a1875602841d4c0a5cea5429446910a4818042911d490a389cfc2800318) (_J 12 (_V 10 0x2e9c2861d4c0a5cea5429423590a451a442821d490a38756028c1d580a21b7402800318) (_J 12 (_V 10 0x271029713870a502e9c299138d0a489c3c28209c30a38271428c09c50a20ff2c2800118) (_V 9 0xba70a1875302973a950a508d6429246910a08752428e06010a69b7402800318)))))) (_J 17 (_J 22 (_J 20 (_E (_v 8) (-1) (_V 4 0x1040103010a021a) (_J 12 (_V 10 0xb0f828609450a15868c28330d40a58494c29453bc0a44c33c28e61bc0a3186f02880518) (_J 12 (_J 21 (_V 11 0x9c40a582e84295270f0a502e9c29009c30a3804304e1c28b010834240a009c3829a0118) (_J 21 (_E (_v 8) 0 (_V 4 0x1030115010a021b) (_V 11 0xba10a0c2710296270f0a502e9c29009c30a3804301f9828b010834240a003f3029b0118)) (_J 21 (_V 11 0x27102960ba10a549c3c294061009c30a3804304e1c28b01083fc50a009c3829a0118) (_J 21 (_E (_v 8) 0 (_V 7 0x103011501140110010a0101021b) (_V 11 0xba10a0c2710296270f0a502e9c29009c30a3804301f9828b010834240a003f3029b0118)) (_V 6 0x11501140110010c01080101))))) (_E (_v 2) 0 (_V 9 0x91d0a18054c28409c40a580a6c2940fb00a44270c28e12390a304e1c29c0118) (_E (_v 4) 0 (_V 8 0x1060314011b010b0701031d011c021a) (_V 10 0x2e8428309c40a589c3c29409c30a382e9828c07e60a2cff2c2800ba70a743f3029a0118)))))) (_J 12 (_V 10 0xb0f828609450a14c35029661a30a514ef029112530a08c33c28e61bc0a3186f02880518) (_J 12 (_J 18 (_V 10 0x1f9828409c40a584e1c294270f0a482e9c29009c30a380430042034542800118) (_V 10 0x271029613870a502e9c29a138d0a489c3c28209c30a3804300420ff2c2800118)) (_J 18 (_V 9 0x4183f3428413880a589c382944e1a0a485d2c29013860a3868a82800218) (_V 9 0x91d0a18271029613870a50054c2920fb00a440a6c28209c30a3848e428c0118))))) (_J 20 (_E (_v 8) (-1) (_V 4 0x1040103010a021a) (_J 12 (_E (_v 2) 0 (_V 10 0xb0f828609450a14c35029612530a514ef029130cf0a3850305021868c29b0518) (_E (_v 8) 15 (_V 9 0x105010301140111010c010a01080101021c) (_J 13 (_V 11 0x91d0a1848d0283029b0a503ec029109c30a38271028d08750a30054c28b08750a200a9829c0118) (_J 13 (_V 10 0xb0f828609450a15868c28312530a514ef029130cf0a38c3a028d61e40a20c3502870518) (_J 13 (_V 3 0x10d010c0408) (_J 13 (_V 3 0x11d010c0208) (_E (_v 4) 0 (_V 9 0x1060314011d010b01090701031e021c011b) (_V 10 0x4e0c28309c40a589c3c29407e20a44270c28e040b3fcb0a004e2429e081c0118)))))))) (_J 12 (_V 10 0x4e1c28309c40a589c3c29407e60a444e3429009c30a384e2428c13890a20b0f82800118) (_E (_v 2) 0 (_V 9 0x91d0a18054c28409c40a580a6c2940fb00a44270c28e014f0a6c4e1c29c0118) (_E (_v 4) 0 (_V 8 0x1060314011b010b0701031d011c021a) (_V 10 0x4e0c28309c40a589c3c29407e20a44270c28e040b3fcb0a004e2429d081a0118)))))) (_J 12 (_E (_v 0) 0 (_V 10 0x270f0a1858149c402964e1c0a511a9c291270c0a3840304020494c29a0418) (_V 10 0x4e3428509c40a584e1c29407e60a449c3c28209c30a3810301020b0f829a0118)) (_J 12 (_V 10 0x1f9828409c40a584e1c2940ba70a409c3c28209c30a384e2428c13890a20d0902800118) (_J 18 (_V 9 0x18bc0a1824bc2841d4c0a58ea54294123d0a489cfc2911d490a38248c29a0318) (_V 9 0x91d0a18271029613870a50054c2920fb00a440a6c28209c30a38053c29a0118)))))) (_J 22 (_J 20 (_E (_v 8) (-1) (_V 4 0x1040103010a021a) (_J 12 (_V 10 0x2e9c2863a950a0c753029646910a508d642911d490a38ea9028c3aa40a21b7402800318) (_J 12 (_J 21 (_V 11 0x9c40a582e84295270f0a502e9c29009c30a3804304e1c28b010834240a009c3829a0118) (_J 21 (_E (_v 8) 0 (_V 4 0x1030115010a021b) (_V 11 0xba10a0c2710296270f0a502e9c29009c30a3804301f9828b010834240a003f3029b0118)) (_J 21 (_V 11 0x27102960ba10a549c3c294061009c30a3804304e1c28b01083fc50a009c3829a0118) (_J 21 (_E (_v 8) 0 (_V 7 0x103011501140110010a0101021b) (_V 11 0xba10a0c2710296270f0a502e9c29009c30a3804301f9828b010834240a003f3029b0118)) (_V 6 0x11501140110010c01080101))))) (_E (_v 2) 0 (_V 9 0xba70a188d642841d4c0a591a442941d490a385d2c28c6dd00a00ea5429c0318) (_E (_v 4) 0 (_V 8 0x1060314011b010b0701031d011c021a) (_V 10 0x2e8428309c40a589c3c29409c30a382e9828c07e60a2cff2c2800ba70a743f3029a0118)))))) (_J 12 (_V 10 0x2e9c2861d4c0a58ea5429423590a451a442821d490a38ea9028c3aa40a21b7402800318) (_J 12 (_J 18 (_V 10 0x1f9828409c40a584e1c294270f0a482e9c29009c30a380430042034542800118) (_V 10 0x271029613870a502e9c29a138d0a489c3c28209c30a3804300420ff2c2800118)) (_J 18 (_V 9 0x4183f3428413880a589c382944e1a0a485d2c29013860a3868a82800218) (_V 9 0xba70a1875302963a950a508d6429246910a08752428e174b0a31b7402800318))))) (_J 20 (_E (_v 8) (-1) (_V 4 0x1040103010a021a) (_J 12 (_E (_v 2) 0 (_V 10 0x2e9c2861d4c0a591a4429423590a44752428e0c0c0c086dd00a00ea5429b0318) (_E (_v 8) 15 (_V 6 0x1030111010c010a0108021c) (_J 13 (_V 10 0x2e9c2861d3d0a0d1a4429406010a44752428e1d4c0a34756028b6dd00a00eac029c0318) (_J 13 (_V 10 0x2e9c2863a950a0d1a4429423590a44752428e1d580a34eaf02881d4c0a1db7402800318) (_J 13 (_V 3 0x10d010c0408) (_J 13 (_V 3 0x11d010c0208) (_E (_v 4) 0 (_V 9 0x1060314011d010b01090701031e021c011b) (_V 11 0xba10a0c0788296270f0a50270c28e07e60a2c1f8828907e20a1cff2c2800ba70a783f3029c0118)))))))) (_J 12 (_V 10 0x1f9828413870a0c2710296270f0a502e9c29009c30a384e2428c13890a20d0902800118) (_E (_v 2) 0 (_V 9 0x2e9c2860c041d4c0a591a44294234d0a44752428e6dd00a00ea5429c0318) (_E (_v 4) 0 (_V 8 0x1060314011b010b0701031d011c021a) (_V 10 0x2e8428309c40a589c3c29409c30a381f8829b07e60a2cff2c2800ba70a743f3029a0118)))))) (_J 18 (_V 9 0x2e9c2860c041d4c0a58ea5429446910a488d342911d490a389cfc2800318) (_J 12 (_E (_v 0) 0 (_J 19 (_V 10 0x2e9c2861d4c0a58ea5429446910a4c8d642911d490a38303030209cfc2800318) (_J 19 (_V 10 0x270f0a189c402964e1c0a511a442931611270c0a384030402048f429b0418) (_E (_v 1) 0 (_V 10 0x271029613870a504e342930ba70a68270c28e040c040818bc0a009c3c29c0118) (_E (_v 8) 16 (_V 6 0x1140113010c010a0108021d) (_J 13 (_V 10 0x2e9c2861d3d0a50180429346910a08752428e1d4c0a34756028b6dd00a00eac029d0318) (_J 13 (_V 10 0x2e9c2863a950a508d6429346910a08752428e1d580a34eaf02881d4c0a1db7402800318) (_J 13 (_V 3 0x10d010c0408) (_J 13 (_V 3 0x11e010c0208) (_V 11 0xba70a185cf029446910a08752428e06010a788d6428b234d0a2475302876dd00a011ac829d0318))))))))) (_V 10 0x271029613870a502e9c29a138d0a449c3c28209c30a3810301020ff2c29b0118)) (_J 12 (_V 10 0x271029613870a502e9c29a138d0a489c3c28209c30a384e2428c13890a20ff2c2800118) (_V 9 0xba70a1875302963a950a508d6429246910a08752428e234d0a6db7402800318)))))))) 25 ⟨⟨⟨⟨rr0,⟨rr1,rr2⟩⟩,⟨⟨rr4,rr5⟩,⟨rr6,rr7⟩⟩⟩,⟨⟨⟨rr11,rr12.1⟩,⟨rr12.2,rr13.1⟩⟩,⟨⟨rr13.2,rr17⟩,⟨rr18,rr19.1⟩⟩⟩⟩,⟨⟨⟨⟨rr19.2,rr20⟩,⟨rr21,rr22⟩⟩,⟨⟨rr23,rr24⟩,⟨rr25,rr26⟩⟩⟩,⟨⟨⟨rr30,bad⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g := by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:32 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 32 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 32*((k-r+w)/32) ∧ 32*((k-r+w)/32) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*32*(g/256) ∧ 8*32*(g/256) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 32*(((2:ℤ)^l*D)/32) ∧ 32*(((2:ℤ)^l*D)/32) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:g ≤ r := by clear * - gr ii iv vn eu en;omega
  have rr22:2*g ≤ w+r ∨ 2*g-i ≤ r := by clear * - far ii iv vn eu en;omega
  have rr23:5*g ≤ 4*r ∨ 2*g ≤ w+r := by clear * - fd ii iv vn eu en;omega
  have rr24:w ≤ r+i ∨ w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wf ii iv vn eu en;omega
  have rr25:w ≤ 2*r+i := by clear * - wc ii iv vn eu en;omega
  have rr26:g-((2:ℤ)^l*D) ≤ 32*((g-(2:ℤ)^l*D)/32) ∧ 32*((g-(2:ℤ)^l*D)/32) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr27:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-32 ≤ 2*32*((k-r+w-32)/64) ∧ 2*32*((k-r+w-32)/64) ≤ k-r+w-32 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6332)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e ≤ 0 := by clear * - hn;omega
  obtain rr23|rr23 := rr23
  ·linarith only[bad,rr0,rr11,rr12,rr19,rr2,rr20,rr23,rr6,rr7]
  ·linarith only[bad,rr0,rr11,rr12,rr19,rr2,rr20,rr21,rr23,rr7]
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:32 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 32 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 32*((k-r+w)/32) ∧ 32*((k-r+w)/32) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*32*(g/256) ∧ 8*32*(g/256) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 32*(((2:ℤ)^l*D)/32) ∧ 32*(((2:ℤ)^l*D)/32) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:k ≤ r-w ∧ r-w ≤ k := by clear * - kn ii iv vn eu en;omega
  have rr22:g-((2:ℤ)^l*D) ≤ r+i := by clear * - lg ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 2 ≤ r := by clear * - vr ii iv vn eu en;omega
  have rr24:g-((2:ℤ)^l*D) ≤ 32*((g-(2:ℤ)^l*D)/32) ∧ 32*((g-(2:ℤ)^l*D)/32) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr25:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr26:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-32 ≤ 2*32*((k-r+w-32)/64) ∧ 2*32*((k-r+w-32)/64) ≤ k-r+w-32 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6332)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (v))) (_B 3 (_L (e)) (_B 4 (_L (r)) (_L (k))))) (_B 8 (_B 6 (_L (w)) (_B 7 (_L (((2:ℤ)^l))) (_L ((r-e)/2)))) (_B 9 (_L (g)) (_B 10 (_L (((2:ℤ)^l*D))) (_L ((g-((2:ℤ)^l*D))/32)))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_a (_v 0) (_v 1)) (_n 1)))) (_B 3 (_L (_le (_v 2) (_n 1))) (_B 4 (_L (_le (_n 0) (_v 3))) (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 4)) (_v 5))))))) (_B 8 (_B 6 (_L (_le (_n 32) (_v 6))) (_B 7 (_L (_le (_v 6) (_n 32))) (_L (_le (_s (_v 3) (_v 2)) (_m 2 (_v 7)))))) (_B 9 (_L (_le (_m 2 (_v 7)) (_s (_v 3) (_v 2)))) (_B 10 (_L (_le (_m 8 (_v 6)) (_v 8))) (_L (_le (_v 1) (_v 2))))))) (_B 17 (_B 14 (_B 12 (_L (_le (_v 4) (_s (_v 3) (_v 5)))) (_B 13 (_L (_le (_s (_v 3) (_v 5)) (_v 4))) (_L (_le (_s (_v 8) (_v 9)) (_a (_v 3) (_v 0)))))) (_B 15 (_L (_al (_le (_v 1) (_n 0)) (_le (_n 2) (_v 3)))) (_B 16 (_L (_le (_s (_v 8) (_v 9)) (_m 32 (_v 10)))) (_L (_le (_m 32 (_v 10)) (_s (_v 8) (_v 9))))))) (_B 20 (_B 18 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2501 (_v 4))) (_m 2504 (_v 3))) (_m (-4999) (_v 2))) (_m (-482) (_v 5))) (_m (-2499) (_v 8))) (_m 6332 (_v 0))) (_m (-9999) (_v 1))) (_m 2500 (_v 9))) (_m 7019 (_v 2))) (_n 0))) (_B 19 (_L _0) (_L _0))) (_B 21 (_L _0) (_B 22 (_L _0) (_L _0)))))) (_J 14 (_V 10 0x2e9c284060d0a0cbb9428e1d4c0a34180428c17ac0a280c24601427cc2800311) (_E (_v 0) 0 (_E (_v 1) 0 (_V 10 0x2e9c284060d0a38753028d06010a305eb028a0309180509f30a00bb942930311) (_E (_v 7) 0 (_V 4 0x102010e01070214) (_E (_v 4) 2 (_V 8 0x104010c010a01080315021405130312) (_E (_v 10) 0 (_V 12 0x271028f01e20a2c3f2828a17450a0404241f98288080530010a0004e2003960ba70a543f302940111) (_V 11 0xba70a10bb94282060d0a408d6428d06010a311a4428a0309180503e60a0306802960311))))) (_V 10 0x2e9c284060d0a38753028d06010a305eb028a2ee50a040c246014e3602920311))) 18 ⟨⟨⟨⟨rr0,rr2⟩,⟨rr4,⟨rr5,rr7⟩⟩⟩,⟨⟨rr12.1,⟨rr12.2,rr13.1⟩⟩,⟨rr13.2,⟨rr19,rr20⟩⟩⟩⟩,⟨⟨⟨rr21.1,⟨rr21.2,rr22⟩⟩,⟨rr23,⟨rr24.1,rr24.2⟩⟩⟩,⟨⟨bad,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:32 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 32 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 32*((k-r+w)/32) ∧ 32*((k-r+w)/32) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*32*(g/256) ∧ 8*32*(g/256) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 32*(((2:ℤ)^l*D)/32) ∧ 32*(((2:ℤ)^l*D)/32) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wm ii iv vn eu en;omega
  have rr22:w ≤ 2*r+i-4*v := by clear * - wv ii iv vn eu en;omega
  have rr23:5*w ≤ 4*g+4*r-2*e+5*i+2 := by clear * - wp ii iv vn eu en;omega
  have rr24:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a := by clear * - va ii iv vn eu en;omega
  have rr25:g-((2:ℤ)^l*D) ≤ 32*((g-(2:ℤ)^l*D)/32) ∧ 32*((g-(2:ℤ)^l*D)/32) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr26:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-32 ≤ 2*32*((k-r+w-32)/64) ∧ 2*32*((k-r+w-32)/64) ≤ k-r+w-32 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6332)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 7 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (v)) (_L (e)))) (_B 5 (_B 4 (_L (k)) (_L (w))) (_B 6 (_L (a)) (_L (((2:ℤ)^l)))))) (_B 10 (_B 8 (_L (((2:ℤ)^l*D))) (_B 9 (_L (r)) (_L ((r-e)/2)))) (_B 12 (_B 11 (_L ((k-r+w)/32)) (_L (g))) (_B 13 (_L (g/256)) (_L ((k-r+w-32)/64)))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_v 1)))) (_B 3 (_L (_le (_a (_v 0) (_v 1)) (_n 1))) (_L (_le (_n 0) (_v 2))))) (_B 6 (_B 5 (_L (_le (_v 2) (_n 1))) (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 3)) (_v 4))))) (_B 7 (_L (_le (_n 0) (_v 5))) (_L (_le (_g (_v 6)) (_v 7)))))) (_B 12 (_B 10 (_B 9 (_L (_le (_n 32) (_v 6))) (_L (_le (_v 6) (_n 32)))) (_B 11 (_L (_le (_s (_v 8) (_v 2)) (_m 2 (_v 9)))) (_L (_le (_m 2 (_v 9)) (_s (_v 8) (_v 2)))))) (_B 14 (_B 13 (_L (_le (_a (_s (_v 3) (_v 8)) (_v 4)) (_m 32 (_v 10)))) (_L (_le (_m 32 (_v 10)) (_a (_s (_v 3) (_v 8)) (_v 4))))) (_B 15 (_L (_le (_v 11) (_m 256 (_v 12)))) (_L (_le (_m 256 (_v 12)) (_v 11))))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L (_le (_m 8 (_v 6)) (_v 11))) (_L (_le (_v 1) (_v 2)))) (_B 19 (_L (_le (_v 4) (_s (_a (_m 2 (_v 11)) (_v 5)) (_v 8)))) (_L (_le (_s (_a (_m 2 (_v 11)) (_v 5)) (_v 8)) (_v 4))))) (_B 22 (_B 21 (_L (_le (_v 4) (_s (_a (_m 2 (_v 8)) (_v 0)) (_m 4 (_v 1))))) (_L (_le (_m 5 (_v 4)) (_a (_a (_s (_a (_m 4 (_v 11)) (_m 4 (_v 8))) (_m 2 (_v 2))) (_m 5 (_v 0))) (_n 2))))) (_B 23 (_L (_al (_le (_v 1) (_n 0)) (_bo (_le (_v 5) (_n 1)) (_le (_n 1) (_v 5))))) (_L (_al (_le (_n 0) (_v 7)) (_bo (_le (_s (_a (_s (_v 3) (_v 8)) (_v 4)) (_n 32)) (_m 64 (_v 13))) (_le (_m 64 (_v 13)) (_s (_a (_s (_v 3) (_v 8)) (_v 4)) (_n 32))))))))) (_B 28 (_B 26 (_B 25 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2501 (_v 3))) (_m 2504 (_v 8))) (_m (-4999) (_v 2))) (_m (-482) (_v 4))) (_m (-2499) (_v 11))) (_m 6332 (_v 0))) (_m (-9999) (_v 1))) (_m 2500 (_v 7))) (_m 7019 (_v 2))) (_n 0))) (_L _0)) (_B 27 (_L _0) (_L _0))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0))))))) (_J 23 (_V 11 0x9c50a144e2029704850a502a182930fc80a4414b828201860a4030c02880a860a1853482800218) (_E (_v 10) 10 (_E (_v 13) 4 (_V 12 0x7cd02850d8f0a5c8d6429327740a447c1c28215e30a41f91028830d40a1c8d642863d170a000d8f0039b0518) (_V 4 0x119010c401b201a)) (_E (_v 9) 85 (_E (_v 0) 0 (_E (_v 2) 0 (_V 10 0x11401130210030a100801060401031d011c061b) (_E (_v 9) 84 (_V 9 0x704011505130610090a30080506121e051c) (_E (_v 3) 181 (_E (_v 12) 1 (_V 10 0x45410381434042c10002a0051f021e031d051ca01a) (_V 9 0x1c100454144c183c2428141818002a0051c121b)) (_J 22 (_E (_v 12) 1 (_V 12 0x30d2c29601e20a54e15c28e29600a2cc35028930d40a1dc9082803857000e80c36429f52c00a79526029d0518) (_V 9 0x1c100454144c183c2428141818002a0051c121b)) (_V 9 0x7040520011505130610090a3008051c121b))))) (_E (_v 2) 0 (_V 10 0x114011301020210030a100801060501031d061b) (_E (_v 12) 1 (_V 13 0xba70a50270c28e09c50a340f0428a09c40a242710287078d0a04270c0039e04230a74345429c07820a6c04e28039a0118) (_V 10 0x1c100454144c1408183c242814181404180029e121b)))) (_J 22 (_E (_v 0) 0 (_E (_v 3) 181 (_E (_v 12) 1 (_V 10 0xc0c045410381434042c100029e051d051c021ba01a) (_V 12 0x2ea828507e40a0c272029309cd0a3c271028909c40a1c272028607990a0427340039e0d8f0a74290829c0118)) (_E (_v 12) 1 (_V 12 0x1bacc29601e20a55526029138570a38a58028b30d40a24c35028772420a00e15c0039e30d90a754b0029b0518) (_V 12 0x2714285052e0a5812142940a860a4c3f2029101860a3c4e2028913880a1c2a182860fa40a0006180039e0218))) (_E (_v 12) 1 (_V 13 0x51640a582e9c29571e70a457dac28e30d90a34cc9428b30d40a24c3502875f6b000e7505a429c664a0a6c186c8039a0518) (_V 12 0x2714285052e0a5812142940a860a4c3f2029101860a3c4e2028913880a1c2a182860186000e743e9029c0218))) (_E (_v 12) 1 (_V 14 0x9030ba70a582e9c292270f0a44844428e09c50a347cd028b09c40a24271028718bc0a0084440039d3e680a6c04e28039a0118) (_V 12 0x27142850a860a7012142940a860a4c3f20291052e0a08061828f13880a244e2028714d20a0006180039d0218)))))) 25 ⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr2,rr3⟩⟩,⟨⟨rr4,rr7⟩,⟨rr10,rr11⟩⟩⟩,⟨⟨⟨rr12.1,rr12.2⟩,⟨rr13.1,rr13.2⟩⟩,⟨⟨rr14.1,rr14.2⟩,⟨rr15.1,rr15.2⟩⟩⟩⟩,⟨⟨⟨⟨rr19,rr20⟩,⟨rr21.1,rr21.2⟩⟩,⟨⟨rr22,rr23⟩,⟨rr24,rr28⟩⟩⟩,⟨⟨⟨bad,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

def T75L192 : ueU  :=  ⟨2501,2504,-4999,-482,-2499,6551,-9999,2500,7019⟩
theorem T75gL192 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=5) : T75L192.Good72 0 j l  :=  by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩ := u4V ft lj
 have pd:32∣(2:ℤ)^l := show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l := dvd_trans (by decide : (2:ℤ)∣32) pd
 have gd:256∣g := (mul_dvd_mul_left 8 pd).trans gg
 have td := pd.trans tt
 have ds := pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g := fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0)  :=  (ng hn).1
 have lh:(2:ℤ)^l=32 := by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0)  :=  (ng hn).2
 have cs := ft.cases
 have an := ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩ := ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L192,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd := node g0
  have sh := sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:32 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 32 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 32*((k-r+w)/32) ∧ 32*((k-r+w)/32) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*32*(g/256) ∧ 8*32*(g/256) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 32*(((2:ℤ)^l*D)/32) ∧ 32*(((2:ℤ)^l*D)/32) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:g ≤ 0 ∧ 0 ≤ g := by clear * - g0 ii iv vn eu en;omega
  have rr20:w ≤ r+i := by clear * - wi ii iv vn eu en;omega
  have rr21:0 ≤ w ∨ -w ≤ k := by clear * - zero ii iv vn eu en;omega
  have rr22:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0 := by clear * - z3 ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k := by clear * - z3 ii iv vn eu en;omega
  have rr24:i+v ≤ 0 ∨ e ≤ 0 := by clear * - nd ii iv vn eu en;omega
  have rr25:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w ∨ k ≤ 1 := by clear * - sh ii iv vn eu en;omega
  have rr26:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D) := by clear * - zl ii iv vn eu en;omega
  have rr27:g-((2:ℤ)^l*D) ≤ 32*((g-(2:ℤ)^l*D)/32) ∧ 32*((g-(2:ℤ)^l*D)/32) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr28:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr30:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-32 ≤ 2*32*((k-r+w-32)/64) ∧ 2*32*((k-r+w-32)/64) ≤ k-r+w-32 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*0 ≤ 0 := by clear * - hn g0;omega
  exact _go 120 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (v))) (_B 3 (_L (e)) (_B 4 (_L (r)) (_L (k))))) (_B 8 (_B 6 (_L (w)) (_B 7 (_L (((2:ℤ)^l))) (_L (((2:ℤ)^l*D))))) (_B 9 (_L ((r-e)/2)) (_B 10 (_L (g)) (_L ((k-r+w-32)/64)))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_a (_v 0) (_v 1)) (_n 1))))) (_B 5 (_B 4 (_L (_le (_v 2) (_n 1))) (_L (_le (_n 0) (_v 3)))) (_B 6 (_L (_le (_n 0) (_a (_v 4) (_v 0)))) (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 4)) (_v 5))))))) (_B 11 (_B 9 (_B 8 (_L (_le (_g (_v 6)) (_v 7))) (_L (_le (_n 32) (_v 6)))) (_B 10 (_L (_le (_v 6) (_n 32))) (_L (_le (_s (_v 3) (_v 2)) (_m 2 (_v 8)))))) (_B 13 (_B 12 (_L (_le (_m 2 (_v 8)) (_s (_v 3) (_v 2)))) (_L (_al (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_g (_v 6))) (_al (_le (_v 6) (_a (_s (_v 4) (_v 3)) (_v 5))) (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 0)) (_le (_n 0) (_a (_s (_v 4) (_v 3)) (_v 5)))))))) (_B 14 (_L (_al (_le (_n 0) (_v 7)) (_al (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_m (-3) (_v 6))) (_al (_le (_m 3 (_v 6)) (_a (_s (_v 4) (_v 3)) (_v 5))) (_al (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_v 6)) (_le (_v 6) (_a (_s (_v 4) (_v 3)) (_v 5)))) (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_g (_v 6))) (_le (_g (_v 6)) (_a (_s (_v 4) (_v 3)) (_v 5))))))))) (_L (_le (_v 9) (_n 0))))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L (_le (_n 0) (_v 9))) (_L (_le (_v 5) (_a (_v 3) (_v 0))))) (_B 18 (_L (_al (_le (_n 0) (_v 5)) (_le (_g (_v 5)) (_v 4)))) (_L (_al (_le (_v 1) (_n 0)) (_bo (_le (_n 2) (_v 3)) (_le (_v 5) (_n 0))))))) (_B 21 (_B 20 (_L (_al (_le (_v 1) (_n 0)) (_al (_le (_n 0) (_v 5)) (_le (_s (_n 1) (_v 5)) (_v 4))))) (_L (_al (_le (_a (_v 0) (_v 1)) (_n 0)) (_le (_v 2) (_n 0))))) (_B 22 (_L (_al (_le (_v 3) (_n 0)) (_al (_le (_n 2) (_v 3)) (_al (_le (_v 5) (_n 0)) (_al (_le (_n 2) (_v 5)) (_le (_v 4) (_n 1))))))) (_L (_al (_le (_s (_s (_v 3) (_v 4)) (_v 5)) (_v 7)) (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_v 7))))))) (_B 27 (_B 25 (_B 24 (_L (_al (_le (_n 0) (_v 7)) (_bo (_le (_s (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 32)) (_m 64 (_v 10))) (_le (_m 64 (_v 10)) (_s (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 32)))))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2501 (_v 4))) (_m 2504 (_v 3))) (_m (-4999) (_v 2))) (_m (-482) (_v 5))) (_m (-2499) (_v 9))) (_m 6551 (_v 0))) (_m (-9999) (_v 1))) (_m 2500 (_v 7))) (_m 7019 (_n 0))) (_n 0)))) (_B 26 (_L _0) (_L _0))) (_B 29 (_B 28 (_L _0) (_L _0)) (_B 30 (_L _0) (_L _0)))))) (_J 23 (_J 12 (_V 10 0x2e9c28507e60a104e1c28309c40a5c9c3c28209c30a38078828c01e20a20d3fc2800118) (_J 12 (_V 10 0x1f9828413870a0c27102970ba70a409c3c28209c30a38271428c09c50a20d3fc2800118) (_J 20 (_E (_v 8) (-1) (_V 4 0x1040103010a021a) (_E (_v 2) 0 (_V 9 0xba70a188d642841d4c0a5d1a442941d490a38180429970610a00ea5429b0318) (_E (_v 4) 0 (_V 8 0x10603140119010b0701031c011b021a) (_V 10 0x2e8428309c40a5c9c3c29409c30a38078828c07e60a2d02982800ba70a703f3029a0118)))) (_J 18 (_V 9 0xba70a188d642841d4c0a5cea5429446910a48752428e06010a64a7402800318) (_V 9 0xba70a1875302973a950a508d6429246910a08752428e06010a65c1842800318))))) (_J 17 (_J 22 (_J 20 (_E (_v 8) (-1) (_V 4 0x1040103010a021a) (_J 12 (_V 10 0x241428601830a144e1c28309c40a580bec29410eb0a44270c28e138c0a304e302880118) (_J 12 (_J 21 (_V 11 0x9c40a582e84295270f0a502e9c29009c30a3804304e1c28b010834ff0a009c3829a0118) (_J 21 (_E (_v 8) 0 (_V 4 0x1030115010a021b) (_V 11 0xba10a0c2710296270f0a502e9c29009c30a3804301f9828b010834ff0a003f3029b0118)) (_J 21 (_V 11 0x27102960ba10a549c3c294061009c30a3804304e1c28b010840a00a009c3829a0118) (_J 21 (_E (_v 8) 0 (_V 7 0x103011501140110010a0101021b) (_V 11 0xba10a0c2710296270f0a502e9c29009c30a3804301f9828b010834ff0a003f3029b0118)) (_V 6 0x11501140110010c01080101))))) (_E (_v 2) 0 (_V 9 0x40a60a181e3c284445c0a583b4429470610a45115428e81450a3222c429c0718) (_E (_v 4) 0 (_V 8 0x1060314011b010b0701031d011c021a) (_V 10 0x2e8428309c40a589c3c29409c30a382e9828c07e60a2d02982800ba70a743f3029a0118)))))) (_J 12 (_V 10 0x241428601830a14271029613870a5043ac29102fb0a08270c28e138c0a304e302880118) (_J 12 (_J 18 (_V 10 0x1f9828409c40a584e1c294270f0a482e9c29009c30a380430042037c02800118) (_V 10 0x271029613870a502e9c29a138d0a489c3c28209c30a380430042102982800118)) (_J 18 (_V 9 0x4183f3428413880a589c382944e1a0a485d2c29013860a386f802800218) (_V 9 0x40a60a19117029688b10a501e3c29270610a443b4428244550a3a051428c0718))))) (_J 20 (_E (_v 8) (-1) (_V 4 0x1040103010a021a) (_J 12 (_E (_v 2) 0 (_V 10 0x241428601830a14271029602fb0a5043ac29109c30a38103010204e1c29b0118) (_E (_v 8) 15 (_V 9 0x105010301140111010c010a01080101021c) (_J 13 (_V 11 0x40a60a1a04882830ed10a51c18429144550a39117028d3ce90a301e3c28b3ce90a203c7829c0718) (_J 13 (_V 10 0x241428601830a144e1c28302fb0a5043ac29109c30a38272028d13940a2027102870118) (_J 13 (_V 3 0x10d010c0408) (_J 13 (_V 3 0x11d010c0208) (_E (_v 4) 0 (_V 9 0x1060314011d010b01090701031e021c011b) (_V 10 0x4e0c28309c40a589c3c29407e20a44270c28e040b40a60a004e2429e081c0118)))))))) (_J 12 (_V 10 0x4e1c28309c40a589c3c29407e60a444e3429009c30a384e2428c13890a20b4642800118) (_E (_v 2) 0 (_V 9 0x40a60a181e3c284445c0a583b4429470610a45115428e07730a6e22c429c0718) (_E (_v 4) 0 (_V 8 0x1060314011b010b0701031d011c021a) (_V 10 0x4e0c28309c40a589c3c29407e20a44270c28e040b40a60a004e2429d081a0118)))))) (_J 12 (_E (_v 0) 0 (_V 10 0x270f0a1858149c402964e1c0a511a9c291270c0a38403040203b9c29a0418) (_V 10 0x4e3428509c40a584e1c29407e60a449c3c28209c30a3810301020b46429a0118)) (_J 12 (_V 10 0x1f9828409c40a584e1c2940ba70a409c3c28209c30a384e2428c13890a20d3fc2800118) (_J 18 (_V 9 0x19970a181de42841d4c0a58ea542940ed10a48a7402911d490a381db429a0318) (_V 9 0x40a60a19117029688b10a501e3c29270610a443b4428244550a381dcc29a0718)))))) (_J 22 (_J 20 (_E (_v 8) (-1) (_V 4 0x1040103010a021a) (_J 12 (_V 10 0x2e9c2863a950a0c753029646910a508d642911d490a38ea9028c3aa40a21c1842800318) (_J 12 (_J 21 (_V 11 0x9c40a582e84295270f0a502e9c29009c30a3804304e1c28b010834ff0a009c3829a0118) (_J 21 (_E (_v 8) 0 (_V 4 0x1030115010a021b) (_V 11 0xba10a0c2710296270f0a502e9c29009c30a3804301f9828b010834ff0a003f3029b0118)) (_J 21 (_V 11 0x27102960ba10a549c3c294061009c30a3804304e1c28b010840a00a009c3829a0118) (_J 21 (_E (_v 8) 0 (_V 7 0x103011501140110010a0101021b) (_V 11 0xba10a0c2710296270f0a502e9c29009c30a3804301f9828b010834ff0a003f3029b0118)) (_V 6 0x11501140110010c01080101))))) (_E (_v 2) 0 (_V 9 0xba70a188d642841d4c0a591a442941d490a385d2c28c70610a00ea5429c0318) (_E (_v 4) 0 (_V 8 0x1060314011b010b0701031d011c021a) (_V 10 0x2e8428309c40a589c3c29409c30a382e9828c07e60a2d02982800ba70a743f3029a0118)))))) (_J 12 (_V 10 0x2e9c2861d4c0a58ea5429423590a451a442821d490a38ea9028c3aa40a21c1842800318) (_J 12 (_J 18 (_V 10 0x1f9828409c40a584e1c294270f0a482e9c29009c30a380430042037c02800118) (_V 10 0x271029613870a502e9c29a138d0a489c3c28209c30a380430042102982800118)) (_J 18 (_V 9 0x4183f3428413880a589c382944e1a0a485d2c29013860a386f802800218) (_V 9 0xba70a1875302963a950a508d6429246910a08752428e174b0a31c1842800318))))) (_J 20 (_E (_v 8) (-1) (_V 4 0x1040103010a021a) (_J 12 (_E (_v 2) 0 (_V 10 0x2e9c2861d4c0a591a4429423590a44752428e0c0c0c0870610a00ea5429b0318) (_E (_v 8) 15 (_V 6 0x1030111010c010a0108021c) (_J 13 (_V 10 0x2e9c2861d3d0a0d1a4429406010a44752428e1d4c0a34756028b70610a00eac029c0318) (_J 13 (_V 10 0x2e9c2863a950a0d1a4429423590a44752428e1d580a34eaf02881d4c0a1dc1842800318) (_J 13 (_V 3 0x10d010c0408) (_J 13 (_V 3 0x11d010c0208) (_E (_v 4) 0 (_V 9 0x1060314011d010b01090701031e021c011b) (_V 11 0xba10a0c0788296270f0a50270c28e07e60a2c1f8828907e20a1d02982800ba70a783f3029c0118)))))))) (_J 12 (_V 10 0x1f9828413870a0c2710296270f0a502e9c29009c30a384e2428c13890a20d3fc2800118) (_E (_v 2) 0 (_V 9 0x2e9c2860c041d4c0a591a44294234d0a44752428e70610a00ea5429c0318) (_E (_v 4) 0 (_V 8 0x1060314011b010b0701031d011c021a) (_V 10 0x2e8428309c40a589c3c29409c30a381f8829b07e60a2d02982800ba70a743f3029a0118)))))) (_J 18 (_V 9 0x2e9c2860c041d4c0a58ea5429446910a488d342911d490a38a7402800318) (_J 12 (_E (_v 0) 0 (_J 19 (_V 10 0x2e9c2861d4c0a58ea5429446910a4c8d642911d490a3830303020a7402800318) (_J 19 (_V 10 0x270f0a189c402964e1c0a511a442931611270c0a38403040203b4429b0418) (_E (_v 1) 0 (_V 10 0x271029613870a504e342930ba70a68270c28e040c040819970a009c3c29c0118) (_E (_v 8) 16 (_V 6 0x1140113010c010a0108021d) (_J 13 (_V 10 0x2e9c2861d3d0a50180429346910a08752428e1d4c0a34756028b70610a00eac029d0318) (_J 13 (_V 10 0x2e9c2863a950a508d6429346910a08752428e1d580a34eaf02881d4c0a1dc1842800318) (_J 13 (_V 3 0x10d010c0408) (_J 13 (_V 3 0x11e010c0208) (_V 11 0xba70a185cf029446910a08752428e06010a788d6428b234d0a24753028770610a011ac829d0318))))))))) (_V 10 0x271029613870a502e9c29a138d0a449c3c28209c30a3810301021029829b0118)) (_J 12 (_V 10 0x271029613870a502e9c29a138d0a489c3c28209c30a384e2428c13890a2102982800118) (_V 9 0xba70a1875302963a950a508d6429246910a08752428e234d0a6dc1842800318)))))))) 25 ⟨⟨⟨⟨rr0,⟨rr1,rr2⟩⟩,⟨⟨rr4,rr5⟩,⟨rr6,rr7⟩⟩⟩,⟨⟨⟨rr11,rr12.1⟩,⟨rr12.2,rr13.1⟩⟩,⟨⟨rr13.2,rr17⟩,⟨rr18,rr19.1⟩⟩⟩⟩,⟨⟨⟨⟨rr19.2,rr20⟩,⟨rr21,rr22⟩⟩,⟨⟨rr23,rr24⟩,⟨rr25,rr26⟩⟩⟩,⟨⟨⟨rr30,bad⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g := by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:32 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 32 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 32*((k-r+w)/32) ∧ 32*((k-r+w)/32) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*32*(g/256) ∧ 8*32*(g/256) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 32*(((2:ℤ)^l*D)/32) ∧ 32*(((2:ℤ)^l*D)/32) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:g ≤ r := by clear * - gr ii iv vn eu en;omega
  have rr22:2*g ≤ w+r ∨ 2*g-i ≤ r := by clear * - far ii iv vn eu en;omega
  have rr23:5*g ≤ 4*r ∨ 2*g ≤ w+r := by clear * - fd ii iv vn eu en;omega
  have rr24:w ≤ r+i ∨ w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wf ii iv vn eu en;omega
  have rr25:w ≤ 2*r+i := by clear * - wc ii iv vn eu en;omega
  have rr26:g-((2:ℤ)^l*D) ≤ 32*((g-(2:ℤ)^l*D)/32) ∧ 32*((g-(2:ℤ)^l*D)/32) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr27:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-32 ≤ 2*32*((k-r+w-32)/64) ∧ 2*32*((k-r+w-32)/64) ≤ k-r+w-32 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e ≤ 0 := by clear * - hn;omega
  obtain rr23|rr23 := rr23
  ·linarith only[bad,rr0,rr11,rr12,rr19,rr2,rr20,rr23,rr6,rr7]
  ·linarith only[bad,rr0,rr11,rr12,rr19,rr2,rr20,rr21,rr23,rr7]
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:32 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 32 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 32*((k-r+w)/32) ∧ 32*((k-r+w)/32) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*32*(g/256) ∧ 8*32*(g/256) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 32*(((2:ℤ)^l*D)/32) ∧ 32*(((2:ℤ)^l*D)/32) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:k ≤ r-w ∧ r-w ≤ k := by clear * - kn ii iv vn eu en;omega
  have rr22:g-((2:ℤ)^l*D) ≤ r+i := by clear * - lg ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 2 ≤ r := by clear * - vr ii iv vn eu en;omega
  have rr24:g-((2:ℤ)^l*D) ≤ 32*((g-(2:ℤ)^l*D)/32) ∧ 32*((g-(2:ℤ)^l*D)/32) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr25:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr26:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-32 ≤ 2*32*((k-r+w-32)/64) ∧ 2*32*((k-r+w-32)/64) ≤ k-r+w-32 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (v))) (_B 3 (_L (e)) (_B 4 (_L (r)) (_L (k))))) (_B 8 (_B 6 (_L (w)) (_B 7 (_L (((2:ℤ)^l))) (_L ((r-e)/2)))) (_B 9 (_L (g)) (_B 10 (_L (((2:ℤ)^l*D))) (_L ((g-((2:ℤ)^l*D))/32)))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_a (_v 0) (_v 1)) (_n 1)))) (_B 3 (_L (_le (_v 2) (_n 1))) (_B 4 (_L (_le (_n 0) (_v 3))) (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 4)) (_v 5))))))) (_B 8 (_B 6 (_L (_le (_n 32) (_v 6))) (_B 7 (_L (_le (_v 6) (_n 32))) (_L (_le (_s (_v 3) (_v 2)) (_m 2 (_v 7)))))) (_B 9 (_L (_le (_m 2 (_v 7)) (_s (_v 3) (_v 2)))) (_B 10 (_L (_le (_m 8 (_v 6)) (_v 8))) (_L (_le (_v 1) (_v 2))))))) (_B 17 (_B 14 (_B 12 (_L (_le (_v 4) (_s (_v 3) (_v 5)))) (_B 13 (_L (_le (_s (_v 3) (_v 5)) (_v 4))) (_L (_le (_s (_v 8) (_v 9)) (_a (_v 3) (_v 0)))))) (_B 15 (_L (_al (_le (_v 1) (_n 0)) (_le (_n 2) (_v 3)))) (_B 16 (_L (_le (_s (_v 8) (_v 9)) (_m 32 (_v 10)))) (_L (_le (_m 32 (_v 10)) (_s (_v 8) (_v 9))))))) (_B 20 (_B 18 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2501 (_v 4))) (_m 2504 (_v 3))) (_m (-4999) (_v 2))) (_m (-482) (_v 5))) (_m (-2499) (_v 8))) (_m 6551 (_v 0))) (_m (-9999) (_v 1))) (_m 2500 (_v 9))) (_m 7019 (_v 2))) (_n 0))) (_B 19 (_L _0) (_L _0))) (_B 21 (_L _0) (_B 22 (_L _0) (_L _0)))))) (_J 14 (_V 10 0x2e9c284060d0a0cbb9428e1d4c0a34180428c17ac0a280c24601432102800311) (_E (_v 0) 0 (_E (_v 1) 0 (_V 10 0x2e9c284060d0a38753028d06010a305eb028a030918050c840a00bb942930311) (_E (_v 7) 0 (_V 4 0x102010e01070214) (_E (_v 4) 2 (_V 8 0x104010c010a01080315021405130312) (_E (_v 10) 0 (_V 12 0x271028f01e20a2c3f2828a17450a0404241f98288080530dc0a0004e2003960ba70a543f302940111) (_V 11 0xba70a10bb94282060d0a408d6428d06010a311a4428a0309180506770a0306802960311))))) (_V 10 0x2e9c284060d0a38753028d06010a305eb028a2ee50a040c246014eda42920311))) 18 ⟨⟨⟨⟨rr0,rr2⟩,⟨rr4,⟨rr5,rr7⟩⟩⟩,⟨⟨rr12.1,⟨rr12.2,rr13.1⟩⟩,⟨rr13.2,⟨rr19,rr20⟩⟩⟩⟩,⟨⟨⟨rr21.1,⟨rr21.2,rr22⟩⟩,⟨rr23,⟨rr24.1,rr24.2⟩⟩⟩,⟨⟨bad,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:32 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 32 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 32*((k-r+w)/32) ∧ 32*((k-r+w)/32) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*32*(g/256) ∧ 8*32*(g/256) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 32*(((2:ℤ)^l*D)/32) ∧ 32*(((2:ℤ)^l*D)/32) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wm ii iv vn eu en;omega
  have rr22:w ≤ 2*r+i-4*v := by clear * - wv ii iv vn eu en;omega
  have rr23:5*w ≤ 4*g+4*r-2*e+5*i+2 := by clear * - wp ii iv vn eu en;omega
  have rr24:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a := by clear * - va ii iv vn eu en;omega
  have rr25:g-((2:ℤ)^l*D) ≤ 32*((g-(2:ℤ)^l*D)/32) ∧ 32*((g-(2:ℤ)^l*D)/32) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr26:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-32 ≤ 2*32*((k-r+w-32)/64) ∧ 2*32*((k-r+w-32)/64) ≤ k-r+w-32 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 7 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (v)) (_L (e)))) (_B 5 (_B 4 (_L (k)) (_L (w))) (_B 6 (_L (a)) (_L (((2:ℤ)^l)))))) (_B 10 (_B 8 (_L (((2:ℤ)^l*D))) (_B 9 (_L (r)) (_L ((r-e)/2)))) (_B 12 (_B 11 (_L ((k-r+w)/32)) (_L (g))) (_B 13 (_L (g/256)) (_L ((k-r+w-32)/64)))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_v 1)))) (_B 3 (_L (_le (_a (_v 0) (_v 1)) (_n 1))) (_L (_le (_n 0) (_v 2))))) (_B 6 (_B 5 (_L (_le (_v 2) (_n 1))) (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 3)) (_v 4))))) (_B 7 (_L (_le (_n 0) (_v 5))) (_L (_le (_g (_v 6)) (_v 7)))))) (_B 12 (_B 10 (_B 9 (_L (_le (_n 32) (_v 6))) (_L (_le (_v 6) (_n 32)))) (_B 11 (_L (_le (_s (_v 8) (_v 2)) (_m 2 (_v 9)))) (_L (_le (_m 2 (_v 9)) (_s (_v 8) (_v 2)))))) (_B 14 (_B 13 (_L (_le (_a (_s (_v 3) (_v 8)) (_v 4)) (_m 32 (_v 10)))) (_L (_le (_m 32 (_v 10)) (_a (_s (_v 3) (_v 8)) (_v 4))))) (_B 15 (_L (_le (_v 11) (_m 256 (_v 12)))) (_L (_le (_m 256 (_v 12)) (_v 11))))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L (_le (_m 8 (_v 6)) (_v 11))) (_L (_le (_v 1) (_v 2)))) (_B 19 (_L (_le (_v 4) (_s (_a (_m 2 (_v 11)) (_v 5)) (_v 8)))) (_L (_le (_s (_a (_m 2 (_v 11)) (_v 5)) (_v 8)) (_v 4))))) (_B 22 (_B 21 (_L (_le (_v 4) (_s (_a (_m 2 (_v 8)) (_v 0)) (_m 4 (_v 1))))) (_L (_le (_m 5 (_v 4)) (_a (_a (_s (_a (_m 4 (_v 11)) (_m 4 (_v 8))) (_m 2 (_v 2))) (_m 5 (_v 0))) (_n 2))))) (_B 23 (_L (_al (_le (_v 1) (_n 0)) (_bo (_le (_v 5) (_n 1)) (_le (_n 1) (_v 5))))) (_L (_al (_le (_n 0) (_v 7)) (_bo (_le (_s (_a (_s (_v 3) (_v 8)) (_v 4)) (_n 32)) (_m 64 (_v 13))) (_le (_m 64 (_v 13)) (_s (_a (_s (_v 3) (_v 8)) (_v 4)) (_n 32))))))))) (_B 28 (_B 26 (_B 25 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2501 (_v 3))) (_m 2504 (_v 8))) (_m (-4999) (_v 2))) (_m (-482) (_v 4))) (_m (-2499) (_v 11))) (_m 6551 (_v 0))) (_m (-9999) (_v 1))) (_m 2500 (_v 7))) (_m 7019 (_v 2))) (_n 0))) (_L _0)) (_B 27 (_L _0) (_L _0))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0))))))) (_J 23 (_V 11 0x9c50a144e2029704850a502a182930fc80a4414b828201860a4030c02880a860a185a202800218) (_E (_v 10) 10 (_E (_v 13) 4 (_V 12 0x7cd02850d8f0a5c8d6429327740a447c1c28215e30a41f91028830d40a1c8d64286415e0a000d8f0039b0518) (_V 4 0x119010c401b201a)) (_E (_v 9) 85 (_E (_v 0) 0 (_E (_v 2) 0 (_V 10 0x11401130210030a100801060401031d011c061b) (_E (_v 9) 84 (_V 9 0x704011505130610090a30080506121e051c) (_E (_v 3) 181 (_E (_v 12) 1 (_V 10 0x45410381434042c10002a0051f021e031d051ca01a) (_V 9 0x1c100454144c183c2428141818002a0051c121b)) (_J 22 (_E (_v 12) 1 (_V 12 0x30d2c29601e20a54e15c28e29600a2cc35028930d40a1dda242803857000e80c36429f52c00a79526029d0518) (_V 9 0x1c100454144c183c2428141818002a0051c121b)) (_V 9 0x7040520011505130610090a3008051c121b))))) (_E (_v 2) 0 (_V 10 0x114011301020210030a100801060501031d061b) (_E (_v 12) 1 (_V 13 0xba70a50270c28e09c50a340f0428a09c40a242710287078d0a04270c0039e04230a7437c029c07820a6c04e28039a0118) (_V 10 0x1c100454144c1408183c242814181404180029e121b)))) (_J 22 (_E (_v 0) 0 (_E (_v 3) 181 (_E (_v 12) 1 (_V 10 0xc0c045410381434042c100029e051d051c021ba01a) (_V 12 0x2ea828507e40a0c272029309cd0a3c271028909c40a1c272028607990a0427340039e0d8f0a74259c29c0118)) (_E (_v 12) 1 (_V 12 0x1bacc29601e20a55526029138570a38a58028b30d40a24c35028776890a00e15c0039e30d90a754b0029b0518) (_V 12 0x2714285052e0a5812142940a860a4c3f2029101860a3c4e2028913880a1c2a18286115a0a0006180039e0218))) (_E (_v 12) 1 (_V 13 0x51640a582e9c29571e70a457dac28e30d90a34cc9428b30d40a24c3502875f6b000e7516c029c664a0a6c186c8039a0518) (_V 12 0x2714285052e0a5812142940a860a4c3f2029101860a3c4e2028913880a1c2a182860186000e74456829c0218))) (_E (_v 12) 1 (_V 14 0x9030ba70a582e9c292270f0a44844428e09c50a347cd028b09c40a24271028719970a0084440039d3e680a6c04e28039a0118) (_V 12 0x27142850a860a7012142940a860a4c3f20291052e0a08061828f13880a244e2028716880a0006180039d0218)))))) 25 ⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr2,rr3⟩⟩,⟨⟨rr4,rr7⟩,⟨rr10,rr11⟩⟩⟩,⟨⟨⟨rr12.1,rr12.2⟩,⟨rr13.1,rr13.2⟩⟩,⟨⟨rr14.1,rr14.2⟩,⟨rr15.1,rr15.2⟩⟩⟩⟩,⟨⟨⟨⟨rr19,rr20⟩,⟨rr21.1,rr21.2⟩⟩,⟨⟨rr22,rr23⟩,⟨rr24,rr28⟩⟩⟩,⟨⟨⟨bad,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

def T75L299 : ueU  :=  ⟨2501,2505,-4999,-441,-2499,2943,-9999,2500,0⟩
theorem T75gL299 {j l:ℕ} (lj:l+3 ≤ j) (hl:4 ≤ l) : T75L299.Good72 0 j l  :=  by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩ := u4V ft lj
 have pd:16∣(2:ℤ)^l := show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l := dvd_trans (by decide : (2:ℤ)∣16) pd
 have gd:128∣g := (mul_dvd_mul_left 8 pd).trans gg
 have td := pd.trans tt
 have ds := pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g := fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0)  :=  (ng hn).1
 have lh:(16:ℤ) ≤ 2^l := show (2:ℤ)^4 ≤ 2^l from pow_le_pow_right₀ (by decide) hl
 have parity (hn:(2:ℤ)^l*D<0)  :=  (ng hn).2
 have cs := ft.cases
 have an := ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩ := ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L299,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd := node g0
  have sh := sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:16 ≤ ((2:ℤ)^l) := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 16*((k-r+w)/16) ∧ 16*((k-r+w)/16) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*16*(g/128) ∧ 8*16*(g/128) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 16*(((2:ℤ)^l*D)/16) ∧ 16*(((2:ℤ)^l*D)/16) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:g ≤ 0 ∧ 0 ≤ g := by clear * - g0 ii iv vn eu en;omega
  have rr20:w ≤ r+i := by clear * - wi ii iv vn eu en;omega
  have rr21:0 ≤ w ∨ -w ≤ k := by clear * - zero ii iv vn eu en;omega
  have rr22:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0 := by clear * - z3 ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k := by clear * - z3 ii iv vn eu en;omega
  have rr24:i+v ≤ 0 ∨ e ≤ 0 := by clear * - nd ii iv vn eu en;omega
  have rr25:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w ∨ k ≤ 1 := by clear * - sh ii iv vn eu en;omega
  have rr26:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D) := by clear * - zl ii iv vn eu en;omega
  have rr27:g-((2:ℤ)^l*D) ≤ 16*((g-(2:ℤ)^l*D)/16) ∧ 16*((g-(2:ℤ)^l*D)/16) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr28:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  by_contra! hn
  have bad:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2499)*g+(2943)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0 := by clear * - hn g0;omega
  exact _go 120 (_B 6 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (v)) (_L (e)))) (_B 4 (_L (r)) (_B 5 (_L (k)) (_L (w))))) (_B 9 (_B 7 (_L (((2:ℤ)^l))) (_B 8 (_L (((2:ℤ)^l*D))) (_L ((r-e)/2)))) (_B 10 (_L (g)) (_B 11 (_L ((g-((2:ℤ)^l*D))/16)) (_L ((r-((2:ℤ)^l)-e)/2)))))) (_B 41 (_B 20 (_B 10 (_B 5 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_v 1)))) (_B 3 (_L (_le (_a (_v 0) (_v 1)) (_n 1))) (_B 4 (_L (_le (_v 2) (_n 1))) (_L (_le (_n 0) (_v 3)))))) (_B 7 (_B 6 (_L (_le (_n 0) (_a (_v 4) (_v 0)))) (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 4)) (_v 5))))) (_B 8 (_L (_le (_g (_v 6)) (_v 7))) (_B 9 (_L (_le (_n 16) (_v 6))) (_L (_le (_s (_v 3) (_v 2)) (_m 2 (_v 8)))))))) (_B 15 (_B 12 (_B 11 (_L (_le (_m 2 (_v 8)) (_s (_v 3) (_v 2)))) (_L (_al (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_g (_v 6))) (_al (_le (_v 6) (_a (_s (_v 4) (_v 3)) (_v 5))) (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 0)) (_le (_n 0) (_a (_s (_v 4) (_v 3)) (_v 5)))))))) (_B 13 (_L (_al (_le (_n 0) (_v 7)) (_al (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_m (-3) (_v 6))) (_al (_le (_m 3 (_v 6)) (_a (_s (_v 4) (_v 3)) (_v 5))) (_al (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_v 6)) (_le (_v 6) (_a (_s (_v 4) (_v 3)) (_v 5)))) (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_g (_v 6))) (_le (_g (_v 6)) (_a (_s (_v 4) (_v 3)) (_v 5))))))))) (_B 14 (_L (_le (_v 9) (_n 0))) (_L (_le (_n 0) (_v 9)))))) (_B 17 (_B 16 (_L (_le (_v 5) (_a (_v 3) (_v 0)))) (_L (_al (_le (_n 0) (_v 5)) (_le (_g (_v 5)) (_v 4))))) (_B 18 (_L (_al (_le (_v 1) (_n 0)) (_bo (_le (_n 2) (_v 3)) (_le (_v 5) (_n 0))))) (_B 19 (_L (_al (_le (_v 1) (_n 0)) (_al (_le (_n 0) (_v 5)) (_le (_s (_n 1) (_v 5)) (_v 4))))) (_L (_al (_le (_a (_v 0) (_v 1)) (_n 0)) (_le (_v 2) (_n 0))))))))) (_B 30 (_B 25 (_B 22 (_B 21 (_L (_al (_le (_v 3) (_n 0)) (_al (_le (_n 2) (_v 3)) (_al (_le (_v 5) (_n 0)) (_al (_le (_n 2) (_v 5)) (_le (_v 4) (_n 1))))))) (_L (_al (_le (_s (_s (_v 3) (_v 4)) (_v 5)) (_v 7)) (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_v 7))))) (_B 23 (_L (_le (_s (_v 9) (_v 7)) (_m 16 (_v 10)))) (_B 24 (_L (_le (_m 16 (_v 10)) (_s (_v 9) (_v 7)))) (_L (_le (_s (_s (_v 3) (_v 6)) (_v 2)) (_m 2 (_v 11))))))) (_B 27 (_B 26 (_L (_le (_m 2 (_v 11)) (_s (_s (_v 3) (_v 6)) (_v 2)))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2501 (_v 4))) (_m 2505 (_v 3))) (_m (-4999) (_v 2))) (_m (-441) (_v 5))) (_m (-2499) (_v 9))) (_m 2943 (_v 0))) (_m (-9999) (_v 1))) (_m 2500 (_v 7))) (_n 0)))) (_B 28 (_L _0) (_B 29 (_L _0) (_L _0))))) (_B 35 (_B 32 (_B 31 (_L _0) (_L _0)) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0)))) (_B 38 (_B 36 (_L _0) (_B 37 (_L _0) (_L _0))) (_B 39 (_L _0) (_B 40 (_L _0) (_L _0))))))) (_B 62 (_B 51 (_B 46 (_B 43 (_B 42 (_L _0) (_L _0)) (_B 44 (_L _0) (_B 45 (_L _0) (_L _0)))) (_B 48 (_B 47 (_L _0) (_L _0)) (_B 49 (_L _0) (_B 50 (_L _0) (_L _0))))) (_B 56 (_B 53 (_B 52 (_L _0) (_L _0)) (_B 54 (_L _0) (_B 55 (_L _0) (_L _0)))) (_B 59 (_B 57 (_L _0) (_B 58 (_L _0) (_L _0))) (_B 60 (_L _0) (_B 61 (_L _0) (_L _0)))))) (_B 72 (_B 67 (_B 64 (_B 63 (_L _0) (_L _0)) (_B 65 (_L _0) (_B 66 (_L _0) (_L _0)))) (_B 69 (_B 68 (_L _0) (_L _0)) (_B 70 (_L _0) (_B 71 (_L _0) (_L _0))))) (_B 77 (_B 74 (_B 73 (_L _0) (_L _0)) (_B 75 (_L _0) (_B 76 (_L _0) (_L _0)))) (_B 80 (_B 78 (_L _0) (_B 79 (_L _0) (_L _0))) (_B 81 (_L _0) (_B 82 (_L _0) (_L _0)))))))) (_J 16 (_J 21 (_J 19 (_E (_v 8) (-1) (_V 4 0x10401030109021b) (_J 11 (_V 10 0x7c0028623c60a15868c28330d40a551d2c29347500a40c33c28d61c10a2d8704288051a) (_J 11 (_J 20 (_V 11 0x9c40a542ddc294270f0a4c2df828f09c30a34042c4e1c28a010827100a009c3829b011a) (_J 20 (_E (_v 8) 0 (_V 4 0x10301140109021c) (_V 11 0xb770a0c2710295270f0a4c2df828f09c30a34042c204028a010827100a00408029c011a)) (_J 20 (_V 11 0x27102950b770a509c3c293070f09c30a34042c4e1c28a010832870a009c3829b011a) (_J 20 (_E (_v 8) 0 (_V 7 0x10301140113010f01090101021c) (_V 11 0xb770a0c2710295270f0a4c2df828f09c30a34042c204028a010827100a00408029c011a)) (_V 6 0x1140113010f010b01080101))))) (_E (_v 2) 0 (_V 9 0x328e0a188f18284445c0a551cc429347380a41115428d65150a2e22c429d071a) (_E (_v 4) 0 (_V 8 0x1060313011c010a0701031e011d021b) (_V 10 0x2ddc28309c40a549c3c29309c30a342df428b08100a28ca382800b7e0a78408029b011a)))))) (_J 11 (_V 10 0x7c0028623c60a14c35029561a30a4d1d40290474b0a08c33c28d61c10a2d8704288051a) (_J 11 (_J 17 (_V 10 0x8100a10271029513870a4c9c3c2910b7e0a3c270c28d010b01080100011a) (_V 10 0x271029513870a4c2df829b138e0a449c3c28209c30a34042c0420ca38280011a)) (_J 17 (_V 9 0xf542860be40a10271029513870a4c5eec291011009c30a341ea428b011a) (_V 9 0x328e0a19117029588b10a4c8f1829147380a411cc428244550a35945428b071a))))) (_J 19 (_E (_v 8) (-1) (_V 4 0x10401030109021b) (_J 11 (_E (_v 8) 7 (_V 9 0x105010301130110010b010901080101021c) (_E (_v 2) 0 (_V 10 0x7c1428623a30a14c35029547370a4d1cf029030cf0a346429862829d321c051a) (_J 12 (_V 11 0x328e0a1993ac28347310a4d1ce029044550a35117028c20b90a2c8f1828a20b90a211e3029c071a) (_J 12 (_V 10 0x7c0028623c60a15868c283474b0a4d1d4029030cf0a34c3b428c61f30a20c350287051a) (_J 12 (_V 3 0x10c010b0408) (_J 12 (_V 3 0x11e010b0208) (_E (_v 4) 0 (_E (_v 10) 0 (_V 11 0xca3828644320a0d117029647310a4c99fc290070e447f0a281117003a020b90a7e23f829c071a) (_E (_v 11) (-1) (_V 8 0x1050103011801130110010b01010221) (_V 8 0x10601190313011e0701031f011d0221))) (_V 10 0x4e0828309c40a549c3c293080b0a40270c28d050a328e0a004e2429f0a1c011a)))))))) (_J 11 (_V 10 0x204028413870a0c2710295270f0a4c2df828f09c30a344e2428b13890a209c40280011a) (_E (_v 2) 0 (_V 9 0x328e0a188f18284445c0a551cc429347380a41115428d23a30a7222c429d071a) (_E (_v 4) 0 (_V 8 0x1060313011c010a0701031e011d021b) (_V 10 0x4e0828309c40a549c3c293080b0a40270c28d050a328e0a004e2429e0a1b011a)))))) (_J 11 (_E (_v 8) 7 (_V 9 0x105011301100102010b010901080101021b) (_J 12 (_V 11 0x328e0a1993ac29347380a411cc428244550a35117028c20b90a2c8f1828a20b90a211e3029b071a) (_J 12 (_V 10 0x7c0028623c60a15868c29347500a411d2c28230cf0a34c3b428c61f30a20c350287051a) (_J 12 (_V 3 0x10c010b0408) (_J 12 (_V 3 0x11c010b0208) (_J 17 (_E (_v 5) 0 (_E (_v 0) 0 (_V 10 0x4e2428509c40a544e08293270f0a44202c29009c30a341428202829e0a1b011a) (_E (_v 10) 1 (_V 11 0x271428509c40a5826f8293270f0a440438272428a9c400a7c06e829e01b90a744e4829b011a) (_E (_v 8) 15 (_V 11 0x10501170115011301100102010d01090101101f0220) (_E (_v 10) 2 (_V 11 0x271428509c40a5826f8293270f0a440438272428a01ba0a7806e429d9c400a844e482a0011a) (_E (_v 8) 23 (_V 11 0x10501170115011301100102010d0109010102221021) (_E (_v 10) 3 (_V 11 0x271428509c40a5826f8293270f0a440438272428a01ba0a7806e429d9c400a8c4e482a2011a) (_E (_v 8) 31 (_V 11 0x10501170115011301100102010d0109010102241023) (_E (_v 10) 4 (_V 11 0x271428509c40a5826f8293270f0a440438272428a01ba0a7806e429d9c400a944e482a4011a) (_E (_v 8) 39 (_V 11 0x10501170115011301100102010d0109010102261025) (_E (_v 10) 5 (_V 11 0x271428509c40a5826f8293270f0a440438272428a01ba0a7806e429d9c400a9c4e482a6011a) (_E (_v 8) 47 (_V 11 0x10501170115011301100102010d0109010102281027) (_E (_v 10) 6 (_V 11 0x271428509c40a5826f8293270f0a440438272428a01ba0a7806e429d9c400aa44e482a8011a) (_E (_v 8) 55 (_V 11 0x10501170115011301100102010d01090101022a1029) (_E (_v 10) 7 (_V 11 0x271428509c40a5826f8293270f0a440438272428a01ba0a7806e429d9c400aac4e482aa011a) (_E (_v 8) 63 (_V 11 0x10501170115011301100102010d01090101022c102b) (_E (_v 10) 8 (_V 11 0x271428509c40a5826f8293270f0a440438272428a01ba0a7806e429d9c400ab44e482ac011a) (_E (_v 8) 71 (_V 11 0x10501170115011301100102010d01090101022e102d) (_E (_v 10) 9 (_V 11 0x271428509c40a5826f8293270f0a440438272428a01ba0a7806e429d9c400abc4e482ae011a) (_E (_v 8) 79 (_V 11 0x10501170115011301100102010d010901010230102f) (_E (_v 10) 10 (_V 11 0x271428509c40a5826f8293270f0a440438272428a01ba0a7806e429d9c400ac44e482b0011a) (_E (_v 8) 87 (_V 11 0x10501170115011301100102010d0109010102321031) (_E (_v 10) 11 (_V 11 0x271428509c40a5826f8293270f0a440438272428a01ba0a7806e429d9c400acc4e482b2011a) (_E (_v 8) 95 (_V 11 0x10501170115011301100102010d0109010102341033) (_E (_v 10) 12 (_V 11 0x271428509c40a5826f8293270f0a440438272428a01ba0a7806e429d9c400ad44e482b4011a) (_E (_v 8) 103 (_V 11 0x10501170115011301100102010d0109010102361035) (_E (_v 10) 13 (_V 11 0x271428509c40a5826f8293270f0a440438272428a01ba0a7806e429d9c400adc4e482b6011a) (_E (_v 8) 111 (_V 11 0x10501170115011301100102010d0109010102381037) (_E (_v 10) 14 (_V 11 0x271428509c40a5826f8293270f0a440438272428a01ba0a7806e429d9c400ae44e482b8011a) (_E (_v 8) 119 (_V 11 0x10501170115011301100102010d01090101023a1039) (_E (_v 10) 15 (_V 11 0x271428509c40a5826f8293270f0a440438272428a01ba0a7806e429d9c400aec4e482ba011a) (_E (_v 8) 127 (_V 11 0x10501170115011301100102010d01090101023c103b) (_E (_v 10) 16 (_V 11 0x271428509c40a5826f8293270f0a440438272428a01ba0a7806e429d9c400af44e482bc011a) (_E (_v 8) 135 (_V 11 0x10501170115011301100102010d01090101023e103d) (_E (_v 10) 17 (_V 11 0x271428509c40a5826f8293270f0a440438272428a01ba0a7806e429d9c400afc4e482be011a) (_E (_v 8) 143 (_V 11 0x10501170115011301100102010d010901010240103f) (_E (_v 10) 18 (_V 11 0x271428509c40a5826f8293270f0a440438272428a01ba0a7806e429d9c400b044e482c0011a) (_E (_v 8) 151 (_V 11 0x10501170115011301100102010d0109010102421041) (_E (_v 10) 19 (_V 11 0x271428509c40a5826f8293270f0a440438272428a01ba0a7806e429d9c400b0c4e482c2011a) (_E (_v 8) 159 (_V 11 0x10501170115011301100102010d0109010102441043) (_E (_v 10) 20 (_V 11 0x271428509c40a5826f8293270f0a440438272428a01ba0a7806e429d9c400b144e482c4011a) (_E (_v 8) 167 (_V 11 0x10501170115011301100102010d0109010102461045) (_E (_v 10) 21 (_V 11 0x271428509c40a5826f8293270f0a440438272428a01ba0a7806e429d9c400b1c4e482c6011a) (_E (_v 8) 175 (_V 11 0x10501170115011301100102010d0109010102481047) (_E (_v 10) 22 (_V 11 0x271428509c40a5826f8293270f0a440438272428a01ba0a7806e429d9c400b244e482c8011a) (_E (_v 8) 183 (_V 11 0x10501170115011301100102010d01090101024a1049) (_E (_v 10) 23 (_V 11 0x271428509c40a5826f8293270f0a440438272428a01ba0a7806e429d9c400b2c4e482ca011a) (_E (_v 8) 191 (_V 11 0x10501170115011301100102010d01090101024c104b) (_E (_v 10) 24 (_V 11 0x271428509c40a5826f8293270f0a440438272428a01ba0a7806e429d9c400b344e482cc011a) (_E (_v 8) 199 (_V 11 0x10501170115011301100102010d01090101024e104d) (_E (_v 10) 25 (_V 11 0x271428509c40a5826f8293270f0a440438272428a01ba0a7806e429d9c400b3c4e482ce011a) (_V 10 0x4e38285051709c90a544e1c2931f000a442040290080f0a08272028d504f011a))))))))))))))))))))))))))))))))))))))))))))))))))) (_V 10 0x7c1428623a30a14c350295618a0a4d1cdc28230cf0a3464291cf029d321b051a)) (_E (_v 0) 0 (_V 10 0x270f0a1818149c402954e080a4d1cec290270c0a3450291cdc29e281b041a) (_E (_v 10) 1 (_V 11 0x271428509c40a5826f829301b90a749c3c282010e09c90a2a710029f28c90a784e4829b011a) (_E (_v 8) 15 (_V 11 0x10501170115011301100102010d010901010220101f) (_E (_v 10) 2 (_V 11 0x271428509c40a5826f829301b90a749c3c282010e09c90a284e482a028c90a7a71002a1011a) (_E (_v 8) 23 (_V 11 0x10501170115011301100102010d0109010102221021) (_E (_v 10) 3 (_V 11 0x271428509c40a5826f829301b90a749c3c282010e09c90a28a32429e9c400a8c4e482a2011a) (_E (_v 8) 31 (_V 11 0x10501170115011301100102010d0109010102241023) (_E (_v 10) 4 (_V 11 0x271428509c40a5826f829301b90a749c3c282010e09c90a28a32429e9c400a944e482a4011a) (_E (_v 8) 39 (_V 11 0x10501170115011301100102010d0109010102261025) (_E (_v 10) 5 (_V 11 0x271428509c40a5826f829301b90a749c3c282010e09c90a28a32429e9c400a9c4e482a6011a) (_E (_v 8) 47 (_V 11 0x10501170115011301100102010d0109010102281027) (_E (_v 10) 6 (_V 11 0x271428509c40a5826f829301b90a749c3c282010e09c90a28a32429e9c400aa44e482a8011a) (_E (_v 8) 55 (_V 11 0x10501170115011301100102010d01090101022a1029) (_E (_v 10) 7 (_V 11 0x271428509c40a5826f829301b90a749c3c282010e09c90a28a32429e9c400aac4e482aa011a) (_E (_v 8) 63 (_V 11 0x10501170115011301100102010d01090101022c102b) (_E (_v 10) 8 (_V 11 0x271428509c40a5826f829301b90a749c3c282010e09c90a28a32429e9c400ab44e482ac011a) (_E (_v 8) 71 (_V 11 0x10501170115011301100102010d01090101022e102d) (_E (_v 10) 9 (_V 11 0x271428509c40a5826f829301b90a749c3c282010e09c90a28a32429e9c400abc4e482ae011a) (_E (_v 8) 79 (_V 11 0x10501170115011301100102010d010901010230102f) (_E (_v 10) 10 (_V 11 0x271428509c40a5826f829301b90a749c3c282010e09c90a28a32429e9c400ac44e482b0011a) (_E (_v 8) 87 (_V 11 0x10501170115011301100102010d0109010102321031) (_E (_v 10) 11 (_V 11 0x271428509c40a5826f829301b90a749c3c282010e09c90a28a32429e9c400acc4e482b2011a) (_E (_v 8) 95 (_V 11 0x10501170115011301100102010d0109010102341033) (_E (_v 10) 12 (_V 11 0x271428509c40a5826f829301b90a749c3c282010e09c90a28a32429e9c400ad44e482b4011a) (_E (_v 8) 103 (_V 11 0x10501170115011301100102010d0109010102361035) (_E (_v 10) 13 (_V 11 0x271428509c40a5826f829301b90a749c3c282010e09c90a28a32429e9c400adc4e482b6011a) (_E (_v 8) 111 (_V 11 0x10501170115011301100102010d0109010102381037) (_E (_v 10) 14 (_V 11 0x271428509c40a5826f829301b90a749c3c282010e09c90a28a32429e9c400ae44e482b8011a) (_E (_v 8) 119 (_V 11 0x10501170115011301100102010d01090101023a1039) (_E (_v 10) 15 (_V 11 0x271428509c40a5826f829301b90a749c3c282010e09c90a28a32429e9c400aec4e482ba011a) (_E (_v 8) 127 (_V 11 0x10501170115011301100102010d01090101023c103b) (_E (_v 10) 16 (_V 11 0x271428509c40a5826f829301b90a749c3c282010e09c90a28a32429e9c400af44e482bc011a) (_E (_v 8) 135 (_V 11 0x10501170115011301100102010d01090101023e103d) (_E (_v 10) 17 (_V 11 0x271428509c40a5826f829301b90a749c3c282010e09c90a28a32429e9c400afc4e482be011a) (_E (_v 8) 143 (_V 11 0x10501170115011301100102010d010901010240103f) (_E (_v 10) 18 (_V 11 0x271428509c40a5826f829301b90a749c3c282010e09c90a28a32429e9c400b044e482c0011a) (_E (_v 8) 151 (_V 11 0x10501170115011301100102010d0109010102421041) (_E (_v 10) 19 (_V 11 0x271428509c40a5826f829301b90a749c3c282010e09c90a28a32429e9c400b0c4e482c2011a) (_E (_v 8) 159 (_V 11 0x10501170115011301100102010d0109010102441043) (_E (_v 10) 20 (_V 11 0x271428509c40a5826f829301b90a749c3c282010e09c90a28a32429e9c400b144e482c4011a) (_E (_v 8) 167 (_V 11 0x10501170115011301100102010d0109010102461045) (_E (_v 10) 21 (_V 11 0x271428509c40a5826f829301b90a749c3c282010e09c90a28a32429e9c400b1c4e482c6011a) (_E (_v 8) 175 (_V 11 0x10501170115011301100102010d0109010102481047) (_E (_v 10) 22 (_V 11 0x271428509c40a5826f829301b90a749c3c282010e09c90a28a32429e9c400b244e482c8011a) (_E (_v 8) 183 (_V 11 0x10501170115011301100102010d01090101024a1049) (_E (_v 10) 23 (_V 11 0x271428509c40a5826f829301b90a749c3c282010e09c90a28a32429e9c400b2c4e482ca011a) (_E (_v 8) 191 (_V 11 0x10501170115011301100102010d01090101024c104b) (_E (_v 10) 24 (_V 11 0x271428509c40a5826f829301b90a749c3c282010e09c90a28a32429e9c400b344e482cc011a) (_E (_v 8) 199 (_V 11 0x10501170115011301100102010d01090101024e104d) (_E (_v 10) 25 (_V 11 0x271428509c40a5826f829301b90a749c3c282010e09c90a28a32429e9c400b3c4e482ce011a) (_V 10 0x4e38285051709c90a544e1c29308100a409c3c28209c80a347c0029e504f011a))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (_J 11 (_V 10 0x271029513870a4c2040290138e0a3c9c3c28209c30a344e2428b13890a207c00280011a) (_J 17 (_V 9 0xf542860be40a10271029513870a4c5eec291011009c30a342f7c29b011a) (_V 9 0x328e0a19117029588b10a4c8f1829147380a411cc428244550a348e8c29b071a)))))) (_J 21 (_J 19 (_E (_v 8) (-1) (_V 4 0x10401030109021b) (_J 11 (_V 10 0x2df82863a950a0c753029547350a4c8eb82901d490a34ea9c28b3aa70a211ce0280031a) (_J 11 (_J 20 (_V 11 0x9c40a542ddc294270f0a4c2df828f09c30a34042c4e1c28a010827100a009c3829b011a) (_J 20 (_E (_v 8) 0 (_V 4 0x10301140109021c) (_V 11 0xb770a0c2710295270f0a4c2df828f09c30a34042c204028a010827100a00408029c011a)) (_J 20 (_V 11 0x27102950b770a509c3c293070f09c30a34042c4e1c28a010832870a009c3829b011a) (_J 20 (_E (_v 8) 0 (_V 7 0x10301140113010f01090101021c) (_V 11 0xb770a0c2710295270f0a4c2df828f09c30a34042c204028a010827100a00408029c011a)) (_V 6 0x1140113010f010b01080101))))) (_E (_v 2) 0 (_V 9 0xb7e0a188eb82841d4c0a551cd42931d490a345be428b47380a00ea5429d031a) (_E (_v 4) 0 (_V 8 0x1060313011c010a0701031e011d021b) (_V 10 0x2ddc28309c40a549c3c29309c30a342df428b08100a28ca382800b7e0a78408029b011a)))))) (_J 11 (_V 10 0x2df82861d4c0a54ea5429323ae0a411cd42821d490a34ea9c28b3aa70a211ce0280031a) (_J 11 (_J 17 (_V 10 0x8100a10271029513870a4c9c3c2910b7e0a3c270c28d010b01080100011a) (_V 10 0x271029513870a4c2df829b138e0a449c3c28209c30a34042c0420ca38280011a)) (_J 17 (_V 9 0x2df828623ae0a1075302953a950a4d1cd42911d490a345be428b0300031a) (_V 9 0xb7e0a1875302953a950a4c8eb829147350a08752428d16f90a2d1ce0280031a))))) (_J 19 (_E (_v 8) (-1) (_V 4 0x10401030109021b) (_J 11 (_E (_v 2) 0 (_V 10 0x2df82861d4c0a551cd429323ae0a40752428d0f0b0f0847380a00ea5429c031a) (_E (_v 8) 7 (_V 6 0x1030110010b01090108021d) (_J 12 (_V 10 0x2df82861d3a0a0d1cd429306530a40752428d1d4c0a30756c28a47380a00ead829d031a) (_J 12 (_V 10 0x2df82863a950a0d1cd429323ae0a40752428d1d5b0a30eb142881d4c0a1d1ce0280031a) (_J 12 (_V 3 0x10c010b0408) (_J 12 (_V 3 0x11e010b0208) (_E (_v 4) 0 (_E (_v 10) 0 (_V 11 0xca3828644320a0d117029647310a4c99fc290070e447f0a281117003a047380a7e23f829d071a) (_E (_v 11) (-1) (_V 5 0x10301180110010b0221) (_V 8 0x10601190313011e0701031f011c0221))) (_E (_v 5) (-1) (_E (_v 10) 1 (_V 11 0x26f828309c40a589c3c293010e09c90a28ca3828001b90a80271429f13920a7671002a1011a) (_E (_v 8) 15 (_V 8 0x103011701150110010d010902221021) (_E (_v 10) 2 (_V 11 0x26f828309c40a589c3c293010e09c90a28ca3828001b90a80271429f9c400a8c4e482a2011a) (_E (_v 8) 23 (_V 8 0x103011701150110010d010902241023) (_E (_v 10) 3 (_V 11 0x26f828309c40a589c3c293010e09c90a28ca3828001b90a80271429f9c400a944e482a4011a) (_E (_v 8) 31 (_V 8 0x103011701150110010d010902261025) (_E (_v 10) 4 (_V 11 0x26f828309c40a589c3c293010e09c90a28ca3828001b90a80271429f9c400a9c4e482a6011a) (_E (_v 8) 39 (_V 8 0x103011701150110010d010902281027) (_E (_v 10) 5 (_V 11 0x26f828309c40a589c3c293010e09c90a28ca3828001b90a80271429f9c400aa44e482a8011a) (_E (_v 8) 47 (_V 8 0x103011701150110010d0109022a1029) (_E (_v 10) 6 (_V 11 0x26f828309c40a589c3c293010e09c90a28ca3828001b90a80271429f9c400aac4e482aa011a) (_E (_v 8) 55 (_V 8 0x103011701150110010d0109022c102b) (_E (_v 10) 7 (_V 11 0x26f828309c40a589c3c293010e09c90a28ca3828001b90a80271429f9c400ab44e482ac011a) (_E (_v 8) 63 (_V 8 0x103011701150110010d0109022e102d) (_E (_v 10) 8 (_V 11 0x26f828309c40a589c3c293010e09c90a28ca3828001b90a80271429f9c400abc4e482ae011a) (_E (_v 8) 71 (_V 8 0x103011701150110010d01090230102f) (_E (_v 10) 9 (_V 11 0x26f828309c40a589c3c293010e09c90a28ca3828001b90a80271429f9c400ac44e482b0011a) (_E (_v 8) 79 (_V 8 0x103011701150110010d010902321031) (_E (_v 10) 10 (_V 11 0x26f828309c40a589c3c293010e09c90a28ca3828001b90a80271429f9c400acc4e482b2011a) (_E (_v 8) 87 (_V 8 0x103011701150110010d010902341033) (_E (_v 10) 11 (_V 11 0x26f828309c40a589c3c293010e09c90a28ca3828001b90a80271429f9c400ad44e482b4011a) (_E (_v 8) 95 (_V 8 0x103011701150110010d010902361035) (_E (_v 10) 12 (_V 11 0x26f828309c40a589c3c293010e09c90a28ca3828001b90a80271429f9c400adc4e482b6011a) (_E (_v 8) 103 (_V 8 0x103011701150110010d010902381037) (_E (_v 10) 13 (_V 11 0x26f828309c40a589c3c293010e09c90a28ca3828001b90a80271429f9c400ae44e482b8011a) (_E (_v 8) 111 (_V 8 0x103011701150110010d0109023a1039) (_E (_v 10) 14 (_V 11 0x26f828309c40a589c3c293010e09c90a28ca3828001b90a80271429f9c400aec4e482ba011a) (_E (_v 8) 119 (_V 8 0x103011701150110010d0109023c103b) (_E (_v 10) 15 (_V 11 0x26f828309c40a589c3c293010e09c90a28ca3828001b90a80271429f9c400af44e482bc011a) (_E (_v 8) 127 (_V 8 0x103011701150110010d0109023e103d) (_E (_v 10) 16 (_V 11 0x26f828309c40a589c3c293010e09c90a28ca3828001b90a80271429f9c400afc4e482be011a) (_E (_v 8) 135 (_V 8 0x103011701150110010d01090240103f) (_E (_v 10) 17 (_V 11 0x26f828309c40a589c3c293010e09c90a28ca3828001b90a80271429f9c400b044e482c0011a) (_E (_v 8) 143 (_V 8 0x103011701150110010d010902421041) (_E (_v 10) 18 (_V 11 0x26f828309c40a589c3c293010e09c90a28ca3828001b90a80271429f9c400b0c4e482c2011a) (_E (_v 8) 151 (_V 8 0x103011701150110010d010902441043) (_E (_v 10) 19 (_V 11 0x26f828309c40a589c3c293010e09c90a28ca3828001b90a80271429f9c400b144e482c4011a) (_E (_v 8) 159 (_V 8 0x103011701150110010d010902461045) (_E (_v 10) 20 (_V 11 0x26f828309c40a589c3c293010e09c90a28ca3828001b90a80271429f9c400b1c4e482c6011a) (_E (_v 8) 167 (_V 8 0x103011701150110010d010902481047) (_E (_v 10) 21 (_V 11 0x26f828309c40a589c3c293010e09c90a28ca3828001b90a80271429f9c400b244e482c8011a) (_E (_v 8) 175 (_V 8 0x103011701150110010d0109024a1049) (_E (_v 10) 22 (_V 11 0x26f828309c40a589c3c293010e09c90a28ca3828001b90a80271429f9c400b2c4e482ca011a) (_E (_v 8) 183 (_V 8 0x103011701150110010d0109024c104b) (_E (_v 10) 23 (_V 11 0x26f828309c40a589c3c293010e09c90a28ca3828001b90a80271429f9c400b344e482cc011a) (_E (_v 8) 191 (_V 8 0x103011701150110010d0109024e104d) (_E (_v 10) 24 (_V 11 0x26f828309c40a589c3c293010e09c90a28ca3828001b90a80271429f9c400b3c4e482ce011a) (_E (_v 8) 199 (_V 8 0x103011701150110010d01090250104f) (_E (_v 10) 25 (_V 11 0x26f828309c40a589c3c293010e09c90a28ca3828001b90a80271429f9c400b444e482d0011a) (_V 10 0x4e1c283051709c90a549c3c29308100a40272028d328e0a002df829f5051011a)))))))))))))))))))))))))))))))))))))))))))))))))) (_V 10 0x4e0828309c40a549c3c29309c30a341428ca38280080b0a804e2429f0a1d011a))))))))) (_J 11 (_V 10 0x204028413870a0c2710295270f0a4c2df828f09c30a344e2428b13890a209c40280011a) (_E (_v 2) 0 (_V 9 0x2df82860f041d4c0a551cd4293239f0a40752428d47380a00ea5429d031a) (_E (_v 4) 0 (_V 8 0x1060313011c010a0701031e011d021b) (_V 10 0x2ddc28309c40a549c3c29309c30a34202c29c08100a28ca382800b7e0a78408029b011a)))))) (_J 17 (_V 9 0xb7e0a183c1075302953a950a4d1cd4291239f0a40752428d0300031a) (_J 11 (_E (_v 0) 0 (_J 18 (_V 10 0xb7e0a1875302953a950a4d1cd429223ae0a40752428d0f0b0f080300031a) (_J 18 (_V 10 0x270f0a189c402954e1c0a4d1cd42921a10270c0a34502c50211cc429c041a) (_E (_v 1) 0 (_V 10 0x271029513870a4c4e382920b7e0a6c270c28d050b05080b7f0a009c3c29d011a) (_E (_v 8) 8 (_V 6 0x1130112010b01090108021e) (_J 12 (_V 10 0x2df82861d3a0a4c194c29247350a08752428d1d4c0a30756c28a47380a00ead829e031a) (_J 12 (_V 10 0x2df82863a950a4c8eb829247350a08752428d1d5b0a30eb142881d4c0a1d1ce0280031a) (_J 12 (_V 3 0x10c010b0408) (_J 12 (_V 3 0x11f010b0208) (_E (_v 4) 1 (_V 5 0x1060112041d031c0320) (_E (_v 5) (-1) (_E (_v 10) 1 (_V 11 0x271029609be0a4c9c3c282010e09c90a28ca3828013920a7a71002a201b90a8427142a0011a) (_E (_v 8) 16 (_V 8 0x117011501130112010d010902231022) (_E (_v 10) 2 (_V 11 0x271029609be0a4c9c3c282010e09c90a28ca382809c400a904e482a301b90a8427142a0011a) (_E (_v 8) 24 (_V 8 0x117011501130112010d010902251024) (_E (_v 10) 3 (_V 11 0x271029609be0a4c9c3c282010e09c90a28ca382809c400a984e482a501b90a8427142a0011a) (_E (_v 8) 32 (_V 8 0x117011501130112010d010902271026) (_E (_v 10) 4 (_V 11 0x271029609be0a4c9c3c282010e09c90a28ca382809c400aa04e482a701b90a8427142a0011a) (_E (_v 8) 40 (_V 8 0x117011501130112010d010902291028) (_E (_v 10) 5 (_V 11 0x271029609be0a4c9c3c282010e09c90a28ca382809c400aa84e482a901b90a8427142a0011a) (_E (_v 8) 48 (_V 8 0x117011501130112010d0109022b102a) (_E (_v 10) 6 (_V 11 0x271029609be0a4c9c3c282010e09c90a28ca382809c400ab04e482ab01b90a8427142a0011a) (_E (_v 8) 56 (_V 8 0x117011501130112010d0109022d102c) (_E (_v 10) 7 (_V 11 0x271029609be0a4c9c3c282010e09c90a28ca382809c400ab84e482ad01b90a8427142a0011a) (_E (_v 8) 64 (_V 8 0x117011501130112010d0109022f102e) (_E (_v 10) 8 (_V 11 0x271029609be0a4c9c3c282010e09c90a28ca382809c400ac04e482af01b90a8427142a0011a) (_E (_v 8) 72 (_V 8 0x117011501130112010d010902311030) (_E (_v 10) 9 (_V 11 0x271029609be0a4c9c3c282010e09c90a28ca382809c400ac84e482b101b90a8427142a0011a) (_E (_v 8) 80 (_V 8 0x117011501130112010d010902331032) (_E (_v 10) 10 (_V 11 0x271029609be0a4c9c3c282010e09c90a28ca382809c400ad04e482b301b90a8427142a0011a) (_E (_v 8) 88 (_V 8 0x117011501130112010d010902351034) (_E (_v 10) 11 (_V 11 0x271029609be0a4c9c3c282010e09c90a28ca382809c400ad84e482b501b90a8427142a0011a) (_E (_v 8) 96 (_V 8 0x117011501130112010d010902371036) (_E (_v 10) 12 (_V 11 0x271029609be0a4c9c3c282010e09c90a28ca382809c400ae04e482b701b90a8427142a0011a) (_E (_v 8) 104 (_V 8 0x117011501130112010d010902391038) (_E (_v 10) 13 (_V 11 0x271029609be0a4c9c3c282010e09c90a28ca382809c400ae84e482b901b90a8427142a0011a) (_E (_v 8) 112 (_V 8 0x117011501130112010d0109023b103a) (_E (_v 10) 14 (_V 11 0x271029609be0a4c9c3c282010e09c90a28ca382809c400af04e482bb01b90a8427142a0011a) (_E (_v 8) 120 (_V 8 0x117011501130112010d0109023d103c) (_E (_v 10) 15 (_V 11 0x271029609be0a4c9c3c282010e09c90a28ca382809c400af84e482bd01b90a8427142a0011a) (_E (_v 8) 128 (_V 8 0x117011501130112010d0109023f103e) (_E (_v 10) 16 (_V 11 0x271029609be0a4c9c3c282010e09c90a28ca382809c400b004e482bf01b90a8427142a0011a) (_E (_v 8) 136 (_V 8 0x117011501130112010d010902411040) (_E (_v 10) 17 (_V 11 0x271029609be0a4c9c3c282010e09c90a28ca382809c400b084e482c101b90a8427142a0011a) (_E (_v 8) 144 (_V 8 0x117011501130112010d010902431042) (_E (_v 10) 18 (_V 11 0x271029609be0a4c9c3c282010e09c90a28ca382809c400b104e482c301b90a8427142a0011a) (_E (_v 8) 152 (_V 8 0x117011501130112010d010902451044) (_E (_v 10) 19 (_V 11 0x271029609be0a4c9c3c282010e09c90a28ca382809c400b184e482c501b90a8427142a0011a) (_E (_v 8) 160 (_V 8 0x117011501130112010d010902471046) (_E (_v 10) 20 (_V 11 0x271029609be0a4c9c3c282010e09c90a28ca382809c400b204e482c701b90a8427142a0011a) (_E (_v 8) 168 (_V 8 0x117011501130112010d010902491048) (_E (_v 10) 21 (_V 11 0x271029609be0a4c9c3c282010e09c90a28ca382809c400b284e482c901b90a8427142a0011a) (_E (_v 8) 176 (_V 8 0x117011501130112010d0109024b104a) (_E (_v 10) 22 (_V 11 0x271029609be0a4c9c3c282010e09c90a28ca382809c400b304e482cb01b90a8427142a0011a) (_E (_v 8) 184 (_V 8 0x117011501130112010d0109024d104c) (_E (_v 10) 23 (_V 11 0x271029609be0a4c9c3c282010e09c90a28ca382809c400b384e482cd01b90a8427142a0011a) (_E (_v 8) 192 (_V 8 0x117011501130112010d0109024f104e) (_E (_v 10) 24 (_V 11 0x271029609be0a4c9c3c282010e09c90a28ca382809c400b404e482cf01b90a8427142a0011a) (_E (_v 8) 200 (_V 8 0x117011501130112010d010902511050) (_E (_v 10) 25 (_V 11 0x271029609be0a4c9c3c282010e09c90a28ca382809c400b484e482d101b90a8427142a0011a) (_V 10 0x145c272429513870a4c2040292270f0a08272028d328e0a0141482df82a0011a)))))))))))))))))))))))))))))))))))))))))))))))))) (_V 10 0xca38286445c0a56223829347310a09115428d230a461e6adb0a848e8c2a0071a))))))))))) (_V 10 0x271029513870a4c2df829b138e0a409c3c28209c30a34142c1420ca3829c011a)) (_J 11 (_V 10 0x271029513870a4c2df829b138e0a449c3c28209c30a344e2428b13890a20ca38280011a) (_V 9 0xb7e0a1875302953a950a4c8eb829147350a08752428d239f0a711ce0280031a))))))) 27 ⟨⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr2,⟨rr4,rr5⟩⟩⟩,⟨⟨rr6,rr7⟩,⟨rr11,⟨rr12,rr13.1⟩⟩⟩⟩,⟨⟨⟨rr13.2,rr17⟩,⟨rr18,⟨rr19.1,rr19.2⟩⟩⟩,⟨⟨rr20,rr21⟩,⟨rr22,⟨rr23,rr24⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr25,rr26⟩,⟨rr27.1,⟨rr27.2,rr28.1⟩⟩⟩,⟨⟨rr28.2,bad⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩,⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g := by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:16 ≤ ((2:ℤ)^l) := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 16*((k-r+w)/16) ∧ 16*((k-r+w)/16) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*16*(g/128) ∧ 8*16*(g/128) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 16*(((2:ℤ)^l*D)/16) ∧ 16*(((2:ℤ)^l*D)/16) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:g ≤ r := by clear * - gr ii iv vn eu en;omega
  have rr22:2*g ≤ w+r ∨ 2*g-i ≤ r := by clear * - far ii iv vn eu en;omega
  have rr23:5*g ≤ 4*r ∨ 2*g ≤ w+r := by clear * - fd ii iv vn eu en;omega
  have rr24:w ≤ r+i ∨ w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wf ii iv vn eu en;omega
  have rr25:w ≤ 2*r+i := by clear * - wc ii iv vn eu en;omega
  have rr26:g-((2:ℤ)^l*D) ≤ 16*((g-(2:ℤ)^l*D)/16) ∧ 16*((g-(2:ℤ)^l*D)/16) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr27:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  by_contra! hn
  have bad:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2499)*g+(2943)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0 := by clear * - hn;omega
  obtain rr22|rr22 := rr22
  ·linarith only[bad,rr11,rr12,rr19,rr2,rr20,rr21,rr22,rr4,rr7]
  ·linarith only[bad,rr11,rr12,rr19,rr2,rr20,rr22,rr4,rr6,rr7]
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:16 ≤ ((2:ℤ)^l) := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 16*((k-r+w)/16) ∧ 16*((k-r+w)/16) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*16*(g/128) ∧ 8*16*(g/128) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 16*(((2:ℤ)^l*D)/16) ∧ 16*(((2:ℤ)^l*D)/16) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:k ≤ r-w ∧ r-w ≤ k := by clear * - kn ii iv vn eu en;omega
  have rr22:g-((2:ℤ)^l*D) ≤ r+i := by clear * - lg ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 2 ≤ r := by clear * - vr ii iv vn eu en;omega
  have rr24:g-((2:ℤ)^l*D) ≤ 16*((g-(2:ℤ)^l*D)/16) ∧ 16*((g-(2:ℤ)^l*D)/16) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr25:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr26:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  by_contra! hn
  have bad:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2499)*g+(2943)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (v))) (_B 3 (_L (e)) (_B 4 (_L (r)) (_L (k))))) (_B 8 (_B 6 (_L (w)) (_B 7 (_L (((2:ℤ)^l))) (_L ((r-e)/2)))) (_B 9 (_L (g)) (_B 10 (_L (((2:ℤ)^l*D))) (_L ((g-((2:ℤ)^l*D))/16)))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_a (_v 0) (_v 1)) (_n 1))))) (_B 4 (_L (_le (_v 2) (_n 1))) (_B 5 (_L (_le (_n 0) (_v 3))) (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 4)) (_v 5))))))) (_B 9 (_B 7 (_L (_le (_n 16) (_v 6))) (_B 8 (_L (_le (_s (_v 3) (_v 2)) (_m 2 (_v 7)))) (_L (_le (_m 2 (_v 7)) (_s (_v 3) (_v 2)))))) (_B 10 (_L (_le (_m 8 (_v 6)) (_v 8))) (_B 11 (_L (_le (_v 1) (_v 2))) (_L (_le (_v 4) (_s (_v 3) (_v 5)))))))) (_B 18 (_B 15 (_B 13 (_L (_le (_s (_v 3) (_v 5)) (_v 4))) (_B 14 (_L (_le (_s (_v 8) (_v 9)) (_a (_v 3) (_v 0)))) (_L (_al (_le (_v 1) (_n 0)) (_le (_n 2) (_v 3)))))) (_B 16 (_L (_le (_s (_v 8) (_v 9)) (_m 16 (_v 10)))) (_B 17 (_L (_le (_m 16 (_v 10)) (_s (_v 8) (_v 9)))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2501 (_v 4))) (_m 2505 (_v 3))) (_m (-4999) (_v 2))) (_m (-441) (_v 5))) (_m (-2499) (_v 8))) (_m 2943 (_v 0))) (_m (-9999) (_v 1))) (_m 2500 (_v 9))) (_n 0)))))) (_B 21 (_B 19 (_L _0) (_B 20 (_L _0) (_L _0))) (_B 22 (_L _0) (_B 23 (_L _0) (_L _0)))))) (_E (_v 7) (-1) (_V 4 0x104010301070212) (_E (_v 10) 0 (_J 14 (_E (_v 2) 0 (_V 11 0x2df828523ab0a10752428f47350a380c34194c28c030918063a950a500752403930311) (_E (_v 4) (-1) (_V 8 0x105010c030201080701031501140212) (_E (_v 0) 0 (_E (_v 4) 0 (_V 8 0x105010c010804010317031601140212) (_V 12 0x2ddc28309c40a3c9c3c28e01b90a2c0424204028808060b7f0a002df82979c400a4c40802920111)) (_V 12 0x2ddc28309c40a3c9c3c28e01b90a2c0424204028808060b7f0a582df82959c400a4c40802920111)))) (_E (_v 0) 0 (_E (_v 1) 0 (_V 11 0x2df82853a950a0c753028f23ae0a38194c28c03091806030047350a540753003930311) (_E (_v 7) 0 (_V 4 0x103010e01070216) (_E (_v 4) 2 (_V 8 0x105010c010a01080317021605150314) (_V 12 0xca1828309c40a3c06e428b270f0a280424204028808060b7f0a002df829710200a5a71002930111)))) (_V 11 0xb7e0a14ea542831d4c0a3c8eb828e06530a311cd42820309180647380a500753003930311))) (_E (_v 0) 0 (_E (_v 1) 0 (_V 11 0xb7e0a14ea5428306620a408eb828d06530a300c2460191cd429523ab0a5198802930311) (_E (_v 7) 7 (_V 7 0x1030110010d0107021601141013) (_E (_v 10) 1 (_V 12 0x2df828516e70a0c753028f06530a311cd4282030923ae0a2060191ce028001d4c00e5d1d702960311) (_V 11 0xb7e0a14ea5428306620a408eb828d06530a311cd428203091806238a0a0198802970311)))) (_V 11 0xb7e0a14ea5428306620a408eb828d06530a311cd428203091806238a0a5198802930311)))) 18 ⟨⟨⟨⟨rr0,⟨rr1,rr2⟩⟩,⟨rr4,⟨rr5,rr7⟩⟩⟩,⟨⟨rr12,⟨rr13.1,rr13.2⟩⟩,⟨rr19,⟨rr20,rr21.1⟩⟩⟩⟩,⟨⟨⟨rr21.2,⟨rr22,rr23⟩⟩,⟨rr24.1,⟨rr24.2,bad⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have step2:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 1*(2:ℤ)^l ∨ 3*(2:ℤ)^l ≤ k-r+w := by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩ := parity ngt
    rcases lt_or_ge p 1 with pp|pp
    ·right;left;have mul := mul_le_mul_of_nonneg_left (show p ≤ 0 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul := mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step4:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 3*(2:ℤ)^l ∨ 5*(2:ℤ)^l ≤ k-r+w := by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩ := parity ngt
    rcases lt_or_ge p 2 with pp|pp
    ·right;left;have mul := mul_le_mul_of_nonneg_left (show p ≤ 1 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul := mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step6:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 5*(2:ℤ)^l ∨ 7*(2:ℤ)^l ≤ k-r+w := by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩ := parity ngt
    rcases lt_or_ge p 3 with pp|pp
    ·right;left;have mul := mul_le_mul_of_nonneg_left (show p ≤ 2 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul := mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step8:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 7*(2:ℤ)^l ∨ 9*(2:ℤ)^l ≤ k-r+w := by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩ := parity ngt
    rcases lt_or_ge p 4 with pp|pp
    ·right;left;have mul := mul_le_mul_of_nonneg_left (show p ≤ 3 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul := mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step10:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 9*(2:ℤ)^l ∨ 11*(2:ℤ)^l ≤ k-r+w := by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩ := parity ngt
    rcases lt_or_ge p 5 with pp|pp
    ·right;left;have mul := mul_le_mul_of_nonneg_left (show p ≤ 4 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul := mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step12:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 11*(2:ℤ)^l ∨ 13*(2:ℤ)^l ≤ k-r+w := by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩ := parity ngt
    rcases lt_or_ge p 6 with pp|pp
    ·right;left;have mul := mul_le_mul_of_nonneg_left (show p ≤ 5 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul := mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step14:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 13*(2:ℤ)^l ∨ 15*(2:ℤ)^l ≤ k-r+w := by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩ := parity ngt
    rcases lt_or_ge p 7 with pp|pp
    ·right;left;have mul := mul_le_mul_of_nonneg_left (show p ≤ 6 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul := mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step16:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 15*(2:ℤ)^l ∨ 17*(2:ℤ)^l ≤ k-r+w := by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩ := parity ngt
    rcases lt_or_ge p 8 with pp|pp
    ·right;left;have mul := mul_le_mul_of_nonneg_left (show p ≤ 7 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul := mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have gap75:g ≤ 8*(2:ℤ)^l ∨ 16*(2:ℤ)^l ≤ g := by
    rcases le_or_gt g (8*(2:ℤ)^l) with e0|e0
    ·exact Or.inl e0
    right
    have v75 := Int.le_of_dvd (sub_pos.mpr e0) (dvd_sub gg dvd_rfl)
    omega
  have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:16 ≤ ((2:ℤ)^l) := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 16*((k-r+w)/16) ∧ 16*((k-r+w)/16) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*16*(g/128) ∧ 8*16*(g/128) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 16*(((2:ℤ)^l*D)/16) ∧ 16*(((2:ℤ)^l*D)/16) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wm ii iv vn eu en;omega
  have rr22:w ≤ 2*r+i-4*v := by clear * - wv ii iv vn eu en;omega
  have rr23:5*w ≤ 4*g+4*r-2*e+5*i+2 := by clear * - wp ii iv vn eu en;omega
  have rr24:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a := by clear * - va ii iv vn eu en;omega
  have rr25:g-((2:ℤ)^l*D) ≤ 16*((g-(2:ℤ)^l*D)/16) ∧ 16*((g-(2:ℤ)^l*D)/16) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr26:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ 1*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w := by clear * - step2 ii iv vn eu en;omega
  have rr29:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ 3*((2:ℤ)^l) ∨ 5*((2:ℤ)^l) ≤ k-r+w := by clear * - step4 ii iv vn eu en;omega
  have rr30:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ 5*((2:ℤ)^l) ∨ 7*((2:ℤ)^l) ≤ k-r+w := by clear * - step6 ii iv vn eu en;omega
  have rr31:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ 7*((2:ℤ)^l) ∨ 9*((2:ℤ)^l) ≤ k-r+w := by clear * - step8 ii iv vn eu en;omega
  have rr32:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ 9*((2:ℤ)^l) ∨ 11*((2:ℤ)^l) ≤ k-r+w := by clear * - step10 ii iv vn eu en;omega
  have rr33:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ 11*((2:ℤ)^l) ∨ 13*((2:ℤ)^l) ≤ k-r+w := by clear * - step12 ii iv vn eu en;omega
  have rr34:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ 13*((2:ℤ)^l) ∨ 15*((2:ℤ)^l) ≤ k-r+w := by clear * - step14 ii iv vn eu en;omega
  have rr35:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ 15*((2:ℤ)^l) ∨ 17*((2:ℤ)^l) ≤ k-r+w := by clear * - step16 ii iv vn eu en;omega
  have rr36:g ≤ 8*((2:ℤ)^l) ∨ 16*((2:ℤ)^l) ≤ g := by clear * - gap75 ii iv vn eu en;omega
  by_contra! hn
  have bad:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2499)*g+(2943)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (v))) (_B 3 (_L (e)) (_B 4 (_L (k)) (_L (w))))) (_B 7 (_B 6 (_L (a)) (_L (((2:ℤ)^l)))) (_B 8 (_L (((2:ℤ)^l*D))) (_B 9 (_L (g)) (_L (r)))))) (_B 8 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_a (_v 0) (_v 1)) (_n 1)))) (_B 3 (_L (_le (_v 2) (_n 1))) (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 3)) (_v 4)))))) (_B 6 (_B 5 (_L (_le (_n 0) (_v 5))) (_L (_le (_g (_v 6)) (_v 7)))) (_B 7 (_L (_le (_n 16) (_v 6))) (_L (_le (_m 8 (_v 6)) (_v 8)))))) (_B 12 (_B 10 (_B 9 (_L (_le (_v 4) (_s (_a (_m 2 (_v 8)) (_v 5)) (_v 9)))) (_L (_le (_s (_a (_m 2 (_v 8)) (_v 5)) (_v 9)) (_v 4)))) (_B 11 (_L (_le (_v 4) (_s (_a (_m 2 (_v 9)) (_v 0)) (_m 4 (_v 1))))) (_L (_le (_m 5 (_v 4)) (_a (_a (_s (_a (_m 4 (_v 8)) (_m 4 (_v 9))) (_m 2 (_v 2))) (_m 5 (_v 0))) (_n 2)))))) (_B 14 (_B 13 (_L (_al (_le (_v 1) (_n 0)) (_bo (_le (_v 5) (_n 1)) (_le (_n 1) (_v 5))))) (_L (_al (_le (_n 0) (_v 7)) (_al (_le (_a (_s (_v 3) (_v 9)) (_v 4)) (_m 9 (_v 6))) (_le (_m 11 (_v 6)) (_a (_s (_v 3) (_v 9)) (_v 4))))))) (_B 15 (_L (_al (_le (_v 8) (_m 8 (_v 6))) (_le (_m 16 (_v 6)) (_v 8)))) (_B 16 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2501 (_v 3))) (_m 2505 (_v 9))) (_m (-4999) (_v 2))) (_m (-441) (_v 4))) (_m (-2499) (_v 8))) (_m 2943 (_v 0))) (_m (-9999) (_v 1))) (_m 2500 (_v 7))) (_n 0))) (_L _0)))))) (_J 13 (_V 11 0x1d4f0a0dd4a82823a980a3434fc28a20380a25008828105de0a1cbbc028620380a107fc0280060f) (_J 13 (_V 11 0x1f0c0a0d868c2820d3f0a348eb8289471b0a045a342870c5d0a18c35028523ae0a108dc8280050f) (_J 14 (_J 12 (_V 10 0x37270a08909428e1d4f0a34364428c01b70a2c679c28a03f10a1875302850300030f) (_V 11 0x2b0f60e0806c6f038e015fb40e346c8828c07030a2c057e1c38a1b220a20bd30286015f900e146d18280240f)) (_V 11 0x1d4f0a0dd4a828205de0a3834fc28a20380a25008828123480a18ea6028520380a107fc0280060f)))) 16 ⟨⟨⟨⟨rr0,rr2⟩,⟨rr4,rr7⟩⟩,⟨⟨rr10,rr11⟩,⟨rr12,rr19⟩⟩⟩,⟨⟨⟨rr21.1,rr21.2⟩,⟨rr22,rr23⟩⟩,⟨⟨rr24,rr32⟩,⟨rr36,⟨bad,_r0⟩⟩⟩⟩⟩ (by decide +kernel)

def T75L302 : ueU  :=  ⟨2501,2505,-4999,-441,-2500,6551,-9999,2500,0⟩
theorem T75gL302 {j l:ℕ} (lj:l+3 ≤ j) (hl:4 ≤ l) : T75L302.Good72 0 j l  :=  by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩ := u4V ft lj
 have pd:16∣(2:ℤ)^l := show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l := dvd_trans (by decide : (2:ℤ)∣16) pd
 have gd:128∣g := (mul_dvd_mul_left 8 pd).trans gg
 have td := pd.trans tt
 have ds := pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g := fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0)  :=  (ng hn).1
 have lh:(16:ℤ) ≤ 2^l := show (2:ℤ)^4 ≤ 2^l from pow_le_pow_right₀ (by decide) hl
 have parity (hn:(2:ℤ)^l*D<0)  :=  (ng hn).2
 have cs := ft.cases
 have an := ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩ := ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L302,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd := node g0
  have sh := sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:16 ≤ ((2:ℤ)^l) := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 16*((k-r+w)/16) ∧ 16*((k-r+w)/16) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*16*(g/128) ∧ 8*16*(g/128) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 16*(((2:ℤ)^l*D)/16) ∧ 16*(((2:ℤ)^l*D)/16) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:g ≤ 0 ∧ 0 ≤ g := by clear * - g0 ii iv vn eu en;omega
  have rr20:w ≤ r+i := by clear * - wi ii iv vn eu en;omega
  have rr21:0 ≤ w ∨ -w ≤ k := by clear * - zero ii iv vn eu en;omega
  have rr22:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0 := by clear * - z3 ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k := by clear * - z3 ii iv vn eu en;omega
  have rr24:i+v ≤ 0 ∨ e ≤ 0 := by clear * - nd ii iv vn eu en;omega
  have rr25:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w ∨ k ≤ 1 := by clear * - sh ii iv vn eu en;omega
  have rr26:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D) := by clear * - zl ii iv vn eu en;omega
  have rr27:g-((2:ℤ)^l*D) ≤ 16*((g-(2:ℤ)^l*D)/16) ∧ 16*((g-(2:ℤ)^l*D)/16) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr28:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  by_contra! hn
  have bad:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2500)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0 := by clear * - hn g0;omega
  exact _go 120 (_B 6 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (v)) (_L (e)))) (_B 4 (_L (r)) (_B 5 (_L (k)) (_L (w))))) (_B 9 (_B 7 (_L (((2:ℤ)^l))) (_B 8 (_L (((2:ℤ)^l*D))) (_L ((r-e)/2)))) (_B 10 (_L (g)) (_B 11 (_L ((g-((2:ℤ)^l*D))/16)) (_L ((r-((2:ℤ)^l)-e)/2)))))) (_B 41 (_B 20 (_B 10 (_B 5 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_v 1)))) (_B 3 (_L (_le (_a (_v 0) (_v 1)) (_n 1))) (_B 4 (_L (_le (_v 2) (_n 1))) (_L (_le (_n 0) (_v 3)))))) (_B 7 (_B 6 (_L (_le (_n 0) (_a (_v 4) (_v 0)))) (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 4)) (_v 5))))) (_B 8 (_L (_le (_g (_v 6)) (_v 7))) (_B 9 (_L (_le (_n 16) (_v 6))) (_L (_le (_s (_v 3) (_v 2)) (_m 2 (_v 8)))))))) (_B 15 (_B 12 (_B 11 (_L (_le (_m 2 (_v 8)) (_s (_v 3) (_v 2)))) (_L (_al (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_g (_v 6))) (_al (_le (_v 6) (_a (_s (_v 4) (_v 3)) (_v 5))) (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 0)) (_le (_n 0) (_a (_s (_v 4) (_v 3)) (_v 5)))))))) (_B 13 (_L (_al (_le (_n 0) (_v 7)) (_al (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_m (-3) (_v 6))) (_al (_le (_m 3 (_v 6)) (_a (_s (_v 4) (_v 3)) (_v 5))) (_al (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_v 6)) (_le (_v 6) (_a (_s (_v 4) (_v 3)) (_v 5)))) (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_g (_v 6))) (_le (_g (_v 6)) (_a (_s (_v 4) (_v 3)) (_v 5))))))))) (_B 14 (_L (_le (_v 9) (_n 0))) (_L (_le (_n 0) (_v 9)))))) (_B 17 (_B 16 (_L (_le (_v 5) (_a (_v 3) (_v 0)))) (_L (_al (_le (_n 0) (_v 5)) (_le (_g (_v 5)) (_v 4))))) (_B 18 (_L (_al (_le (_v 1) (_n 0)) (_bo (_le (_n 2) (_v 3)) (_le (_v 5) (_n 0))))) (_B 19 (_L (_al (_le (_v 1) (_n 0)) (_al (_le (_n 0) (_v 5)) (_le (_s (_n 1) (_v 5)) (_v 4))))) (_L (_al (_le (_a (_v 0) (_v 1)) (_n 0)) (_le (_v 2) (_n 0))))))))) (_B 30 (_B 25 (_B 22 (_B 21 (_L (_al (_le (_v 3) (_n 0)) (_al (_le (_n 2) (_v 3)) (_al (_le (_v 5) (_n 0)) (_al (_le (_n 2) (_v 5)) (_le (_v 4) (_n 1))))))) (_L (_al (_le (_s (_s (_v 3) (_v 4)) (_v 5)) (_v 7)) (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_v 7))))) (_B 23 (_L (_le (_s (_v 9) (_v 7)) (_m 16 (_v 10)))) (_B 24 (_L (_le (_m 16 (_v 10)) (_s (_v 9) (_v 7)))) (_L (_le (_s (_s (_v 3) (_v 6)) (_v 2)) (_m 2 (_v 11))))))) (_B 27 (_B 26 (_L (_le (_m 2 (_v 11)) (_s (_s (_v 3) (_v 6)) (_v 2)))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2501 (_v 4))) (_m 2505 (_v 3))) (_m (-4999) (_v 2))) (_m (-441) (_v 5))) (_m (-2500) (_v 9))) (_m 6551 (_v 0))) (_m (-9999) (_v 1))) (_m 2500 (_v 7))) (_n 0)))) (_B 28 (_L _0) (_B 29 (_L _0) (_L _0))))) (_B 35 (_B 32 (_B 31 (_L _0) (_L _0)) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0)))) (_B 38 (_B 36 (_L _0) (_B 37 (_L _0) (_L _0))) (_B 39 (_L _0) (_B 40 (_L _0) (_L _0))))))) (_B 62 (_B 51 (_B 46 (_B 43 (_B 42 (_L _0) (_L _0)) (_B 44 (_L _0) (_B 45 (_L _0) (_L _0)))) (_B 48 (_B 47 (_L _0) (_L _0)) (_B 49 (_L _0) (_B 50 (_L _0) (_L _0))))) (_B 56 (_B 53 (_B 52 (_L _0) (_L _0)) (_B 54 (_L _0) (_B 55 (_L _0) (_L _0)))) (_B 59 (_B 57 (_L _0) (_B 58 (_L _0) (_L _0))) (_B 60 (_L _0) (_B 61 (_L _0) (_L _0)))))) (_B 72 (_B 67 (_B 64 (_B 63 (_L _0) (_L _0)) (_B 65 (_L _0) (_B 66 (_L _0) (_L _0)))) (_B 69 (_B 68 (_L _0) (_L _0)) (_B 70 (_L _0) (_B 71 (_L _0) (_L _0))))) (_B 77 (_B 74 (_B 73 (_L _0) (_L _0)) (_B 75 (_L _0) (_B 76 (_L _0) (_L _0)))) (_B 80 (_B 78 (_L _0) (_B 79 (_L _0) (_L _0))) (_B 81 (_L _0) (_B 82 (_L _0) (_L _0)))))))) (_J 16 (_J 21 (_J 19 (_E (_v 8) (-1) (_V 4 0x10401030109021b) (_J 11 (_V 10 0xb46028607960a15868c28330d40a543bac29355680a40c35028d61c10a2d8704288051a) (_J 11 (_J 20 (_V 11 0x9c40a542ddc294270f0a4c2df828f09c40a34042c4e1c28a010835280a009c3829b011a) (_J 20 (_E (_v 8) 0 (_V 4 0x10301140109021c) (_V 11 0xb770a0c2710295270f0a4c2df828f09c40a34042c204028a010835280a00408029c011a)) (_J 20 (_V 11 0x27102950b770a509c3c293070f09c40a34042c4e1c28a0108409f0a009c3829b011a) (_J 20 (_E (_v 8) 0 (_V 7 0x10301140113010f01090101021c) (_V 11 0xb770a0c2710295270f0a4c2df828f09c40a34042c204028a010835280a00408029c011a)) (_V 6 0x1140113010f010b01080101))))) (_E (_v 2) 0 (_V 9 0x40a60a181e58284445c0a543b4429371800a41117028d81450a2e22c429d071a) (_E (_v 4) 0 (_V 8 0x1060313011c010a0701031e011d021b) (_V 10 0x2ddc28309c40a549c3c29309c40a342df428b08100a2902982800b7e0a78408029b011a)))))) (_J 11 (_V 10 0xb46028607960a14c35029561a30a4d55a02900eeb0a08c35028d61c10a2d8704288051a) (_J 11 (_J 17 (_V 10 0x204028409c40a544e1c293270f0a442df828f09c40a34042c04203864280011a) (_V 10 0x271029513870a4c2df829b138e0a449c3c28209c40a34042c04210298280011a)) (_J 17 (_V 9 0x19970a181df02841d4c0a54ea542930ed10a44a92c2901d4c0a34ccac28b031a) (_V 9 0x40a60a19117029588b10a4c1e5829171800a403b44282445c0a36051428b071a))))) (_J 19 (_E (_v 8) (-1) (_V 4 0x10401030109021b) (_J 11 (_E (_v 8) 7 (_V 9 0x105010301130110010b010901080101021c) (_E (_v 2) 0 (_V 10 0xb47428607730a14c3502950ed70a4d555029030d40a346429862829d321c051a) (_J 12 (_V 11 0x40a60a1a046c2830ed10a4dc600290445c0a35117028c3ce90a2c1e5828a3ce90a203cb029c071a) (_J 12 (_V 10 0xb46028607960a15868c2830eeb0a4d55a029030d40a34c3b428c61f30a20c350287051a) (_J 12 (_V 3 0x10c010b0408) (_J 12 (_V 3 0x11e010b0208) (_E (_v 4) 0 (_E (_v 10) 0 (_V 10 0x1029828644320a0d11702960ed10a4cd25c290447f0a281117003a03ce90a7e23f829c071a) (_E (_v 11) (-1) (_V 8 0x1050103011801130110010b01010221) (_V 8 0x10601190313011e0701031f011d0221))) (_V 10 0x4e0828309c40a549c3c293080b0a40271028d050a40a60a004e2429f0a1c011a)))))))) (_J 11 (_V 10 0x204028413870a0c2710295270f0a4c2df828f09c40a344e2428b13890a20d4a0280011a) (_E (_v 2) 0 (_V 9 0x40a60a181e58284445c0a543b4429371800a41117028d07730a7222c429d071a) (_E (_v 4) 0 (_V 8 0x1060313011c010a0701031e011d021b) (_V 10 0x4e0828309c40a549c3c293080b0a40271028d050a40a60a004e2429e0a1b011a)))))) (_J 11 (_E (_v 0) 0 (_V 10 0x270f0a1868149c402954e1c0a4d1d3c29027100a34502c50203bac29b041a) (_V 10 0x4e3828509c40a544e1c29308100a409c3c28209c40a34142c1420b46029b011a)) (_J 11 (_V 10 0x271029513870a4c2040290138e0a3c9c3c28209c40a344e2428b13890a20b460280011a) (_J 17 (_V 9 0x19970a181df02841d4c0a54ea542930ed10a44a92c2901d4c0a341db429b031a) (_V 9 0x40a60a19117029588b10a4c1e5829171800a403b44282445c0a341dcc29b071a)))))) (_J 21 (_J 19 (_E (_v 8) (-1) (_V 4 0x10401030109021b) (_J 11 (_V 10 0x2df82863a950a0c753029547350a4c8eb82901d4c0a34ea9c28b3aa70a21c600280031a) (_J 11 (_J 20 (_V 11 0x9c40a542ddc294270f0a4c2df828f09c40a34042c4e1c28a010835280a009c3829b011a) (_J 20 (_E (_v 8) 0 (_V 4 0x10301140109021c) (_V 11 0xb770a0c2710295270f0a4c2df828f09c40a34042c204028a010835280a00408029c011a)) (_J 20 (_V 11 0x27102950b770a509c3c293070f09c40a34042c4e1c28a0108409f0a009c3829b011a) (_J 20 (_E (_v 8) 0 (_V 7 0x10301140113010f01090101021c) (_V 11 0xb770a0c2710295270f0a4c2df828f09c40a34042c204028a010835280a00408029c011a)) (_V 6 0x1140113010f010b01080101))))) (_E (_v 2) 0 (_V 9 0xb7e0a188eb82841d4c0a551cd42931d4c0a345be428b71800a00ea5429d031a) (_E (_v 4) 0 (_V 8 0x1060313011c010a0701031e011d021b) (_V 10 0x2ddc28309c40a549c3c29309c40a342df428b08100a2902982800b7e0a78408029b011a)))))) (_J 11 (_V 10 0x2df82861d4c0a54ea5429323ae0a411cd42821d4c0a34ea9c28b3aa70a21c600280031a) (_J 11 (_J 17 (_V 10 0x204028409c40a544e1c293270f0a442df828f09c40a34042c04203864280011a) (_V 10 0x271029513870a4c2df829b138e0a449c3c28209c40a34042c04210298280011a)) (_J 17 (_V 9 0xb7e0a188eb82841d4c0a54ea5429347350a44753028d16f90a2ca92c280031a) (_V 9 0xb7e0a1875302953a950a4c8eb829147350a08753028d16f90a2dc600280031a))))) (_J 19 (_E (_v 8) (-1) (_V 4 0x10401030109021b) (_J 11 (_E (_v 2) 0 (_V 10 0x2df82861d4c0a551cd429323ae0a40753028d0f0b0f0871800a00ea5429c031a) (_E (_v 8) 7 (_V 6 0x1030110010b01090108021d) (_J 12 (_V 10 0x2df82861d3a0a0d1cd429306530a40753028d1d4c0a30756c28a71800a00ead829d031a) (_J 12 (_V 10 0x2df82863a950a0d1cd429323ae0a40753028d1d5b0a30eb142881d4c0a1dc600280031a) (_J 12 (_V 3 0x10c010b0408) (_J 12 (_V 3 0x11e010b0208) (_E (_v 4) 0 (_E (_v 10) 0 (_V 10 0x1029828644320a0d11702960ed10a4cd25c290447f0a281117003a071800a7e23f829d071a) (_E (_v 11) (-1) (_V 5 0x10301180110010b0221) (_V 8 0x10601190313011e0701031f011c0221))) (_E (_v 5) (-1) (_E (_v 10) 1 (_V 10 0x26f828309c40a589c3c29309c90a29029828001b90a80271429f13920a7671002a1011a) (_E (_v 8) 15 (_V 8 0x103011701150110010d010902221021) (_E (_v 10) 2 (_V 10 0x26f828309c40a589c3c29309c90a29029828001b90a80271429f9c400a8c4e482a2011a) (_E (_v 8) 23 (_V 8 0x103011701150110010d010902241023) (_E (_v 10) 3 (_V 10 0x26f828309c40a589c3c29309c90a29029828001b90a80271429f9c400a944e482a4011a) (_E (_v 8) 31 (_V 8 0x103011701150110010d010902261025) (_E (_v 10) 4 (_V 10 0x26f828309c40a589c3c29309c90a29029828001b90a80271429f9c400a9c4e482a6011a) (_E (_v 8) 39 (_V 8 0x103011701150110010d010902281027) (_E (_v 10) 5 (_V 10 0x26f828309c40a589c3c29309c90a29029828001b90a80271429f9c400aa44e482a8011a) (_E (_v 8) 47 (_V 8 0x103011701150110010d0109022a1029) (_E (_v 10) 6 (_V 10 0x26f828309c40a589c3c29309c90a29029828001b90a80271429f9c400aac4e482aa011a) (_E (_v 8) 55 (_V 8 0x103011701150110010d0109022c102b) (_E (_v 10) 7 (_V 10 0x26f828309c40a589c3c29309c90a29029828001b90a80271429f9c400ab44e482ac011a) (_E (_v 8) 63 (_V 8 0x103011701150110010d0109022e102d) (_E (_v 10) 8 (_V 10 0x26f828309c40a589c3c29309c90a29029828001b90a80271429f9c400abc4e482ae011a) (_E (_v 8) 71 (_V 8 0x103011701150110010d01090230102f) (_E (_v 10) 9 (_V 10 0x26f828309c40a589c3c29309c90a29029828001b90a80271429f9c400ac44e482b0011a) (_E (_v 8) 79 (_V 8 0x103011701150110010d010902321031) (_E (_v 10) 10 (_V 10 0x26f828309c40a589c3c29309c90a29029828001b90a80271429f9c400acc4e482b2011a) (_E (_v 8) 87 (_V 8 0x103011701150110010d010902341033) (_E (_v 10) 11 (_V 10 0x26f828309c40a589c3c29309c90a29029828001b90a80271429f9c400ad44e482b4011a) (_E (_v 8) 95 (_V 8 0x103011701150110010d010902361035) (_E (_v 10) 12 (_V 10 0x26f828309c40a589c3c29309c90a29029828001b90a80271429f9c400adc4e482b6011a) (_E (_v 8) 103 (_V 8 0x103011701150110010d010902381037) (_E (_v 10) 13 (_V 10 0x26f828309c40a589c3c29309c90a29029828001b90a80271429f9c400ae44e482b8011a) (_E (_v 8) 111 (_V 8 0x103011701150110010d0109023a1039) (_E (_v 10) 14 (_V 10 0x26f828309c40a589c3c29309c90a29029828001b90a80271429f9c400aec4e482ba011a) (_E (_v 8) 119 (_V 8 0x103011701150110010d0109023c103b) (_E (_v 10) 15 (_V 10 0x26f828309c40a589c3c29309c90a29029828001b90a80271429f9c400af44e482bc011a) (_E (_v 8) 127 (_V 8 0x103011701150110010d0109023e103d) (_E (_v 10) 16 (_V 10 0x26f828309c40a589c3c29309c90a29029828001b90a80271429f9c400afc4e482be011a) (_E (_v 8) 135 (_V 8 0x103011701150110010d01090240103f) (_E (_v 10) 17 (_V 10 0x26f828309c40a589c3c29309c90a29029828001b90a80271429f9c400b044e482c0011a) (_E (_v 8) 143 (_V 8 0x103011701150110010d010902421041) (_E (_v 10) 18 (_V 10 0x26f828309c40a589c3c29309c90a29029828001b90a80271429f9c400b0c4e482c2011a) (_E (_v 8) 151 (_V 8 0x103011701150110010d010902441043) (_E (_v 10) 19 (_V 10 0x26f828309c40a589c3c29309c90a29029828001b90a80271429f9c400b144e482c4011a) (_E (_v 8) 159 (_V 8 0x103011701150110010d010902461045) (_E (_v 10) 20 (_V 10 0x26f828309c40a589c3c29309c90a29029828001b90a80271429f9c400b1c4e482c6011a) (_E (_v 8) 167 (_V 8 0x103011701150110010d010902481047) (_E (_v 10) 21 (_V 10 0x26f828309c40a589c3c29309c90a29029828001b90a80271429f9c400b244e482c8011a) (_E (_v 8) 175 (_V 8 0x103011701150110010d0109024a1049) (_E (_v 10) 22 (_V 10 0x26f828309c40a589c3c29309c90a29029828001b90a80271429f9c400b2c4e482ca011a) (_E (_v 8) 183 (_V 8 0x103011701150110010d0109024c104b) (_E (_v 10) 23 (_V 10 0x26f828309c40a589c3c29309c90a29029828001b90a80271429f9c400b344e482cc011a) (_E (_v 8) 191 (_V 8 0x103011701150110010d0109024e104d) (_E (_v 10) 24 (_V 10 0x26f828309c40a589c3c29309c90a29029828001b90a80271429f9c400b3c4e482ce011a) (_E (_v 8) 199 (_V 8 0x103011701150110010d01090250104f) (_E (_v 10) 25 (_V 10 0x26f828309c40a589c3c29309c90a29029828001b90a80271429f9c400b444e482d0011a) (_V 10 0x4e1c283051709c90a549c3c29308100a40272428d40a60a002df829f5051011a)))))))))))))))))))))))))))))))))))))))))))))))))) (_V 10 0x4e0828309c40a549c3c29309c40a3414290298280080b0a804e2429f0a1d011a))))))))) (_J 11 (_V 10 0x204028413870a0c2710295270f0a4c2df828f09c40a344e2428b13890a20d4a0280011a) (_E (_v 2) 0 (_V 9 0x2df82860f041d4c0a551cd4293239f0a40753028d71800a00ea5429d031a) (_E (_v 4) 0 (_V 8 0x1060313011c010a0701031e011d021b) (_V 10 0x2ddc28309c40a549c3c29309c40a34202c29c08100a2902982800b7e0a78408029b011a)))))) (_J 17 (_V 9 0x2df82860f041d4c0a54ea5429347350a448e7c2901d4c0a34a92c280031a) (_J 11 (_E (_v 0) 0 (_J 18 (_V 10 0x2df82861d4c0a54ea5429347350a488eb82901d4c0a343c2c3c20a92c280031a) (_J 18 (_V 10 0x270f0a189c402954e1c0a4d1cd42921a1027100a34502c50203b4429c041a) (_E (_v 1) 0 (_V 10 0x271029513870a4c4e382920b7e0a6c271028d050b050819970a009c3c29d011a) (_E (_v 8) 8 (_V 6 0x1130112010b01090108021e) (_J 12 (_V 10 0x2df82861d3a0a4c194c29247350a08753028d1d4c0a30756c28a71800a00ead829e031a) (_J 12 (_V 10 0x2df82863a950a4c8eb829247350a08753028d1d5b0a30eb142881d4c0a1dc600280031a) (_J 12 (_V 3 0x10c010b0408) (_J 12 (_V 3 0x11f010b0208) (_E (_v 4) 1 (_V 5 0x1060112041d031c0320) (_E (_v 5) (-1) (_E (_v 10) 1 (_V 10 0x271029609be0a4c9c3c28209c90a29029828013920a7a71002a201b90a8427142a0011a) (_E (_v 8) 16 (_V 8 0x117011501130112010d010902231022) (_E (_v 10) 2 (_V 10 0x271029609be0a4c9c3c28209c90a2902982809c400a904e482a301b90a8427142a0011a) (_E (_v 8) 24 (_V 8 0x117011501130112010d010902251024) (_E (_v 10) 3 (_V 10 0x271029609be0a4c9c3c28209c90a2902982809c400a984e482a501b90a8427142a0011a) (_E (_v 8) 32 (_V 8 0x117011501130112010d010902271026) (_E (_v 10) 4 (_V 10 0x271029609be0a4c9c3c28209c90a2902982809c400aa04e482a701b90a8427142a0011a) (_E (_v 8) 40 (_V 8 0x117011501130112010d010902291028) (_E (_v 10) 5 (_V 10 0x271029609be0a4c9c3c28209c90a2902982809c400aa84e482a901b90a8427142a0011a) (_E (_v 8) 48 (_V 8 0x117011501130112010d0109022b102a) (_E (_v 10) 6 (_V 10 0x271029609be0a4c9c3c28209c90a2902982809c400ab04e482ab01b90a8427142a0011a) (_E (_v 8) 56 (_V 8 0x117011501130112010d0109022d102c) (_E (_v 10) 7 (_V 10 0x271029609be0a4c9c3c28209c90a2902982809c400ab84e482ad01b90a8427142a0011a) (_E (_v 8) 64 (_V 8 0x117011501130112010d0109022f102e) (_E (_v 10) 8 (_V 10 0x271029609be0a4c9c3c28209c90a2902982809c400ac04e482af01b90a8427142a0011a) (_E (_v 8) 72 (_V 8 0x117011501130112010d010902311030) (_E (_v 10) 9 (_V 10 0x271029609be0a4c9c3c28209c90a2902982809c400ac84e482b101b90a8427142a0011a) (_E (_v 8) 80 (_V 8 0x117011501130112010d010902331032) (_E (_v 10) 10 (_V 10 0x271029609be0a4c9c3c28209c90a2902982809c400ad04e482b301b90a8427142a0011a) (_E (_v 8) 88 (_V 8 0x117011501130112010d010902351034) (_E (_v 10) 11 (_V 10 0x271029609be0a4c9c3c28209c90a2902982809c400ad84e482b501b90a8427142a0011a) (_E (_v 8) 96 (_V 8 0x117011501130112010d010902371036) (_E (_v 10) 12 (_V 10 0x271029609be0a4c9c3c28209c90a2902982809c400ae04e482b701b90a8427142a0011a) (_E (_v 8) 104 (_V 8 0x117011501130112010d010902391038) (_E (_v 10) 13 (_V 10 0x271029609be0a4c9c3c28209c90a2902982809c400ae84e482b901b90a8427142a0011a) (_E (_v 8) 112 (_V 8 0x117011501130112010d0109023b103a) (_E (_v 10) 14 (_V 10 0x271029609be0a4c9c3c28209c90a2902982809c400af04e482bb01b90a8427142a0011a) (_E (_v 8) 120 (_V 8 0x117011501130112010d0109023d103c) (_E (_v 10) 15 (_V 10 0x271029609be0a4c9c3c28209c90a2902982809c400af84e482bd01b90a8427142a0011a) (_E (_v 8) 128 (_V 8 0x117011501130112010d0109023f103e) (_E (_v 10) 16 (_V 10 0x271029609be0a4c9c3c28209c90a2902982809c400b004e482bf01b90a8427142a0011a) (_E (_v 8) 136 (_V 8 0x117011501130112010d010902411040) (_E (_v 10) 17 (_V 10 0x271029609be0a4c9c3c28209c90a2902982809c400b084e482c101b90a8427142a0011a) (_E (_v 8) 144 (_V 8 0x117011501130112010d010902431042) (_E (_v 10) 18 (_V 10 0x271029609be0a4c9c3c28209c90a2902982809c400b104e482c301b90a8427142a0011a) (_E (_v 8) 152 (_V 8 0x117011501130112010d010902451044) (_E (_v 10) 19 (_V 10 0x271029609be0a4c9c3c28209c90a2902982809c400b184e482c501b90a8427142a0011a) (_E (_v 8) 160 (_V 8 0x117011501130112010d010902471046) (_E (_v 10) 20 (_V 10 0x271029609be0a4c9c3c28209c90a2902982809c400b204e482c701b90a8427142a0011a) (_E (_v 8) 168 (_V 8 0x117011501130112010d010902491048) (_E (_v 10) 21 (_V 10 0x271029609be0a4c9c3c28209c90a2902982809c400b284e482c901b90a8427142a0011a) (_E (_v 8) 176 (_V 8 0x117011501130112010d0109024b104a) (_E (_v 10) 22 (_V 10 0x271029609be0a4c9c3c28209c90a2902982809c400b304e482cb01b90a8427142a0011a) (_E (_v 8) 184 (_V 8 0x117011501130112010d0109024d104c) (_E (_v 10) 23 (_V 10 0x271029609be0a4c9c3c28209c90a2902982809c400b384e482cd01b90a8427142a0011a) (_E (_v 8) 192 (_V 8 0x117011501130112010d0109024f104e) (_E (_v 10) 24 (_V 10 0x271029609be0a4c9c3c28209c90a2902982809c400b404e482cf01b90a8427142a0011a) (_E (_v 8) 200 (_V 8 0x117011501130112010d010902511050) (_E (_v 10) 25 (_V 10 0x271029609be0a4c9c3c28209c90a2902982809c400b484e482d101b90a8427142a0011a) (_V 10 0x145c272429513870a4c2040292270f0a08272428d40a60a0141482df82a0011a)))))))))))))))))))))))))))))))))))))))))))))))))) (_V 10 0x10298286445c0a5622382930ed10a09117028d230a461e78f30a841dcc2a0071a))))))))))) (_V 10 0x271029513870a4c2df829b138e0a409c3c28209c40a34142c1421029829c011a)) (_J 11 (_V 10 0x271029513870a4c2df829b138e0a449c3c28209c40a344e2428b13890a210298280011a) (_V 9 0xb7e0a1875302953a950a4c8eb829147350a08753028d239f0a71c600280031a))))))) 27 ⟨⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr2,⟨rr4,rr5⟩⟩⟩,⟨⟨rr6,rr7⟩,⟨rr11,⟨rr12,rr13.1⟩⟩⟩⟩,⟨⟨⟨rr13.2,rr17⟩,⟨rr18,⟨rr19.1,rr19.2⟩⟩⟩,⟨⟨rr20,rr21⟩,⟨rr22,⟨rr23,rr24⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr25,rr26⟩,⟨rr27.1,⟨rr27.2,rr28.1⟩⟩⟩,⟨⟨rr28.2,bad⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩,⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g := by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:16 ≤ ((2:ℤ)^l) := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 16*((k-r+w)/16) ∧ 16*((k-r+w)/16) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*16*(g/128) ∧ 8*16*(g/128) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 16*(((2:ℤ)^l*D)/16) ∧ 16*(((2:ℤ)^l*D)/16) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:g ≤ r := by clear * - gr ii iv vn eu en;omega
  have rr22:2*g ≤ w+r ∨ 2*g-i ≤ r := by clear * - far ii iv vn eu en;omega
  have rr23:5*g ≤ 4*r ∨ 2*g ≤ w+r := by clear * - fd ii iv vn eu en;omega
  have rr24:w ≤ r+i ∨ w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wf ii iv vn eu en;omega
  have rr25:w ≤ 2*r+i := by clear * - wc ii iv vn eu en;omega
  have rr26:g-((2:ℤ)^l*D) ≤ 16*((g-(2:ℤ)^l*D)/16) ∧ 16*((g-(2:ℤ)^l*D)/16) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr27:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  by_contra! hn
  have bad:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2500)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0 := by clear * - hn;omega
  obtain rr23|rr23 := rr23
  ·linarith only[bad,rr0,rr11,rr12,rr19,rr2,rr23,rr4,rr6,rr7]
  ·linarith only[bad,rr0,rr11,rr12,rr19,rr20,rr21,rr23,rr4,rr7]
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:16 ≤ ((2:ℤ)^l) := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 16*((k-r+w)/16) ∧ 16*((k-r+w)/16) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*16*(g/128) ∧ 8*16*(g/128) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 16*(((2:ℤ)^l*D)/16) ∧ 16*(((2:ℤ)^l*D)/16) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:k ≤ r-w ∧ r-w ≤ k := by clear * - kn ii iv vn eu en;omega
  have rr22:g-((2:ℤ)^l*D) ≤ r+i := by clear * - lg ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 2 ≤ r := by clear * - vr ii iv vn eu en;omega
  have rr24:g-((2:ℤ)^l*D) ≤ 16*((g-(2:ℤ)^l*D)/16) ∧ 16*((g-(2:ℤ)^l*D)/16) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr25:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr26:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  by_contra! hn
  have bad:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2500)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (v))) (_B 3 (_L (e)) (_B 4 (_L (r)) (_L (k))))) (_B 7 (_B 6 (_L (w)) (_L ((r-e)/2))) (_B 8 (_L (g)) (_B 9 (_L (((2:ℤ)^l*D))) (_L ((g-((2:ℤ)^l*D))/16)))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_a (_v 0) (_v 1)) (_n 1))))) (_B 4 (_L (_le (_v 2) (_n 1))) (_B 5 (_L (_le (_n 0) (_v 3))) (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 4)) (_v 5))))))) (_B 9 (_B 7 (_L (_le (_s (_v 3) (_v 2)) (_m 2 (_v 6)))) (_B 8 (_L (_le (_m 2 (_v 6)) (_s (_v 3) (_v 2)))) (_L (_le (_v 1) (_v 2))))) (_B 10 (_L (_le (_v 4) (_s (_v 3) (_v 5)))) (_B 11 (_L (_le (_s (_v 3) (_v 5)) (_v 4))) (_L (_le (_s (_v 7) (_v 8)) (_a (_v 3) (_v 0)))))))) (_B 18 (_B 15 (_B 13 (_L (_al (_le (_v 1) (_n 0)) (_le (_n 2) (_v 3)))) (_B 14 (_L (_le (_s (_v 7) (_v 8)) (_m 16 (_v 9)))) (_L (_le (_m 16 (_v 9)) (_s (_v 7) (_v 8)))))) (_B 16 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2501 (_v 4))) (_m 2505 (_v 3))) (_m (-4999) (_v 2))) (_m (-441) (_v 5))) (_m (-2500) (_v 7))) (_m 6551 (_v 0))) (_m (-9999) (_v 1))) (_m 2500 (_v 8))) (_n 0))) (_B 17 (_L _0) (_L _0)))) (_B 21 (_B 19 (_L _0) (_B 20 (_L _0) (_L _0))) (_B 23 (_B 22 (_L _0) (_L _0)) (_B 24 (_L _0) (_L _0)))))) (_E (_v 6) (-1) (_V 4 0x104010301060210) (_E (_v 2) 0 (_V 8 0x2df828506620a10753028b06530a291cd42880cff0a020728291030f) (_E (_v 4) (-1) (_V 8 0x105010a030201070701031201110210) (_J 12 (_E (_v 0) 0 (_E (_v 4) 0 (_V 8 0x105010a010704010314031301110210) (_E (_v 9) 0 (_V 10 0x2ddc28309c40a349c3c28c01b90a24204028719970a0271002950b7e0a504080290010f) (_V 9 0xb7e0a14ea5428306620a391cd428c23ae0a2c194c28a069d0a019880295030f))) (_E (_v 9) 0 (_V 10 0x2ddc28309c40a349c3c28c01b90a2420402879c400a50665c2930b7e0a484080290010f) (_V 9 0xb7e0a14ea5428306620a391cd428c23ae0a2c194c28a66200a501a74293030f))) (_E (_v 0) 0 (_E (_v 6) 0 (_V 4 0x103010c01060214) (_E (_v 9) 0 (_E (_v 1) 0 (_V 10 0x2df828516e70a0c753028d06530a288eb82872a4b0a011cd429601d4c00e551d70294030f) (_E (_v 4) 2 (_V 8 0x105010a010703170416021403130111) (_V 10 0x2ddc28309c40a3406e4289270f0a08204028740a60a002df82979c400a544080294010f))) (_E (_v 1) 0 (_V 9 0xb7e0a14ea5428306620a388eb828b06530a281a7428047350a599880295030f) (_E (_v 6) 7 (_V 7 0x103010e010b0106021710150113) (_E (_v 9) 1 (_V 10 0x2df828516e70a0c753028d06530a291cd428223ae0a1dc60028001d4c00e611d70297030f) (_V 9 0xb7e0a16072828306620a388eb828b06530a291cd4288069d0a019880298030f)))))) (_E (_v 6) 0 (_V 4 0x103010c01060214) (_E (_v 9) 0 (_V 10 0x2df828516e70a0c753028d06530a291cd428223ae0a1c075300395475c0a51c600293030f) (_V 9 0xb7e0a14ea5428306620a388eb828b06530a291cd428266200a553748293030f)))))))) 16 ⟨⟨⟨⟨rr0,⟨rr1,rr2⟩⟩,⟨rr4,⟨rr5,rr7⟩⟩⟩,⟨⟨rr13.1,⟨rr13.2,rr20⟩⟩,⟨rr21.1,⟨rr21.2,rr22⟩⟩⟩⟩,⟨⟨⟨rr23,⟨rr24.1,rr24.2⟩⟩,⟨bad,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have step2:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 1*(2:ℤ)^l ∨ 3*(2:ℤ)^l ≤ k-r+w := by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩ := parity ngt
    rcases lt_or_ge p 1 with pp|pp
    ·right;left;have mul := mul_le_mul_of_nonneg_left (show p ≤ 0 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul := mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step4:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 3*(2:ℤ)^l ∨ 5*(2:ℤ)^l ≤ k-r+w := by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩ := parity ngt
    rcases lt_or_ge p 2 with pp|pp
    ·right;left;have mul := mul_le_mul_of_nonneg_left (show p ≤ 1 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul := mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step6:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 5*(2:ℤ)^l ∨ 7*(2:ℤ)^l ≤ k-r+w := by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩ := parity ngt
    rcases lt_or_ge p 3 with pp|pp
    ·right;left;have mul := mul_le_mul_of_nonneg_left (show p ≤ 2 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul := mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step8:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 7*(2:ℤ)^l ∨ 9*(2:ℤ)^l ≤ k-r+w := by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩ := parity ngt
    rcases lt_or_ge p 4 with pp|pp
    ·right;left;have mul := mul_le_mul_of_nonneg_left (show p ≤ 3 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul := mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step10:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 9*(2:ℤ)^l ∨ 11*(2:ℤ)^l ≤ k-r+w := by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩ := parity ngt
    rcases lt_or_ge p 5 with pp|pp
    ·right;left;have mul := mul_le_mul_of_nonneg_left (show p ≤ 4 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul := mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step12:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 11*(2:ℤ)^l ∨ 13*(2:ℤ)^l ≤ k-r+w := by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩ := parity ngt
    rcases lt_or_ge p 6 with pp|pp
    ·right;left;have mul := mul_le_mul_of_nonneg_left (show p ≤ 5 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul := mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step14:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 13*(2:ℤ)^l ∨ 15*(2:ℤ)^l ≤ k-r+w := by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩ := parity ngt
    rcases lt_or_ge p 7 with pp|pp
    ·right;left;have mul := mul_le_mul_of_nonneg_left (show p ≤ 6 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul := mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step16:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 15*(2:ℤ)^l ∨ 17*(2:ℤ)^l ≤ k-r+w := by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩ := parity ngt
    rcases lt_or_ge p 8 with pp|pp
    ·right;left;have mul := mul_le_mul_of_nonneg_left (show p ≤ 7 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul := mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have gap75:g ≤ 8*(2:ℤ)^l ∨ 16*(2:ℤ)^l ≤ g := by
    rcases le_or_gt g (8*(2:ℤ)^l) with e0|e0
    ·exact Or.inl e0
    right
    have v75 := Int.le_of_dvd (sub_pos.mpr e0) (dvd_sub gg dvd_rfl)
    omega
  have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:16 ≤ ((2:ℤ)^l) := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 16*((k-r+w)/16) ∧ 16*((k-r+w)/16) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*16*(g/128) ∧ 8*16*(g/128) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 16*(((2:ℤ)^l*D)/16) ∧ 16*(((2:ℤ)^l*D)/16) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wm ii iv vn eu en;omega
  have rr22:w ≤ 2*r+i-4*v := by clear * - wv ii iv vn eu en;omega
  have rr23:5*w ≤ 4*g+4*r-2*e+5*i+2 := by clear * - wp ii iv vn eu en;omega
  have rr24:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a := by clear * - va ii iv vn eu en;omega
  have rr25:g-((2:ℤ)^l*D) ≤ 16*((g-(2:ℤ)^l*D)/16) ∧ 16*((g-(2:ℤ)^l*D)/16) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr26:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ 1*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w := by clear * - step2 ii iv vn eu en;omega
  have rr29:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ 3*((2:ℤ)^l) ∨ 5*((2:ℤ)^l) ≤ k-r+w := by clear * - step4 ii iv vn eu en;omega
  have rr30:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ 5*((2:ℤ)^l) ∨ 7*((2:ℤ)^l) ≤ k-r+w := by clear * - step6 ii iv vn eu en;omega
  have rr31:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ 7*((2:ℤ)^l) ∨ 9*((2:ℤ)^l) ≤ k-r+w := by clear * - step8 ii iv vn eu en;omega
  have rr32:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ 9*((2:ℤ)^l) ∨ 11*((2:ℤ)^l) ≤ k-r+w := by clear * - step10 ii iv vn eu en;omega
  have rr33:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ 11*((2:ℤ)^l) ∨ 13*((2:ℤ)^l) ≤ k-r+w := by clear * - step12 ii iv vn eu en;omega
  have rr34:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ 13*((2:ℤ)^l) ∨ 15*((2:ℤ)^l) ≤ k-r+w := by clear * - step14 ii iv vn eu en;omega
  have rr35:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ 15*((2:ℤ)^l) ∨ 17*((2:ℤ)^l) ≤ k-r+w := by clear * - step16 ii iv vn eu en;omega
  have rr36:g ≤ 8*((2:ℤ)^l) ∨ 16*((2:ℤ)^l) ≤ g := by clear * - gap75 ii iv vn eu en;omega
  by_contra! hn
  have bad:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2500)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (v))) (_B 3 (_L (e)) (_B 4 (_L (k)) (_L (w))))) (_B 7 (_B 6 (_L (a)) (_L (((2:ℤ)^l)))) (_B 8 (_L (((2:ℤ)^l*D))) (_B 9 (_L (g)) (_L (r)))))) (_B 8 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_a (_v 0) (_v 1)) (_n 1)))) (_B 3 (_L (_le (_v 2) (_n 1))) (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 3)) (_v 4)))))) (_B 6 (_B 5 (_L (_le (_n 0) (_v 5))) (_L (_le (_g (_v 6)) (_v 7)))) (_B 7 (_L (_le (_n 16) (_v 6))) (_L (_le (_m 8 (_v 6)) (_v 8)))))) (_B 12 (_B 10 (_B 9 (_L (_le (_v 4) (_s (_a (_m 2 (_v 8)) (_v 5)) (_v 9)))) (_L (_le (_s (_a (_m 2 (_v 8)) (_v 5)) (_v 9)) (_v 4)))) (_B 11 (_L (_le (_v 4) (_s (_a (_m 2 (_v 9)) (_v 0)) (_m 4 (_v 1))))) (_L (_le (_m 5 (_v 4)) (_a (_a (_s (_a (_m 4 (_v 8)) (_m 4 (_v 9))) (_m 2 (_v 2))) (_m 5 (_v 0))) (_n 2)))))) (_B 14 (_B 13 (_L (_al (_le (_v 1) (_n 0)) (_bo (_le (_v 5) (_n 1)) (_le (_n 1) (_v 5))))) (_L (_al (_le (_n 0) (_v 7)) (_al (_le (_a (_s (_v 3) (_v 9)) (_v 4)) (_m 9 (_v 6))) (_le (_m 11 (_v 6)) (_a (_s (_v 3) (_v 9)) (_v 4))))))) (_B 15 (_L (_al (_le (_v 8) (_m 8 (_v 6))) (_le (_m 16 (_v 6)) (_v 8)))) (_B 16 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2501 (_v 3))) (_m 2505 (_v 9))) (_m (-4999) (_v 2))) (_m (-441) (_v 4))) (_m (-2500) (_v 8))) (_m 6551 (_v 0))) (_m (-9999) (_v 1))) (_m 2500 (_v 7))) (_n 0))) (_L _0)))))) (_J 13 (_V 11 0x1d4f0a0dd4a82823a980a3434fc28a20380a25008828105d80a1cbb0028620380a11d200280060f) (_J 13 (_V 11 0x1f0c0a0d868c2820d3f0a348eb8289471b0a045a202870c350a18c35028523ae0a11a7a8280050f) (_J 14 (_J 12 (_V 10 0xdc9c28224280a38753c28d0d910a3006dc28b19e70a280f642861d4c0a14a92c280030f) (_V 11 0x2b0f60e0806c78038e015fb40e346c8828c07030a2c057e1c38a1b220a20b8b0286015f900e14085a98380240f)) (_V 11 0x1d4f0a0dd4a828205d80a3834fc28a20380a25008828122e80a18ea6028520380a11d200280060f)))) 16 ⟨⟨⟨⟨rr0,rr2⟩,⟨rr4,rr7⟩⟩,⟨⟨rr10,rr11⟩,⟨rr12,rr19⟩⟩⟩,⟨⟨⟨rr21.1,rr21.2⟩,⟨rr22,rr23⟩⟩,⟨⟨rr24,rr32⟩,⟨rr36,⟨bad,_r0⟩⟩⟩⟩⟩ (by decide +kernel)

def T75L118 : ueU  :=  ⟨2501,2505,1,-500,-2499,3002,-9999,2500,0⟩
theorem T75gL118 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=3) : T75L118.Good72 0 j l  :=  by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩ := u4V ft lj
 have pd:8∣(2:ℤ)^l := show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l := dvd_trans (by decide : (2:ℤ)∣8) pd
 have gd:64∣g := (mul_dvd_mul_left 8 pd).trans gg
 have td := pd.trans tt
 have ds := pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g := fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0)  :=  (ng hn).1
 have lh:(2:ℤ)^l=8 := by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0)  :=  (ng hn).2
 have cs := ft.cases
 have an := ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩ := ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L118,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd := node g0
  have sh := sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 8*((k-r+w)/8) ∧ 8*((k-r+w)/8) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*8*(g/64) ∧ 8*8*(g/64) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 8*(((2:ℤ)^l*D)/8) ∧ 8*(((2:ℤ)^l*D)/8) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:g ≤ 0 ∧ 0 ≤ g := by clear * - g0 ii iv vn eu en;omega
  have rr20:w ≤ r+i := by clear * - wi ii iv vn eu en;omega
  have rr21:0 ≤ w ∨ -w ≤ k := by clear * - zero ii iv vn eu en;omega
  have rr22:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0 := by clear * - z3 ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k := by clear * - z3 ii iv vn eu en;omega
  have rr24:i+v ≤ 0 ∨ e ≤ 0 := by clear * - nd ii iv vn eu en;omega
  have rr25:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w ∨ k ≤ 1 := by clear * - sh ii iv vn eu en;omega
  have rr26:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D) := by clear * - zl ii iv vn eu en;omega
  have rr27:g-((2:ℤ)^l*D) ≤ 8*((g-(2:ℤ)^l*D)/8) ∧ 8*((g-(2:ℤ)^l*D)/8) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr28:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr30:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-8 ≤ 2*8*((k-r+w-8)/16) ∧ 2*8*((k-r+w-8)/16) ≤ k-r+w-8 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2501)*k+(2505)*r+(1)*e+(-500)*w+(-2499)*g+(3002)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0 := by clear * - hn g0;omega
  exact _go 120 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (v))) (_B 3 (_L (e)) (_B 4 (_L (r)) (_L (k))))) (_B 8 (_B 6 (_L (w)) (_B 7 (_L (((2:ℤ)^l))) (_L (((2:ℤ)^l*D))))) (_B 9 (_L ((r-e)/2)) (_B 10 (_L (g)) (_L ((k-r+w-8)/16)))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_a (_v 0) (_v 1)) (_n 1))))) (_B 5 (_B 4 (_L (_le (_n 0) (_v 2))) (_L (_le (_v 2) (_n 1)))) (_B 6 (_L (_le (_n 0) (_v 3))) (_L (_le (_n 0) (_a (_v 4) (_v 0))))))) (_B 11 (_B 9 (_B 8 (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 4)) (_v 5)))) (_L (_le (_g (_v 6)) (_v 7)))) (_B 10 (_L (_le (_n 8) (_v 6))) (_L (_le (_v 6) (_n 8))))) (_B 13 (_B 12 (_L (_le (_s (_v 3) (_v 2)) (_m 2 (_v 8)))) (_L (_le (_m 2 (_v 8)) (_s (_v 3) (_v 2))))) (_B 14 (_L (_al (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_g (_v 6))) (_al (_le (_v 6) (_a (_s (_v 4) (_v 3)) (_v 5))) (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 0)) (_le (_n 0) (_a (_s (_v 4) (_v 3)) (_v 5))))))) (_L (_al (_le (_n 0) (_v 7)) (_al (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_m (-3) (_v 6))) (_al (_le (_m 3 (_v 6)) (_a (_s (_v 4) (_v 3)) (_v 5))) (_al (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_v 6)) (_le (_v 6) (_a (_s (_v 4) (_v 3)) (_v 5)))) (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_g (_v 6))) (_le (_g (_v 6)) (_a (_s (_v 4) (_v 3)) (_v 5))))))))))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L (_le (_v 9) (_n 0))) (_L (_le (_n 0) (_v 9)))) (_B 18 (_L (_le (_v 5) (_a (_v 3) (_v 0)))) (_L (_al (_le (_n 0) (_v 5)) (_le (_g (_v 5)) (_v 4)))))) (_B 21 (_B 20 (_L (_al (_le (_v 1) (_n 0)) (_bo (_le (_n 2) (_v 3)) (_le (_v 5) (_n 0))))) (_L (_al (_le (_v 1) (_n 0)) (_al (_le (_n 0) (_v 5)) (_le (_s (_n 1) (_v 5)) (_v 4)))))) (_B 22 (_L (_al (_le (_a (_v 0) (_v 1)) (_n 0)) (_le (_v 2) (_n 0)))) (_L (_al (_le (_s (_s (_v 3) (_v 4)) (_v 5)) (_v 7)) (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_v 7))))))) (_B 27 (_B 25 (_B 24 (_L (_al (_le (_n 0) (_v 7)) (_bo (_le (_s (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 8)) (_m 16 (_v 10))) (_le (_m 16 (_v 10)) (_s (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 8)))))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2501 (_v 4))) (_m 2505 (_v 3))) (_m 1 (_v 2))) (_m (-500) (_v 5))) (_m (-2499) (_v 9))) (_m 3002 (_v 0))) (_m (-9999) (_v 1))) (_m 2500 (_v 7))) (_n 0)))) (_B 26 (_L _0) (_L _0))) (_B 29 (_B 28 (_L _0) (_L _0)) (_B 30 (_L _0) (_L _0)))))) (_J 18 (_J 23 (_J 13 (_V 10 0x63f0a1c1c4028609c40a5c040c38502920e130a08270c28f09c90a3427242890118) (_J 13 (_V 10 0x9c40a5c040c1f54292138e0a449c3c28209c30a3c271428d09c50a247cec2800118) (_J 19 (_V 9 0xbba0a1c8cd82851d4c0a5c0c0d191429303121d490a3c176c2990318) (_V 9 0xcb24287445c0a5c1c0c8d40293464c0a49191428244550a3c84bc28d0718)))) (_J 22 (_J 13 (_V 10 0x63f0a1c1c40286010309c40a5838502920e130a08270c28f138d0a344e342890118) (_J 13 (_J 19 (_V 10 0x1f50285010309c40a589c3c29301120bba0a44270c28f010d01090118) (_V 10 0x10309c40a582ee429a138e0a4c9c3c28209c30a3c04340424cb242800118)) (_J 19 (_V 9 0x41c3eac285020313880a593868293176f0a444e1828f02000218) (_V 9 0xcb242870703445c0a588d40293464c0a49191428244550a3d962c28d0718)))) (_J 13 (_E (_v 8) 3 (_J 21 (_V 9 0x106010401150112010d010b01090101021a) (_V 9 0x106011501120102010d010b01090101021a)) (_J 14 (_V 11 0x32c90a1c8d5c283464c0a49191428244550a3d117028e212f0a348d4028c212f0a251a8029a0718) (_J 14 (_V 10 0x63f0a1c1c4028601030e140a48384c28209c30a3c272428e13970a2427102880118) (_J 14 (_V 3 0x10e010d0409) (_J 14 (_V 3 0x11b010d0209) (_J 19 (_V 11 0x2ee828607d50a0c07d4296270f0a4c0448270c28f07d40a301f3c28a07cf0a203ea029a0118) (_E (_v 0) 0 (_V 10 0x9c3c2870606180327100a59193c292270c0a3c5031192c29d281a0418) (_V 11 0x138f0a0c2ee429c270f0a08270c28f09c50a6c4e3828c13890a28271028832c90a749c7029a0118)))))))) (_J 13 (_V 10 0x10309c40a581f54292138e0a449c3c28209c30a3c4e2428d13890a247cec2800118) (_J 19 (_V 9 0xbba0a1c8cd828503031d4c0a59191429303121d490a3c8c9c29a0318) (_V 9 0xcb242870703445c0a588d40293464c0a49191428244550a3c8cb429a0718)))))) (_J 22 (_J 23 (_J 19 (_V 9 0xbb90a1c756c2851d4c0a5c0c0d192429305dd0a48752428f03000318) (_V 9 0x2ee4287176f0a5c0c0c177429623380a4d19242821d490a3d19302800318)) (_J 13 (_V 10 0xbb90a1c0c0c753029623380a4919242821d490a3cea9c28d3aa70a2519302800318) (_J 13 (_J 19 (_V 10 0x1f54285010309c40a589c3c2930bb90a44270c28f010d010901000118) (_V 10 0x10309c40a582ee429a138e0a4c9c3c28209c30a3c04340424cb242800118)) (_J 19 (_V 9 0x41c3eac285020313880a593868293176f0a444e1828f02000218) (_V 9 0x2ee428703031d4c0a588ce029346490a08752428f176f0a3519302800318))))) (_J 19 (_V 9 0x2ee42870f0503031d4c0a59192429323290a48752428f03000318) (_J 23 (_J 13 (_V 10 0xbb90a1c7530297030323380a4919242821d490a3c756c28d1d5b0a2519302800318) (_J 13 (_V 10 0x10309c40a582ee4299138e0a4c9c3c28209c30a3c4e2428d13890a24cb242800118) (_V 9 0x2ee42871d4c0a5c0c0c8ce029346490a08752428f05dd0a6919302800318))) (_J 13 (_E (_v 0) 0 (_J 20 (_V 10 0x2ee428703031d4c0a59192429423380a48752428f0f0d0f0903000318) (_J 20 (_V 10 0x9c3c287040327100a5919242941a12270c0a3c50345025191429b0418) (_E (_v 1) 0 (_V 10 0x10309c40a584e382940bb90a64270c28f050d05090bba0a009c3c29c0118) (_E (_v 8) 4 (_J 21 (_V 3 0x1150100011c) (_V 6 0x1150114010d010b0109021d)) (_J 14 (_V 10 0x2ee42871d5e0a0c177429446490a08752428f1d4c0a38756c28c464c0a00ead829d0318) (_J 14 (_V 10 0xbb90a1c0c0c8ce029446490a08752428f1d5b0a38eb142891d4c0a2119302800318) (_J 14 (_V 3 0x10e010d0409) (_J 14 (_V 3 0x11e010d0209) (_V 11 0xbb90a1c8cec28346490a08752428f05dd0a788ce028c23290a287530288464c0a0119c029d0318))))))))) (_V 10 0x10309c40a582ee4299138e0a489c3c28209c30a3c14341424cb2429b0118)) (_J 13 (_V 10 0x10309c40a582ee4299138e0a4c9c3c28209c30a3c4e2428d13890a24cb242800118) (_V 9 0x2ee428703031d4c0a588ce029346490a08752428f23290a6d19302800318))))))) 25 ⟨⟨⟨⟨rr0,⟨rr1,rr2⟩⟩,⟨⟨rr3,rr4⟩,⟨rr5,rr6⟩⟩⟩,⟨⟨⟨rr7,rr11⟩,⟨rr12.1,rr12.2⟩⟩,⟨⟨rr13.1,rr13.2⟩,⟨rr17,rr18⟩⟩⟩⟩,⟨⟨⟨⟨rr19.1,rr19.2⟩,⟨rr20,rr21⟩⟩,⟨⟨rr22,rr23⟩,⟨rr24,rr26⟩⟩⟩,⟨⟨⟨rr30,bad⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g := by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 8*((k-r+w)/8) ∧ 8*((k-r+w)/8) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*8*(g/64) ∧ 8*8*(g/64) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 8*(((2:ℤ)^l*D)/8) ∧ 8*(((2:ℤ)^l*D)/8) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:g ≤ r := by clear * - gr ii iv vn eu en;omega
  have rr22:2*g ≤ w+r ∨ 2*g-i ≤ r := by clear * - far ii iv vn eu en;omega
  have rr23:5*g ≤ 4*r ∨ 2*g ≤ w+r := by clear * - fd ii iv vn eu en;omega
  have rr24:w ≤ r+i ∨ w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wf ii iv vn eu en;omega
  have rr25:w ≤ 2*r+i := by clear * - wc ii iv vn eu en;omega
  have rr26:g-((2:ℤ)^l*D) ≤ 8*((g-(2:ℤ)^l*D)/8) ∧ 8*((g-(2:ℤ)^l*D)/8) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr27:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-8 ≤ 2*8*((k-r+w-8)/16) ∧ 2*8*((k-r+w-8)/16) ≤ k-r+w-8 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2501)*k+(2505)*r+(1)*e+(-500)*w+(-2499)*g+(3002)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0 := by clear * - hn;omega
  obtain rr22|rr22 := rr22
  ·linarith only[bad,rr0,rr11,rr12,rr19,rr2,rr20,rr21,rr22,rr7]
  ·linarith only[bad,rr0,rr11,rr12,rr19,rr2,rr20,rr22,rr6,rr7]
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 8*((k-r+w)/8) ∧ 8*((k-r+w)/8) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*8*(g/64) ∧ 8*8*(g/64) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 8*(((2:ℤ)^l*D)/8) ∧ 8*(((2:ℤ)^l*D)/8) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:k ≤ r-w ∧ r-w ≤ k := by clear * - kn ii iv vn eu en;omega
  have rr22:g-((2:ℤ)^l*D) ≤ r+i := by clear * - lg ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 2 ≤ r := by clear * - vr ii iv vn eu en;omega
  have rr24:g-((2:ℤ)^l*D) ≤ 8*((g-(2:ℤ)^l*D)/8) ∧ 8*((g-(2:ℤ)^l*D)/8) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr25:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr26:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-8 ≤ 2*8*((k-r+w-8)/16) ∧ 2*8*((k-r+w-8)/16) ≤ k-r+w-8 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2501)*k+(2505)*r+(1)*e+(-500)*w+(-2499)*g+(3002)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (v))) (_B 3 (_L (e)) (_B 4 (_L (r)) (_L (k))))) (_B 8 (_B 6 (_L (w)) (_B 7 (_L (((2:ℤ)^l))) (_L ((r-e)/2)))) (_B 9 (_L (g)) (_B 10 (_L (((2:ℤ)^l*D))) (_L ((g-((2:ℤ)^l*D))/8)))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_a (_v 0) (_v 1)) (_n 1))) (_L (_le (_v 2) (_n 1))))) (_B 4 (_L (_le (_n 0) (_v 3))) (_B 5 (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 4)) (_v 5)))) (_L (_le (_n 8) (_v 6)))))) (_B 9 (_B 7 (_L (_le (_v 6) (_n 8))) (_B 8 (_L (_le (_s (_v 3) (_v 2)) (_m 2 (_v 7)))) (_L (_le (_m 2 (_v 7)) (_s (_v 3) (_v 2)))))) (_B 10 (_L (_le (_m 8 (_v 6)) (_v 8))) (_B 11 (_L (_le (_v 1) (_v 2))) (_L (_le (_v 4) (_s (_v 3) (_v 5)))))))) (_B 18 (_B 15 (_B 13 (_L (_le (_s (_v 3) (_v 5)) (_v 4))) (_B 14 (_L (_le (_s (_v 8) (_v 9)) (_a (_v 3) (_v 0)))) (_L (_al (_le (_v 1) (_n 0)) (_le (_n 2) (_v 3)))))) (_B 16 (_L (_le (_s (_v 8) (_v 9)) (_m 8 (_v 10)))) (_B 17 (_L (_le (_m 8 (_v 10)) (_s (_v 8) (_v 9)))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2501 (_v 4))) (_m 2505 (_v 3))) (_m 1 (_v 2))) (_m (-500) (_v 5))) (_m (-2499) (_v 8))) (_m 3002 (_v 0))) (_m (-9999) (_v 1))) (_m 2500 (_v 9))) (_n 0)))))) (_B 21 (_B 19 (_L _0) (_B 20 (_L _0) (_L _0))) (_B 23 (_B 22 (_L _0) (_L _0)) (_B 24 (_L _0) (_L _0)))))) (_E (_v 10) 0 (_J 14 (_V 11 0xbb90a108cd42831d490a3d191828e030d05dd0a300c280c246017a9202920311) (_V 11 0x2ee42841d4c0a3c8ce028e05dd0a300c2919182810309180546490a03a9802920311)) (_E (_v 0) 0 (_E (_v 1) 0 (_V 11 0x2ee428405ec0a408ce028d05dd0a300c280c246015191829423350a4cbd802920311) (_E (_v 7) 3 (_V 7 0x1020110010d0107021501130812) (_E (_v 4) 4 (_V 8 0x104010c010a01080316021505140313) (_E (_v 7) 4 (_V 11 0x1ee0a08271028d01f40a2c9c3c281010901ef0a1c2014a41428003de0a5c2ee42960111) (_E (_v 10) 1 (_V 12 0x2ee42841d4c0a3c177428c233b0a288c38281030923380a2060148c44280ea600a6119c02970311) (_V 11 0x2ee428405ec0a408ce028d05dd0a300c2919182810309180523110a00bd802980311)))))) (_V 11 0x2ee428405ec0a408ce028d05dd0a300c2919182810309180523110a4cbd802920311))) 18 ⟨⟨⟨⟨rr0,⟨rr2,rr4⟩⟩,⟨rr5,⟨rr7,rr12.1⟩⟩⟩,⟨⟨rr12.2,⟨rr13.1,rr13.2⟩⟩,⟨rr19,⟨rr20,rr21.1⟩⟩⟩⟩,⟨⟨⟨rr21.2,⟨rr22,rr23⟩⟩,⟨rr24.1,⟨rr24.2,bad⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 8*((k-r+w)/8) ∧ 8*((k-r+w)/8) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*8*(g/64) ∧ 8*8*(g/64) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 8*(((2:ℤ)^l*D)/8) ∧ 8*(((2:ℤ)^l*D)/8) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wm ii iv vn eu en;omega
  have rr22:w ≤ 2*r+i-4*v := by clear * - wv ii iv vn eu en;omega
  have rr23:5*w ≤ 4*g+4*r-2*e+5*i+2 := by clear * - wp ii iv vn eu en;omega
  have rr24:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a := by clear * - va ii iv vn eu en;omega
  have rr25:g-((2:ℤ)^l*D) ≤ 8*((g-(2:ℤ)^l*D)/8) ∧ 8*((g-(2:ℤ)^l*D)/8) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr26:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-8 ≤ 2*8*((k-r+w-8)/16) ∧ 2*8*((k-r+w-8)/16) ≤ k-r+w-8 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2501)*k+(2505)*r+(1)*e+(-500)*w+(-2499)*g+(3002)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 7 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (v)) (_L (e)))) (_B 5 (_B 4 (_L (k)) (_L (w))) (_B 6 (_L (a)) (_L (((2:ℤ)^l)))))) (_B 10 (_B 8 (_L (((2:ℤ)^l*D))) (_B 9 (_L (r)) (_L ((r-e)/2)))) (_B 12 (_B 11 (_L ((k-r+w)/8)) (_L (g))) (_B 13 (_L (g/64)) (_L ((k-r+w-8)/16)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_v 1)))) (_B 3 (_L (_le (_a (_v 0) (_v 1)) (_n 1))) (_L (_le (_n 0) (_v 2))))) (_B 6 (_B 5 (_L (_le (_v 2) (_n 1))) (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 3)) (_v 4))))) (_B 7 (_L (_le (_n 0) (_v 5))) (_L (_le (_g (_v 6)) (_v 7)))))) (_B 12 (_B 10 (_B 9 (_L (_le (_n 8) (_v 6))) (_L (_le (_v 6) (_n 8)))) (_B 11 (_L (_le (_s (_v 8) (_v 2)) (_m 2 (_v 9)))) (_L (_le (_m 2 (_v 9)) (_s (_v 8) (_v 2)))))) (_B 14 (_B 13 (_L (_le (_a (_s (_v 3) (_v 8)) (_v 4)) (_m 8 (_v 10)))) (_L (_le (_m 8 (_v 10)) (_a (_s (_v 3) (_v 8)) (_v 4))))) (_B 15 (_L (_le (_v 11) (_m 64 (_v 12)))) (_B 16 (_L (_le (_m 64 (_v 12)) (_v 11))) (_L (_le (_m 8 (_v 6)) (_v 11)))))))) (_B 26 (_B 21 (_B 19 (_B 18 (_L (_le (_v 1) (_v 2))) (_L (_le (_v 4) (_s (_a (_m 2 (_v 11)) (_v 5)) (_v 8))))) (_B 20 (_L (_le (_s (_a (_m 2 (_v 11)) (_v 5)) (_v 8)) (_v 4))) (_L (_le (_v 4) (_s (_a (_m 2 (_v 8)) (_v 0)) (_m 4 (_v 1))))))) (_B 23 (_B 22 (_L (_le (_m 5 (_v 4)) (_a (_a (_s (_a (_m 4 (_v 11)) (_m 4 (_v 8))) (_m 2 (_v 2))) (_m 5 (_v 0))) (_n 2)))) (_L (_al (_le (_v 1) (_n 0)) (_bo (_le (_v 5) (_n 1)) (_le (_n 1) (_v 5)))))) (_B 24 (_L (_al (_le (_n 0) (_v 7)) (_bo (_le (_s (_a (_s (_v 3) (_v 8)) (_v 4)) (_n 8)) (_m 16 (_v 13))) (_le (_m 16 (_v 13)) (_s (_a (_s (_v 3) (_v 8)) (_v 4)) (_n 8)))))) (_B 25 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2501 (_v 3))) (_m 2505 (_v 8))) (_m 1 (_v 2))) (_m (-500) (_v 4))) (_m (-2499) (_v 11))) (_m 3002 (_v 0))) (_m (-9999) (_v 1))) (_m 2500 (_v 7))) (_n 0))) (_L _0))))) (_B 30 (_B 28 (_B 27 (_L _0) (_L _0)) (_B 29 (_L _0) (_L _0))) (_B 32 (_B 31 (_L _0) (_L _0)) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0))))))) (_J 23 (_V 11 0x753c2853a980a5c36d42941f4c0a4c1844f91028204060a4080c02881f4c0a187bf82800618) (_E (_v 10) 10 (_E (_v 13) 4 (_E (_v 9) 23 (_V 12 0x10505040217031303020610050a3008030607010a1c201b) (_E (_v 10) 8 (_V 12 0x1f470a148ce02930511462a0a0856842900db50a31f0d028830d40a1c8ce028622f70a01b6a029d0518) (_E (_v 12) 1 (_J 22 (_V 14 0x2ee8285230f0a580c4c8cd82911d430a38176c28d23330a2c75302891d4c0a1c0c181d430039e2ed80a75199829c0318) (_E (_v 0) 0 (_E (_v 1) 0 (_V 13 0x44db0a1451e829741e50a7d07942931f190a443a982901f0d0a2dd4c0287a22f0a8507642a03e1a0a70051e8039b0c18) (_E (_v 9) 24 (_V 12 0x10505040217031f03130610050a30080a2204210320201b) (_V 14 0x2ee42960bb90a487d2029107c70a0884d428e09c50a347d1c28b09c40a24271028713810a00fa382a2084d400e7938a029d0118))) (_V 13 0x21350a141f302971d490a7c752429315a70a453f7c28215a10a2cea602893a980a1cca702a02b420a71f30029b0618))) (_V 13 0x7d1c2850db50a5c8ce02930511462a0a08568428f30d40a24c35028723380a188bdc2800568400e7b6d4029b0518)))) (_V 4 0x119010c101b081a)) (_E (_v 9) 21 (_E (_v 2) 0 (_V 10 0x114011301020210030a100801060501031c061b) (_E (_v 9) 20 (_V 10 0x3040114011301020210030a100801060501061d) (_E (_v 3) 44 (_E (_v 12) 1 (_V 11 0x454140810381434042c1404040029f051e021d031c281a) (_V 10 0x1c100454144c1408183c242814181404060029f121b)) (_E (_v 0) 0 (_E (_v 3) 45 (_E (_v 12) 1 (_V 10 0x45410381434042c04002a10520051f021d031c281a) (_V 9 0x1c100454144c183c2428141806002a1051f121b)) (_J 22 (_E (_v 12) 1 (_V 12 0x270f0a5990542d4c28e08390a2c271028909c40a1c271828002d4c00e8427142a010720a74240829c0118) (_V 9 0x1c100454144c183c2428141806002a1051f121b)) (_V 9 0x7040521011505130610090a3008051f121b))) (_E (_v 12) 1 (_V 12 0x6415270f0a082d4c28e08390a2c271028909c40a1c0b53003a030d50a7c271429e10720a74240829c0118) (_V 10 0x1c100454144c1408183c24281418140406002a0121b)))))) (_E (_v 3) 44 (_E (_v 12) 1 (_V 11 0xc0c0454140810381434042c1404040029d051c021b281a) (_V 10 0x20501130602020f010d01060e01801d051c081a)) (_E (_v 0) 0 (_E (_v 3) 45 (_E (_v 12) 1 (_V 10 0xc0c045410381434042c040029f051e051d021b281a) (_V 10 0x2050113020f010d01060801801f051e061d081a)) (_J 22 (_E (_v 12) 1 (_V 12 0x1e0d0a59905424082910b530a3820e428b09c40a24271028709c60a000b530039f09c50a7841c829b0118) (_V 12 0x1d4f0a14f9102960db50a507d30293061104060a3cea602893a980a1c7d302860101800e7c7d1829d0618)) (_E (_v 1) 0 (_E (_v 12) 1 (_V 13 0x1f40a5807d02920bbe0a4436ac28e0bbd0a2c271028909c40a1c2ee8280036ac00e846d442a009c50a785de829b0118) (_V 12 0x1d4f0a147d3029f0db50a507d30293061104060a3cea602893a980a1c0406003a13e440a807d1829d0618)) (_E (_v 12) 1 (_V 14 0x2ee42960bb90a487d2029107c70a0884d428e09c50a347d1c28b09c40a24271028713810a002135003a13e8e0a6d38a029a0118) (_V 12 0x1d4f0a147d3029f0db50a507d3029306113e440a08101828f3a980a24ea602871efe0a000406003a10618))))) (_E (_v 12) 1 (_V 12 0x641509020a4478342820b530a3820e428b09c40a24271028702d4c00e789f4c29d09c50a7041c829b0118) (_V 12 0x1d4f0a1436d42941f4c0a4c1844f91028204060a3cea602893a980a1c7d302860101800e787bf829d0618))))))) 25 ⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr2,rr3⟩⟩,⟨⟨rr4,rr7⟩,⟨rr10,rr11⟩⟩⟩,⟨⟨⟨rr12.1,rr12.2⟩,⟨rr13.1,rr13.2⟩⟩,⟨⟨rr14.1,rr14.2⟩,⟨rr15.1,⟨rr15.2,rr19⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr20,rr21.1⟩,⟨rr21.2,rr22⟩⟩,⟨⟨rr23,rr24⟩,⟨rr28,⟨bad,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

def T75L121 : ueU  :=  ⟨2501,2505,-2654,-469,-2499,6551,-9999,2500,0⟩
theorem T75gL121 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=3) : T75L121.Good72 0 j l  :=  by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩ := u4V ft lj
 have pd:8∣(2:ℤ)^l := show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l := dvd_trans (by decide : (2:ℤ)∣8) pd
 have gd:64∣g := (mul_dvd_mul_left 8 pd).trans gg
 have td := pd.trans tt
 have ds := pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g := fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0)  :=  (ng hn).1
 have lh:(2:ℤ)^l=8 := by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0)  :=  (ng hn).2
 have cs := ft.cases
 have an := ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩ := ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L121,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd := node g0
  have sh := sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 8*((k-r+w)/8) ∧ 8*((k-r+w)/8) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*8*(g/64) ∧ 8*8*(g/64) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 8*(((2:ℤ)^l*D)/8) ∧ 8*(((2:ℤ)^l*D)/8) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:g ≤ 0 ∧ 0 ≤ g := by clear * - g0 ii iv vn eu en;omega
  have rr20:w ≤ r+i := by clear * - wi ii iv vn eu en;omega
  have rr21:0 ≤ w ∨ -w ≤ k := by clear * - zero ii iv vn eu en;omega
  have rr22:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0 := by clear * - z3 ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k := by clear * - z3 ii iv vn eu en;omega
  have rr24:i+v ≤ 0 ∨ e ≤ 0 := by clear * - nd ii iv vn eu en;omega
  have rr25:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w ∨ k ≤ 1 := by clear * - sh ii iv vn eu en;omega
  have rr26:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D) := by clear * - zl ii iv vn eu en;omega
  have rr27:g-((2:ℤ)^l*D) ≤ 8*((g-(2:ℤ)^l*D)/8) ∧ 8*((g-(2:ℤ)^l*D)/8) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr28:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr30:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-8 ≤ 2*8*((k-r+w-8)/16) ∧ 2*8*((k-r+w-8)/16) ≤ k-r+w-8 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2501)*k+(2505)*r+(-2654)*e+(-469)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0 := by clear * - hn g0;omega
  exact _go 120 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (v))) (_B 3 (_L (e)) (_B 4 (_L (r)) (_L (k))))) (_B 8 (_B 6 (_L (w)) (_B 7 (_L (((2:ℤ)^l))) (_L (((2:ℤ)^l*D))))) (_B 9 (_L ((r-e)/2)) (_B 10 (_L (g)) (_L ((k-r+w-8)/16)))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_v 1)))) (_B 3 (_L (_le (_a (_v 0) (_v 1)) (_n 1))) (_L (_le (_n 0) (_v 2))))) (_B 6 (_B 5 (_L (_le (_v 2) (_n 1))) (_L (_le (_n 0) (_v 3)))) (_B 7 (_L (_le (_n 0) (_a (_v 4) (_v 0)))) (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 4)) (_v 5))))))) (_B 12 (_B 10 (_B 9 (_L (_le (_g (_v 6)) (_v 7))) (_L (_le (_n 8) (_v 6)))) (_B 11 (_L (_le (_v 6) (_n 8))) (_L (_le (_s (_v 3) (_v 2)) (_m 2 (_v 8)))))) (_B 14 (_B 13 (_L (_le (_m 2 (_v 8)) (_s (_v 3) (_v 2)))) (_L (_al (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_g (_v 6))) (_al (_le (_v 6) (_a (_s (_v 4) (_v 3)) (_v 5))) (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 0)) (_le (_n 0) (_a (_s (_v 4) (_v 3)) (_v 5)))))))) (_B 15 (_L (_al (_le (_n 0) (_v 7)) (_al (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_m (-3) (_v 6))) (_al (_le (_m 3 (_v 6)) (_a (_s (_v 4) (_v 3)) (_v 5))) (_al (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_v 6)) (_le (_v 6) (_a (_s (_v 4) (_v 3)) (_v 5)))) (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_g (_v 6))) (_le (_g (_v 6)) (_a (_s (_v 4) (_v 3)) (_v 5))))))))) (_L (_le (_v 9) (_n 0))))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L (_le (_n 0) (_v 9))) (_L (_le (_v 5) (_a (_v 3) (_v 0))))) (_B 19 (_L (_al (_le (_n 0) (_v 5)) (_le (_g (_v 5)) (_v 4)))) (_L (_al (_le (_v 1) (_n 0)) (_bo (_le (_n 2) (_v 3)) (_le (_v 5) (_n 0))))))) (_B 22 (_B 21 (_L (_al (_le (_v 1) (_n 0)) (_al (_le (_n 0) (_v 5)) (_le (_s (_n 1) (_v 5)) (_v 4))))) (_L (_al (_le (_a (_v 0) (_v 1)) (_n 0)) (_le (_v 2) (_n 0))))) (_B 23 (_L (_al (_le (_v 3) (_n 0)) (_al (_le (_n 2) (_v 3)) (_al (_le (_v 5) (_n 0)) (_al (_le (_n 2) (_v 5)) (_le (_v 4) (_n 1))))))) (_L (_al (_le (_s (_s (_v 3) (_v 4)) (_v 5)) (_v 7)) (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_v 7))))))) (_B 28 (_B 26 (_B 25 (_L (_al (_le (_n 0) (_v 7)) (_bo (_le (_s (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 8)) (_m 16 (_v 10))) (_le (_m 16 (_v 10)) (_s (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 8)))))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2501 (_v 4))) (_m 2505 (_v 3))) (_m (-2654) (_v 2))) (_m (-469) (_v 5))) (_m (-2499) (_v 9))) (_m 6551 (_v 0))) (_m (-9999) (_v 1))) (_m 2500 (_v 7))) (_n 0)))) (_B 27 (_L _0) (_L _0))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_L _0)))))) (_J 18 (_J 24 (_J 21 (_E (_v 8) (-1) (_V 4 0x1050104010b021a) (_J 13 (_V 10 0xb46028707960a18cf5828430d40a603bac29554dc0a48c33c28f30ed0a34c3b42890519) (_J 13 (_V 11 0x26a0a102710298270f0a542e6829109c30a3c271428d07f40a302714289350c0a003fa029a0119) (_V 10 0x4980a1c271029814af0a5408b829209c30a3e546c297828c207e0a0052f029a0119)))) (_J 19 (_V 9 0x9c50a1c4e2029814bc0a549c2829319ad0a484e4829113860a3c09342800219) (_V 9 0x9c50a1c4e2029814bc0a544e48293061b0a489c2828213860a3cf3a42800219))) (_J 23 (_J 21 (_E (_v 8) (-1) (_V 4 0x1050104010b021b) (_J 13 (_V 10 0xb46028707960a18cf5828430d40a5c3bac29554dc0a48c33c28f61c10a3587042890519) (_J 13 (_J 22 (_V 11 0x9c40a5c09a8296270f0a542e6829109c30a3c0434297828c0109350c0a0052f029b0119) (_J 22 (_V 10 0x297828409c40a5c1fd0296270f0a542e6829109c30a3c04340424d4302800119) (_J 22 (_V 11 0x9c40a5c09a8296270f0a5424c029109c30a3c0434297828c010937760a0052f029b0119) (_J 22 (_V 10 0x297828409c40a5c1fd0296270f0a544e3829109c30a3c04340424b4602800119) (_V 6 0x11601150111010d01090101))))) (_V 10 0x126028709c40a5c52bc295022e0a48270c28f092f0a34297828c207e0a0052f029b0119)))) (_J 13 (_V 10 0xb46028707960a18c35029733d60a5553702920eeb0a08c33c28f61c10a3587042890519) (_J 13 (_J 19 (_V 10 0x1fd028509c40a5c2978295270f0a4c2e6829109c30a3c0434042437f42800119) (_V 10 0x27102970a5e0a542e6829b138e0a4c9c3c28209c30a3c0434042502982800119)) (_J 19 (_V 9 0x41c3fa428513880a5c52f02954e1a0a4c5cc429113860a3c6fe82800219) (_V 9 0x40a60a1d117029748920a541e5829370bc0a483b4428244550a3e051428d0719))))) (_J 21 (_E (_v 8) (-1) (_V 4 0x1050104010b021b) (_J 13 (_E (_v 2) 0 (_V 10 0xb46028707960a18c3502970eeb0a55537029230cf0a3c64346424cf5829c0519) (_E (_v 8) 3 (_V 9 0x106010401150112010d010b01090101021d) (_J 14 (_V 11 0x40a60a1d03f02840ed10a55c2f029244550a3d117028e3ce90a341e5828c3ce90a243cb029d0719) (_J 14 (_V 10 0xb46028707960a18cf582840eeb0a55537029230cf0a3cc3b428e61f30a24c3502880519) (_J 14 (_V 3 0x10e010d0409) (_J 14 (_V 3 0x11e010d0209) (_V 11 0x3de0a1c5e5c29509c30a3c082429e0bd20a302f3428a09c40a20965028017a40a7405d029c0119))))))) (_J 13 (_V 10 0x297828409c40a5c9c3c29507f40a484e3829109c30a3c4e2428d13890a24b4602800119) (_V 10 0x126028709c40a5c52bc295022e0a48270c28f0a590a70297828c207e0a0052f029b0119)))) (_J 13 (_E (_v 0) 0 (_V 10 0x270f0a1c68189c4029729780a551b7c292270c0a3c503450243bac29b0419) (_V 10 0x4e3828609c40a5c297829507f40a489c3c28209c30a3c14341424b46029b0119)) (_J 13 (_V 10 0x1fd028509c40a5c29782950b9a0a449c3c28209c30a3c4e2428d13890a24d4302800119) (_J 19 (_V 9 0x19970a1c1df02851d4c0a5c7c682950ed10a4ca7dc2921d490a3c1db429b0319) (_V 9 0x40a60a1d117029748920a541e5829370bc0a483b4428244550a3c1dcc29b0719))))))) (_J 23 (_J 21 (_E (_v 8) (-1) (_V 4 0x1050104010b021a) (_J 24 (_V 10 0xf7828701740a141eec29802090a5c5e5c29509c30a3c297828c25940a0052f029a0119) (_J 13 (_V 10 0xf782870a5e0a10271029717970a542f4829209c30a3c4e3428d138d0a2496502800119) (_J 13 (_J 22 (_V 11 0x9c40a5c09a8296270f0a542e6829109c30a3c0434297828c0109350c0a0052f029a0119) (_J 22 (_V 10 0x297828409c40a5c1fd0296270f0a542e6829109c30a3c04340424d4302800119) (_J 22 (_V 11 0x9c40a5c09a8296270f0a5424c029109c30a3c0434297828c010937760a0052f029a0119) (_J 22 (_V 10 0x297828409c40a5c1fd0296270f0a544e3829109c30a3c04340424b4602800119) (_V 6 0x11601150111010d01090101))))) (_V 10 0xf7828701740a14271029717970a54270c28f07bb0a34297828c25940a0052f029a0119))))) (_J 24 (_J 19 (_V 9 0x3de0a1c272428509c40a60297829517970a4c082429209c30a3c37f42800119) (_V 9 0x3de0a1c1eec29802090a5c29782950bd20a4c5e5c28209c30a3c96502800119)) (_J 13 (_V 10 0xf7828709c40a5c29782950bd20a485e5c28209c30a3c4e3428d138d0a2496502800119) (_J 13 (_J 19 (_V 10 0x1fd028509c40a5c2978295270f0a4c2e6829109c30a3c0434042437f42800119) (_V 10 0x27102970a5e0a542e6829b138e0a4c9c3c28209c30a3c0434042502982800119)) (_J 19 (_V 9 0x41c3fa428513880a5c52f02954e1a0a4c5cc429113860a3c6fe82800219) (_V 9 0x3de0a1c27102970a5e0a542f4829317970a08270c28f07bb0a3496502800119)))))) (_J 21 (_E (_v 8) (-1) (_V 4 0x1050104010b021a) (_J 24 (_J 13 (_V 10 0xf782870a5e0a10271029817970a542f4829209c30a3c272428d09c90a2496502800119) (_J 13 (_V 10 0x1fd02850a5e0a102710297270f0a542e6829109c30a3c4e2428d13890a24d4302800119) (_V 10 0x3de0a1c271029817970a5405d029209c30a3e546c297828c25940a0052f029a0119))) (_J 13 (_E (_v 8) 3 (_V 6 0x1040112010d010b0109021c) (_J 14 (_V 10 0x3de0a1e54105e5c29502090a48270c28f09c40a38272428c25940a004e4829c0119) (_J 14 (_V 10 0xf782870a5e0a105e5c2950bd20a48270c28f09c90a384e5c28909c40a2096502800119) (_J 14 (_V 3 0x10e010d0409) (_J 14 (_V 3 0x11d010d0209) (_V 11 0xf7828717970a5405d029209c30a3e5474297828c0a590a28271028825940a0052f029c0119)))))) (_J 13 (_V 10 0x1fd02850a5e0a102710297270f0a542e6829109c30a3c4e2428d13890a24d4302800119) (_V 10 0xf7828709c40a5c5e5c29501740a48270c28f0a590a70297828c25940a0052f029a0119))))) (_J 19 (_V 9 0xf78287050509c40a5c297829517970a4c2f3429209c30a3c37f42800119) (_J 24 (_J 13 (_V 10 0xf7828709c40a6029782950bd20a485e5c28209c30a3c272428d09c90a2496502800119) (_J 13 (_V 10 0x27102970a5e0a542e6829a138e0a4c9c3c28209c30a3c4e2428d13890a2502982800119) (_V 9 0x3de0a1c27102980a5e0a542f4829317970a08270c28f02090a6c96502800119))) (_J 13 (_E (_v 0) 0 (_J 20 (_V 10 0xf7828709c40a5c297829517970a502f4829209c30a3c1434142437f42800119) (_J 20 (_V 10 0x270f0a1c9c4029729780a551b142941a12270c0a3c503450243b4429c0419) (_E (_v 1) 0 (_V 10 0x27102970a5e0a544e382940b9a0a68270c28f050d050919970a009c3c29d0119) (_E (_v 8) 4 (_V 6 0x1150114010d010b0109021e) (_J 14 (_V 10 0x3de0a1e5454082429417970a08270c28f09c40a38272428c25940a004e4829e0119) (_J 14 (_V 10 0xf782870a5e0a542f4829417970a08270c28f09c90a384e5c28909c40a2096502800119) (_J 14 (_V 3 0x10e010d0409) (_J 14 (_V 3 0x11f010d0209) (_V 11 0x3de0a1c05d028317970a08270c28f02090a7c2f4828c0bcd0a28271028825940a005e9029e0119))))))))) (_V 10 0x27102970a5e0a542e6829a138e0a489c3c28209c30a3c14341425029829c0119)) (_J 13 (_V 10 0x27102970a5e0a542e6829a138e0a4c9c3c28209c30a3c4e2428d13890a2502982800119) (_V 9 0x3de0a1c27102970a5e0a542f4829317970a08270c28f0bcd0a7096502800119)))))))) 26 ⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr2,rr3⟩⟩,⟨⟨rr4,rr5⟩,⟨rr6,rr7⟩⟩⟩,⟨⟨⟨rr11,rr12.1⟩,⟨rr12.2,rr13.1⟩⟩,⟨⟨rr13.2,rr17⟩,⟨rr18,rr19.1⟩⟩⟩⟩,⟨⟨⟨⟨rr19.2,rr20⟩,⟨rr21,rr22⟩⟩,⟨⟨rr23,rr24⟩,⟨rr25,rr26⟩⟩⟩,⟨⟨⟨rr30,bad⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g := by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 8*((k-r+w)/8) ∧ 8*((k-r+w)/8) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*8*(g/64) ∧ 8*8*(g/64) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 8*(((2:ℤ)^l*D)/8) ∧ 8*(((2:ℤ)^l*D)/8) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:g ≤ r := by clear * - gr ii iv vn eu en;omega
  have rr22:2*g ≤ w+r ∨ 2*g-i ≤ r := by clear * - far ii iv vn eu en;omega
  have rr23:5*g ≤ 4*r ∨ 2*g ≤ w+r := by clear * - fd ii iv vn eu en;omega
  have rr24:w ≤ r+i ∨ w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wf ii iv vn eu en;omega
  have rr25:w ≤ 2*r+i := by clear * - wc ii iv vn eu en;omega
  have rr26:g-((2:ℤ)^l*D) ≤ 8*((g-(2:ℤ)^l*D)/8) ∧ 8*((g-(2:ℤ)^l*D)/8) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr27:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-8 ≤ 2*8*((k-r+w-8)/16) ∧ 2*8*((k-r+w-8)/16) ≤ k-r+w-8 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2501)*k+(2505)*r+(-2654)*e+(-469)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0 := by clear * - hn;omega
  obtain rr23|rr23 := rr23
  ·linarith only[bad,rr0,rr11,rr12,rr19,rr2,rr23,rr4,rr6,rr7]
  ·linarith only[bad,rr0,rr11,rr12,rr19,rr20,rr21,rr23,rr4,rr7]
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 8*((k-r+w)/8) ∧ 8*((k-r+w)/8) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*8*(g/64) ∧ 8*8*(g/64) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 8*(((2:ℤ)^l*D)/8) ∧ 8*(((2:ℤ)^l*D)/8) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:k ≤ r-w ∧ r-w ≤ k := by clear * - kn ii iv vn eu en;omega
  have rr22:g-((2:ℤ)^l*D) ≤ r+i := by clear * - lg ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 2 ≤ r := by clear * - vr ii iv vn eu en;omega
  have rr24:g-((2:ℤ)^l*D) ≤ 8*((g-(2:ℤ)^l*D)/8) ∧ 8*((g-(2:ℤ)^l*D)/8) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr25:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr26:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-8 ≤ 2*8*((k-r+w-8)/16) ∧ 2*8*((k-r+w-8)/16) ≤ k-r+w-8 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2501)*k+(2505)*r+(-2654)*e+(-469)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (v))) (_B 3 (_L (e)) (_B 4 (_L (r)) (_L (k))))) (_B 8 (_B 6 (_L (w)) (_B 7 (_L (((2:ℤ)^l))) (_L ((r-e)/2)))) (_B 9 (_L (g)) (_B 10 (_L (((2:ℤ)^l*D))) (_L ((g-((2:ℤ)^l*D))/8)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_a (_v 0) (_v 1)) (_n 1))))) (_B 5 (_B 4 (_L (_le (_v 2) (_n 1))) (_L (_le (_n 0) (_v 3)))) (_B 6 (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 4)) (_v 5)))) (_L (_le (_n 8) (_v 6)))))) (_B 10 (_B 8 (_L (_le (_v 6) (_n 8))) (_B 9 (_L (_le (_s (_v 3) (_v 2)) (_m 2 (_v 7)))) (_L (_le (_m 2 (_v 7)) (_s (_v 3) (_v 2)))))) (_B 12 (_B 11 (_L (_le (_m 8 (_v 6)) (_v 8))) (_L (_le (_v 1) (_v 2)))) (_B 13 (_L (_le (_v 4) (_s (_v 3) (_v 5)))) (_L (_le (_s (_v 3) (_v 5)) (_v 4))))))) (_B 21 (_B 17 (_B 15 (_L (_le (_s (_v 8) (_v 9)) (_a (_v 3) (_v 0)))) (_B 16 (_L (_al (_le (_v 1) (_n 0)) (_le (_n 2) (_v 3)))) (_L (_le (_s (_v 8) (_v 9)) (_m 8 (_v 10)))))) (_B 19 (_B 18 (_L (_le (_m 8 (_v 10)) (_s (_v 8) (_v 9)))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2501 (_v 4))) (_m 2505 (_v 3))) (_m (-2654) (_v 2))) (_m (-469) (_v 5))) (_m (-2499) (_v 8))) (_m 6551 (_v 0))) (_m (-9999) (_v 1))) (_m 2500 (_v 9))) (_n 0)))) (_B 20 (_L _0) (_L _0)))) (_B 25 (_B 23 (_B 22 (_L _0) (_L _0)) (_B 24 (_L _0) (_L _0))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_E (_v 7) (-1) (_V 4 0x104010301080213) (_J 15 (_E (_v 2) 0 (_V 10 0xf78285020e0a105e5c28f09c40a38082428d010a080604390a0029782940112) (_E (_v 4) (-1) (_V 8 0x105010d030201090701031501140213) (_E (_v 0) 0 (_E (_v 4) 0 (_V 8 0x105010d010904010317031601140213) (_E (_v 10) 0 (_V 12 0x9a828309c40a409c3c28f01d50a3004281fd0289080619970a0138802980b9a0a5c3fa02930112) (_V 11 0x3de0a142978283020e0a445e5c28f0bd20a38082428d010a0806022b0a0041c02980112))) (_V 10 0x1d00a1429782831fcf0a3c271028e050c010a08060a630a5818a82950112)))) (_E (_v 7) 0 (_V 4 0x103010f01080214) (_E (_v 0) 0 (_E (_v 1) 0 (_E (_v 2) 0 (_V 10 0xf78285020e0a3c271028e02090a340428201810e42800a5e0a5c5e5c2960112) (_E (_v 10) 0 (_V 12 0xf7828509c40a40082428d010a0bd20a24201837f42804e200a6005d029717970a585e902940112) (_V 11 0x3de0a142978283020e0a442f4828e02090a340428201808ac28010700a605e5c2960112))) (_E (_v 4) 2 (_V 8 0x105010d010b01090317051603150214) (_E (_v 10) 0 (_V 12 0x9a828309c40a40075428c270f0a0804281fd0289080640a60a0138802980b9a0a5c3fa02940112) (_E (_v 7) 3 (_V 7 0x1030111010e0108021908180115) (_E (_v 4) 4 (_V 8 0x105010d010b0109031a021905160315) (_E (_v 10) 1 (_V 12 0x9a828309c40a40075428c270f0a0804281fd0289080640a60a01388029b0b9a0a683fa02990112) (_E (_v 7) 7 (_V 7 0x1030111010e0108081b0115021c) (_V 11 0x3de0a147f9c28309c40a38082428d17970a2c04280838289080604390a00107029c0112)))))))) (_V 11 0x3de0a14214028309c40a38082428d17970a080428083828908061bd00a5410702940112))))) 19 ⟨⟨⟨⟨rr0,⟨rr1,rr2⟩⟩,⟨⟨rr4,rr5⟩,⟨rr7,rr12.1⟩⟩⟩,⟨⟨rr12.2,⟨rr13.1,rr13.2⟩⟩,⟨⟨rr19,rr20⟩,⟨rr21.1,rr21.2⟩⟩⟩⟩,⟨⟨⟨rr22,⟨rr23,rr24.1⟩⟩,⟨⟨rr24.2,bad⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 8*((k-r+w)/8) ∧ 8*((k-r+w)/8) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*8*(g/64) ∧ 8*8*(g/64) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 8*(((2:ℤ)^l*D)/8) ∧ 8*(((2:ℤ)^l*D)/8) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wm ii iv vn eu en;omega
  have rr22:w ≤ 2*r+i-4*v := by clear * - wv ii iv vn eu en;omega
  have rr23:5*w ≤ 4*g+4*r-2*e+5*i+2 := by clear * - wp ii iv vn eu en;omega
  have rr24:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a := by clear * - va ii iv vn eu en;omega
  have rr25:g-((2:ℤ)^l*D) ≤ 8*((g-(2:ℤ)^l*D)/8) ∧ 8*((g-(2:ℤ)^l*D)/8) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr26:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-8 ≤ 2*8*((k-r+w-8)/16) ∧ 2*8*((k-r+w-8)/16) ≤ k-r+w-8 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2501)*k+(2505)*r+(-2654)*e+(-469)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 7 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (v)) (_L (e)))) (_B 5 (_B 4 (_L (k)) (_L (w))) (_B 6 (_L (a)) (_L (((2:ℤ)^l)))))) (_B 10 (_B 8 (_L (((2:ℤ)^l*D))) (_B 9 (_L (r)) (_L ((r-e)/2)))) (_B 12 (_B 11 (_L ((k-r+w)/8)) (_L (g))) (_B 13 (_L (g/64)) (_L ((k-r+w-8)/16)))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_v 1)))) (_B 3 (_L (_le (_a (_v 0) (_v 1)) (_n 1))) (_L (_le (_v 2) (_n 1))))) (_B 6 (_B 5 (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 3)) (_v 4)))) (_L (_le (_n 0) (_v 5)))) (_B 7 (_L (_le (_g (_v 6)) (_v 7))) (_L (_le (_n 8) (_v 6)))))) (_B 12 (_B 10 (_B 9 (_L (_le (_v 6) (_n 8))) (_L (_le (_s (_v 8) (_v 2)) (_m 2 (_v 9))))) (_B 11 (_L (_le (_m 2 (_v 9)) (_s (_v 8) (_v 2)))) (_L (_le (_a (_s (_v 3) (_v 8)) (_v 4)) (_m 8 (_v 10)))))) (_B 14 (_B 13 (_L (_le (_m 8 (_v 10)) (_a (_s (_v 3) (_v 8)) (_v 4)))) (_L (_le (_v 11) (_m 64 (_v 12))))) (_B 15 (_L (_le (_m 64 (_v 12)) (_v 11))) (_L (_le (_m 8 (_v 6)) (_v 11))))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L (_le (_v 1) (_v 2))) (_L (_le (_v 4) (_s (_a (_m 2 (_v 11)) (_v 5)) (_v 8))))) (_B 19 (_L (_le (_s (_a (_m 2 (_v 11)) (_v 5)) (_v 8)) (_v 4))) (_L (_le (_v 4) (_s (_a (_m 2 (_v 8)) (_v 0)) (_m 4 (_v 1))))))) (_B 22 (_B 21 (_L (_le (_m 5 (_v 4)) (_a (_a (_s (_a (_m 4 (_v 11)) (_m 4 (_v 8))) (_m 2 (_v 2))) (_m 5 (_v 0))) (_n 2)))) (_L (_al (_le (_v 1) (_n 0)) (_bo (_le (_v 5) (_n 1)) (_le (_n 1) (_v 5)))))) (_B 23 (_L (_al (_le (_n 0) (_v 7)) (_bo (_le (_s (_a (_s (_v 3) (_v 8)) (_v 4)) (_n 8)) (_m 16 (_v 13))) (_le (_m 16 (_v 13)) (_s (_a (_s (_v 3) (_v 8)) (_v 4)) (_n 8)))))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2501 (_v 3))) (_m 2505 (_v 8))) (_m (-2654) (_v 2))) (_m (-469) (_v 4))) (_m (-2499) (_v 11))) (_m 6551 (_v 0))) (_m (-9999) (_v 1))) (_m 2500 (_v 7))) (_n 0)))))) (_B 28 (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_L _0)))))) (_J 22 (_V 11 0x9c50a10a74828313880a5811f42930a980a48545829001aa0a3c35402870a980a1445882800217) (_E (_v 10) 10 (_E (_v 13) 4 (_J 21 (_V 12 0x7ca028433d60a0c35dc29646ab0a548dd8292161d0a3e005028730d40a188dd8285227b0a035dc029a0517) (_E (_v 0) 0 (_E (_v 1) 0 (_V 12 0x7ca028433d60a0c35dc29623760a6c8dd8292161d0a3e005028730d40a1889ec28046ab0a775dc029a0517) (_E (_v 9) 24 (_V 12 0x10405030216031b0312060f050930070a1e041d031c201a) (_E (_v 12) 1 (_V 13 0x9c50a101d14283061b0a6c186c292270a0a081d4028d0d770a284e2028813880a18f3a428001d4000e7c6bb829e0217) (_V 13 0x1f280a10cf582830d770a588dd829b23760a491aac282161d0a38c35028830d40a19a4982800587400e7f5dc029a0517)))) (_V 12 0x7ca028433d60a0c35dc29623760a6c8dd829246ab0a08587428f80140a1cc35028669260a735dc029a0517))) (_V 4 0x118010b101a0819)) (_E (_v 0) 0 (_E (_v 9) 21 (_E (_v 2) 0 (_V 10 0x1130112020f0309100701050401031c061b011a) (_E (_v 9) 20 (_V 9 0x70301140512060f090930070505121d051a) (_E (_v 3) 45 (_E (_v 12) 1 (_V 10 0x450103414300428040029f051e021d031c051a2819) (_V 9 0x1c0c04501448183824241414060029f121b051a)) (_J 21 (_E (_v 12) 1 (_V 12 0x1a4c283c34b0a54075429438230a34a66428a30d40a20c35028676ca0a0038230039f30d90a794cc829d0517) (_V 9 0x1c0c04501448183824241414060029f121b051a)) (_V 9 0x703051f01140512060f09093007121b051a))))) (_J 21 (_E (_v 12) 1 (_V 13 0x22830a540948294048c0a404c2c28d09c50a30291828a09c40a2027102860dfd0a00130b0039c148c0a6d38a02990117) (_V 12 0x271428414bc0a0c5458295047d0a4c2a6029201aa0a384e2028813880a182a6028511620a01aa0029c0217)) (_E (_v 12) 1 (_V 14 0x2e682950b9a0a44532829012450a0883dc28d09c50a307ca028a09c40a2027102862bdc0a0020f70039d3e500a6d38a02990117) (_V 12 0x271428414bc0a0c2a6029c047d0a4c2a6029215160a0806a828e13880a204e2028626780a01aa0029d0217)))) (_E (_v 12) 1 (_V 12 0x6dd028301d30a5066bc2930e710a08925428d1d4f0a3075302881d4c0a1824950039b38680a6ba9e02990317) (_V 12 0x271428414bc0a0c11f42930a980a48545828201aa0a384e2028813880a182a602856a800a6c99e029a0217))))) 24 ⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr2,rr4⟩⟩,⟨⟨rr7,rr10⟩,⟨rr11,rr12.1⟩⟩⟩,⟨⟨⟨rr12.2,rr13.1⟩,⟨rr13.2,rr14.1⟩⟩,⟨⟨rr14.2,rr15.1⟩,⟨rr15.2,rr19⟩⟩⟩⟩,⟨⟨⟨⟨rr20,rr21.1⟩,⟨rr21.2,rr22⟩⟩,⟨⟨rr23,rr24⟩,⟨rr28,bad⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)

def T75L228 : ueU  :=  ⟨2501,2504,-4999,-472,-2499,6551,-9999,2500,7029⟩
theorem T75gL228 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=6) : T75L228.Good72 0 j l  :=  by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩ := u4V ft lj
 have pd:64∣(2:ℤ)^l := show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l := dvd_trans (by decide : (2:ℤ)∣64) pd
 have gd:512∣g := (mul_dvd_mul_left 8 pd).trans gg
 have td := pd.trans tt
 have ds := pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g := fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0)  :=  (ng hn).1
 have lh:(2:ℤ)^l=64 := by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0)  :=  (ng hn).2
 have cs := ft.cases
 have an := ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩ := ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L228,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd := node g0
  have sh := sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:64 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 64 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 64*((k-r+w)/64) ∧ 64*((k-r+w)/64) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*64*(g/512) ∧ 8*64*(g/512) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 64*(((2:ℤ)^l*D)/64) ∧ 64*(((2:ℤ)^l*D)/64) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:g ≤ 0 ∧ 0 ≤ g := by clear * - g0 ii iv vn eu en;omega
  have rr20:w ≤ r+i := by clear * - wi ii iv vn eu en;omega
  have rr21:0 ≤ w ∨ -w ≤ k := by clear * - zero ii iv vn eu en;omega
  have rr22:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0 := by clear * - z3 ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k := by clear * - z3 ii iv vn eu en;omega
  have rr24:i+v ≤ 0 ∨ e ≤ 0 := by clear * - nd ii iv vn eu en;omega
  have rr25:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w ∨ k ≤ 1 := by clear * - sh ii iv vn eu en;omega
  have rr26:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D) := by clear * - zl ii iv vn eu en;omega
  have rr27:g-((2:ℤ)^l*D) ≤ 64*((g-(2:ℤ)^l*D)/64) ∧ 64*((g-(2:ℤ)^l*D)/64) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr28:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr30:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-64 ≤ 2*64*((k-r+w-64)/128) ∧ 2*64*((k-r+w-64)/128) ≤ k-r+w-64 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2501)*k+(2504)*r+(-4999)*e+(-472)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7029)*0 ≤ 0 := by clear * - hn g0;omega
  exact _go 120 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (v))) (_B 3 (_L (e)) (_B 4 (_L (r)) (_L (k))))) (_B 8 (_B 6 (_L (w)) (_B 7 (_L (((2:ℤ)^l))) (_L (((2:ℤ)^l*D))))) (_B 9 (_L ((r-e)/2)) (_B 10 (_L (g)) (_L ((k-r+w-64)/128)))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_a (_v 0) (_v 1)) (_n 1))))) (_B 5 (_B 4 (_L (_le (_v 2) (_n 1))) (_L (_le (_n 0) (_v 3)))) (_B 6 (_L (_le (_n 0) (_a (_v 4) (_v 0)))) (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 4)) (_v 5))))))) (_B 11 (_B 9 (_B 8 (_L (_le (_g (_v 6)) (_v 7))) (_L (_le (_n 64) (_v 6)))) (_B 10 (_L (_le (_v 6) (_n 64))) (_L (_le (_s (_v 3) (_v 2)) (_m 2 (_v 8)))))) (_B 13 (_B 12 (_L (_le (_m 2 (_v 8)) (_s (_v 3) (_v 2)))) (_L (_al (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_g (_v 6))) (_al (_le (_v 6) (_a (_s (_v 4) (_v 3)) (_v 5))) (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 0)) (_le (_n 0) (_a (_s (_v 4) (_v 3)) (_v 5)))))))) (_B 14 (_L (_al (_le (_n 0) (_v 7)) (_al (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_m (-3) (_v 6))) (_al (_le (_m 3 (_v 6)) (_a (_s (_v 4) (_v 3)) (_v 5))) (_al (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_v 6)) (_le (_v 6) (_a (_s (_v 4) (_v 3)) (_v 5)))) (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_g (_v 6))) (_le (_g (_v 6)) (_a (_s (_v 4) (_v 3)) (_v 5))))))))) (_L (_le (_v 9) (_n 0))))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L (_le (_n 0) (_v 9))) (_L (_le (_v 5) (_a (_v 3) (_v 0))))) (_B 18 (_L (_al (_le (_n 0) (_v 5)) (_le (_g (_v 5)) (_v 4)))) (_L (_al (_le (_v 1) (_n 0)) (_bo (_le (_n 2) (_v 3)) (_le (_v 5) (_n 0))))))) (_B 21 (_B 20 (_L (_al (_le (_v 1) (_n 0)) (_al (_le (_n 0) (_v 5)) (_le (_s (_n 1) (_v 5)) (_v 4))))) (_L (_al (_le (_a (_v 0) (_v 1)) (_n 0)) (_le (_v 2) (_n 0))))) (_B 22 (_L (_al (_le (_v 3) (_n 0)) (_al (_le (_n 2) (_v 3)) (_al (_le (_v 5) (_n 0)) (_al (_le (_n 2) (_v 5)) (_le (_v 4) (_n 1))))))) (_L (_al (_le (_s (_s (_v 3) (_v 4)) (_v 5)) (_v 7)) (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_v 7))))))) (_B 27 (_B 25 (_B 24 (_L (_al (_le (_n 0) (_v 7)) (_bo (_le (_s (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 64)) (_m 128 (_v 10))) (_le (_m 128 (_v 10)) (_s (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 64)))))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2501 (_v 4))) (_m 2504 (_v 3))) (_m (-4999) (_v 2))) (_m (-472) (_v 5))) (_m (-2499) (_v 9))) (_m 6551 (_v 0))) (_m (-9999) (_v 1))) (_m 2500 (_v 7))) (_m 7029 (_n 0))) (_n 0)))) (_B 26 (_L _0) (_L _0))) (_B 29 (_B 28 (_L _0) (_L _0)) (_B 30 (_L _0) (_L _0)))))) (_J 23 (_J 17 (_J 20 (_E (_v 8) (-1) (_V 4 0x1040103010a0219) (_J 12 (_V 10 0x241428601830a144e1c28309c40a5c0bec29410f50a44270c28e09c80a3027202880118) (_J 12 (_V 10 0x1fc028413870a0c2710297270f0a502e7429009c30a38271428c09c50a20d4242800118) (_E (_v 2) 0 (_V 9 0x40a60a181e3c284445c0a5c3b4429470a70a45115428e3ce90a3222c429b0718) (_E (_v 4) 0 (_V 8 0x1060314011a010b0701031c011b0219) (_V 10 0x2e5c28309c40a5c9c3c29409c30a38076028c07f00a2d02982800b9d0a703f802990118)))))) (_J 18 (_V 9 0x9c50a184e4028413880a5c9c38294270a0a48185429113860a38577c2800218) (_V 9 0x9c50a184e20297270e0a504e4029206150a449c2828213860a38f3a42800218))) (_J 20 (_E (_v 8) (-1) (_V 4 0x1040103010a0219) (_J 12 (_V 10 0xf7c28613870a0c271029717930a502f3c29109c30a38272028c09c80a2096342800118) (_J 12 (_V 10 0x1fc028413870a0c2710297270f0a502e7429009c30a38271428c09c50a20d4242800118) (_E (_v 2) 0 (_V 9 0x3df0a18272028409c40a5c5e4c29402070a44270c28e258d0a004e1c29b0118) (_E (_v 4) 0 (_V 8 0x1060314011a010b0701031c011b0219) (_V 10 0x2e5c28309c40a5c9c3c29409c30a38076028c07f00a2d02982800b9d0a703f802990118)))))) (_J 18 (_V 9 0x3df0a18272028409c40a5c4e1c29417930a48081c29109c30a3837e82800118) (_J 12 (_V 10 0xf7c28609c40a5c4e1c2940bcf0a445e4c28209c30a38272028c09c80a2096342800118) (_J 12 (_V 10 0x271029713870a502e74299138d0a489c3c28209c30a38271428c09c50a2102982800118) (_V 9 0x3df0a18271029713870a502f3c29217930a08270c28e02070a6896342800118)))))) (_J 22 (_J 20 (_J 17 (_E (_v 8) (-1) (_V 4 0x1040103010a021a) (_J 12 (_V 10 0x241428601830a144e1c28309c40a580bec29410f50a44270c28e138c0a304e302880118) (_J 12 (_J 21 (_V 11 0x9c40a582e5c295270f0a502e7429009c30a3804304e1c28b010835090a009c3829a0118) (_J 21 (_E (_v 8) 0 (_V 4 0x1030115010a021b) (_V 11 0xb970a0c2710296270f0a502e7429009c30a3804301fc028b010835090a003f8029b0118)) (_J 21 (_V 11 0x27102960b970a549c3c294061009c30a3804304e1c28b010840a00a009c3829a0118) (_J 21 (_E (_v 8) 0 (_V 7 0x103011501140110010a0101021b) (_V 11 0xb970a0c2710296270f0a502e7429009c30a3804301fc028b010835090a003f8029b0118)) (_V 6 0x11501140110010c01080101))))) (_E (_v 2) 0 (_V 9 0x40a60a181e3c284445c0a583b4429470a70a45115428e81450a3222c429c0718) (_E (_v 4) 0 (_V 8 0x1060314011b010b0701031d011c021a) (_V 10 0x2e5c28309c40a589c3c29409c30a382e7028c07f00a2d02982800b9d0a743f8029a0118)))))) (_E (_v 8) (-1) (_V 4 0x1040103010a021a) (_J 12 (_V 10 0xf7c28613870a0c271029617930a502f3c29109c30a384e3028c138c0a2096342800118) (_J 12 (_J 21 (_V 11 0x9c40a582e5c295270f0a502e7429009c30a3804304e1c28b010835090a009c3829a0118) (_J 21 (_E (_v 8) 0 (_V 4 0x1030115010a021b) (_V 11 0xb970a0c2710296270f0a502e7429009c30a3804301fc028b010835090a003f8029b0118)) (_J 21 (_V 11 0x27102960b970a549c3c294061009c30a3804304e1c28b010840a00a009c3829a0118) (_J 21 (_E (_v 8) 0 (_V 7 0x103011501140110010a0101021b) (_V 11 0xb970a0c2710296270f0a502e7429009c30a3804301fc028b010835090a003f8029b0118)) (_V 6 0x11501140110010c01080101))))) (_E (_v 2) 0 (_V 9 0x3df0a182f3c28409c40a585e4c29409c30a381ef428c258d0a004e1c29c0118) (_E (_v 4) 0 (_V 8 0x1060314011b010b0701031d011c021a) (_V 10 0x2e5c28309c40a589c3c29409c30a382e7028c07f00a2d02982800b9d0a743f8029a0118))))))) (_J 12 (_V 10 0x2e7428507f00a10271029613870a509c3c28209c30a382e7028c0b9c0a20d4242800118) (_J 12 (_J 18 (_V 10 0x1fc028409c40a584e1c294270f0a482e7429009c30a380430042037e82800118) (_V 10 0x271029613870a502e7429a138d0a489c3c28209c30a380430042102982800118)) (_J 18 (_V 9 0x4183f8428413880a589c382944e1a0a485cdc29013860a386fd02800218) (_V 9 0x3df0a18271029613870a502f3c29217930a08270c28e07bd0a3096342800118))))) (_J 17 (_J 20 (_E (_v 8) (-1) (_V 4 0x1040103010a021a) (_J 12 (_E (_v 2) 0 (_V 10 0x241428601830a14271029602fb0a5043d429109c30a38103010204e1c29b0118) (_E (_v 8) 31 (_V 9 0x105010301140111010c010a01080101021c) (_J 13 (_V 11 0x40a60a1a04882830ed10a51c29c29144550a39117028d3ce90a301e3c28b3ce90a203c7829c0718) (_J 13 (_V 10 0x241428601830a144e1c28302fb0a5043d429109c30a38272028d13940a2027102870118) (_J 13 (_V 3 0x10d010c0408) (_J 13 (_V 3 0x11d010c0208) (_E (_v 4) 0 (_V 9 0x1060314011d010b01090701031e021c011b) (_V 10 0x4e0c28309c40a589c3c29407ec0a44270c28e040b40a60a004e2429e081c0118)))))))) (_J 12 (_V 10 0x1fc028413870a0c2710296270f0a502e7429009c30a384e2428c13890a20d4242800118) (_E (_v 2) 0 (_V 9 0x40a60a181e3c284445c0a583b4429470a70a45115428e07730a6e22c429c0718) (_E (_v 4) 0 (_V 8 0x1060314011b010b0701031d011c021a) (_V 10 0x4e0c28309c40a589c3c29407ec0a44270c28e040b40a60a004e2429d081a0118)))))) (_J 12 (_E (_v 0) 0 (_V 10 0x270f0a1858149c402964e1c0a511b3c291270c0a38403040203b9c29a0418) (_V 10 0x4e3428509c40a584e1c29407f00a449c3c28209c30a3810301020b46429a0118)) (_J 12 (_V 10 0x1fc028409c40a584e1c2940b9d0a409c3c28209c30a384e2428c13890a20d4242800118) (_J 18 (_V 9 0x19970a181de42841d4c0a58ea542940ed10a48a7b82911d490a381db429a0318) (_V 9 0x40a60a19117029688b10a501e3c29270a70a443b4428244550a381dcc29a0718))))) (_J 20 (_E (_v 8) (-1) (_V 4 0x1040103010a021a) (_J 12 (_E (_v 2) 0 (_V 10 0xf7c28609c40a585e4c2940bcf0a44270c28e040c0408258d0a004e1c29b0118) (_E (_v 8) 31 (_V 6 0x1030111010c010a0108021c) (_J 13 (_V 10 0xf7c28609bf0a0c5e4c29402070a44270c28e09c40a34272028b258d0a004e4029c0118) (_J 13 (_V 10 0xf7c28613870a0c5e4c2940bcf0a44270c28e09c80a344e5028809c40a1c96342800118) (_J 13 (_V 3 0x10d010c0408) (_J 13 (_V 3 0x11d010c0208) (_E (_v 4) 0 (_V 9 0x1060314011d010b01090701031e021c011b) (_V 11 0xb970a0c0760296270f0a50270c28e07f00a2c1fb028907ec0a1d02982800b9d0a783f8029c0118)))))))) (_J 12 (_V 10 0x1fc028413870a0c2710296270f0a502e7429009c30a384e2428c13890a20d4242800118) (_E (_v 2) 0 (_V 9 0xf7c286040409c40a585e4c2940bcb0a44270c28e258d0a004e1c29c0118) (_E (_v 4) 0 (_V 8 0x1060314011b010b0701031d011c021a) (_V 10 0x2e5c28309c40a589c3c29409c30a381fb029b07f00a2d02982800b9d0a743f8029a0118)))))) (_J 18 (_V 9 0xf7c286040409c40a584e1c29417930a482f2c29109c30a3837e82800118) (_J 12 (_E (_v 0) 0 (_J 19 (_V 10 0xf7c28609c40a584e1c29417930a4c2f3c29109c30a381030102037e82800118) (_J 19 (_V 10 0x270f0a189c402964e1c0a511ae42931611270c0a38403040203b4429b0418) (_E (_v 1) 0 (_V 10 0x271029613870a504e342930b9d0a68270c28e040c040819970a009c3c29c0118) (_E (_v 8) 32 (_V 6 0x1140113010c010a0108021d) (_J 13 (_V 10 0xf7c28609bf0a50081c29317930a08270c28e09c40a34272028b258d0a004e4029d0118) (_J 13 (_V 10 0xf7c28613870a502f3c29317930a08270c28e09c80a344e5028809c40a1c96342800118) (_J 13 (_V 3 0x10d010c0408) (_J 13 (_V 3 0x11e010c0208) (_V 11 0x3df0a181ee029417930a08270c28e02070a782f3c28b0bcb0a242710287258d0a005e7829d0118))))))))) (_V 10 0x271029613870a502e7429a138d0a449c3c28209c30a3810301021029829b0118)) (_J 12 (_V 10 0x271029613870a502e7429a138d0a489c3c28209c30a384e2428c13890a2102982800118) (_V 9 0x3df0a18271029613870a502f3c29217930a08270c28e0bcb0a6c96342800118)))))))) 25 ⟨⟨⟨⟨rr0,⟨rr1,rr2⟩⟩,⟨⟨rr4,rr5⟩,⟨rr6,rr7⟩⟩⟩,⟨⟨⟨rr11,rr12.1⟩,⟨rr12.2,rr13.1⟩⟩,⟨⟨rr13.2,rr17⟩,⟨rr18,rr19.1⟩⟩⟩⟩,⟨⟨⟨⟨rr19.2,rr20⟩,⟨rr21,rr22⟩⟩,⟨⟨rr23,rr24⟩,⟨rr25,rr26⟩⟩⟩,⟨⟨⟨rr30,bad⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g := by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:64 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 64 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 64*((k-r+w)/64) ∧ 64*((k-r+w)/64) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*64*(g/512) ∧ 8*64*(g/512) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 64*(((2:ℤ)^l*D)/64) ∧ 64*(((2:ℤ)^l*D)/64) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:g ≤ r := by clear * - gr ii iv vn eu en;omega
  have rr22:2*g ≤ w+r ∨ 2*g-i ≤ r := by clear * - far ii iv vn eu en;omega
  have rr23:5*g ≤ 4*r ∨ 2*g ≤ w+r := by clear * - fd ii iv vn eu en;omega
  have rr24:w ≤ r+i ∨ w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wf ii iv vn eu en;omega
  have rr25:w ≤ 2*r+i := by clear * - wc ii iv vn eu en;omega
  have rr26:g-((2:ℤ)^l*D) ≤ 64*((g-(2:ℤ)^l*D)/64) ∧ 64*((g-(2:ℤ)^l*D)/64) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr27:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-64 ≤ 2*64*((k-r+w-64)/128) ∧ 2*64*((k-r+w-64)/128) ≤ k-r+w-64 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2501)*k+(2504)*r+(-4999)*e+(-472)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7029)*e ≤ 0 := by clear * - hn;omega
  obtain rr23|rr23 := rr23
  ·linarith only[bad,rr0,rr11,rr12,rr19,rr2,rr20,rr23,rr6,rr7]
  ·linarith only[bad,rr0,rr11,rr12,rr19,rr2,rr20,rr21,rr23,rr7]
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:64 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 64 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 64*((k-r+w)/64) ∧ 64*((k-r+w)/64) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*64*(g/512) ∧ 8*64*(g/512) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 64*(((2:ℤ)^l*D)/64) ∧ 64*(((2:ℤ)^l*D)/64) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:k ≤ r-w ∧ r-w ≤ k := by clear * - kn ii iv vn eu en;omega
  have rr22:g-((2:ℤ)^l*D) ≤ r+i := by clear * - lg ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 2 ≤ r := by clear * - vr ii iv vn eu en;omega
  have rr24:g-((2:ℤ)^l*D) ≤ 64*((g-(2:ℤ)^l*D)/64) ∧ 64*((g-(2:ℤ)^l*D)/64) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr25:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr26:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-64 ≤ 2*64*((k-r+w-64)/128) ∧ 2*64*((k-r+w-64)/128) ≤ k-r+w-64 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2501)*k+(2504)*r+(-4999)*e+(-472)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7029)*e ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (v))) (_B 3 (_L (e)) (_B 4 (_L (r)) (_L (k))))) (_B 8 (_B 6 (_L (w)) (_B 7 (_L (((2:ℤ)^l))) (_L ((r-e)/2)))) (_B 9 (_L (g)) (_B 10 (_L (((2:ℤ)^l*D))) (_L ((g-((2:ℤ)^l*D))/64)))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_a (_v 0) (_v 1)) (_n 1))) (_L (_le (_v 2) (_n 1))))) (_B 4 (_L (_le (_n 0) (_v 3))) (_B 5 (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 4)) (_v 5)))) (_L (_le (_n 64) (_v 6)))))) (_B 9 (_B 7 (_L (_le (_v 6) (_n 64))) (_B 8 (_L (_le (_s (_v 3) (_v 2)) (_m 2 (_v 7)))) (_L (_le (_m 2 (_v 7)) (_s (_v 3) (_v 2)))))) (_B 10 (_L (_le (_m 8 (_v 6)) (_v 8))) (_B 11 (_L (_le (_v 1) (_v 2))) (_L (_le (_v 4) (_s (_v 3) (_v 5)))))))) (_B 18 (_B 15 (_B 13 (_L (_le (_s (_v 3) (_v 5)) (_v 4))) (_B 14 (_L (_le (_s (_v 8) (_v 9)) (_a (_v 3) (_v 0)))) (_L (_al (_le (_v 1) (_n 0)) (_le (_n 2) (_v 3)))))) (_B 16 (_L (_le (_s (_v 8) (_v 9)) (_m 64 (_v 10)))) (_B 17 (_L (_le (_m 64 (_v 10)) (_s (_v 8) (_v 9)))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2501 (_v 4))) (_m 2504 (_v 3))) (_m (-4999) (_v 2))) (_m (-472) (_v 5))) (_m (-2499) (_v 8))) (_m 6551 (_v 0))) (_m (-9999) (_v 1))) (_m 2500 (_v 9))) (_m 7029 (_v 2))) (_n 0)))))) (_B 21 (_B 19 (_L _0) (_B 20 (_L _0) (_L _0))) (_B 22 (_L _0) (_B 23 (_L _0) (_L _0)))))) (_J 14 (_V 10 0xf7c284020b0a0c3e9428e09c40a34081c28c07ee0a280424201410d82800111) (_E (_v 0) 0 (_E (_v 1) 0 (_V 10 0xf7c284020b0a38271028d02070a301fb828a0109080504360a003e942930111) (_E (_v 7) 0 (_V 4 0x102010e01070214) (_E (_v 4) 2 (_V 8 0x104010c010a01080315021405130312) (_E (_v 7) 1 (_V 11 0x9c40a34076028b061a0a2883d4281010901d40a1c2014c32028003a80a582e742950111) (_E (_v 10) 0 (_V 12 0xf7c28409c40a3c081c28c13bd0a280f5828101090bcf0a20201447402800271000e5c5e782960111) (_V 11 0x3df0a10082c2900bcf0a34081c28c07ee0a283e942810109080511d00a020b002970111)))))) (_V 10 0xf7c284020b0a38271028d02070a301fb828a0fa50a04042420144f6c2920111))) 18 ⟨⟨⟨⟨rr0,⟨rr2,rr4⟩⟩,⟨rr5,⟨rr7,rr12.1⟩⟩⟩,⟨⟨rr12.2,⟨rr13.1,rr13.2⟩⟩,⟨rr19,⟨rr20,rr21.1⟩⟩⟩⟩,⟨⟨⟨rr21.2,⟨rr22,rr23⟩⟩,⟨rr24.1,⟨rr24.2,bad⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:64 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 64 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 64*((k-r+w)/64) ∧ 64*((k-r+w)/64) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*64*(g/512) ∧ 8*64*(g/512) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 64*(((2:ℤ)^l*D)/64) ∧ 64*(((2:ℤ)^l*D)/64) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wm ii iv vn eu en;omega
  have rr22:w ≤ 2*r+i-4*v := by clear * - wv ii iv vn eu en;omega
  have rr23:5*w ≤ 4*g+4*r-2*e+5*i+2 := by clear * - wp ii iv vn eu en;omega
  have rr24:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a := by clear * - va ii iv vn eu en;omega
  have rr25:g-((2:ℤ)^l*D) ≤ 64*((g-(2:ℤ)^l*D)/64) ∧ 64*((g-(2:ℤ)^l*D)/64) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr26:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-64 ≤ 2*64*((k-r+w-64)/128) ∧ 2*64*((k-r+w-64)/128) ≤ k-r+w-64 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2501)*k+(2504)*r+(-4999)*e+(-472)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7029)*e ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 7 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (v)) (_L (e)))) (_B 5 (_B 4 (_L (k)) (_L (w))) (_B 6 (_L (a)) (_L (((2:ℤ)^l)))))) (_B 10 (_B 8 (_L (((2:ℤ)^l*D))) (_B 9 (_L (r)) (_L ((r-e)/2)))) (_B 12 (_B 11 (_L ((k-r+w)/64)) (_L (g))) (_B 13 (_L (g/512)) (_L ((k-r+w-64)/128)))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_a (_v 0) (_v 1)) (_n 1))) (_L (_le (_n 0) (_v 2))))) (_B 5 (_B 4 (_L (_le (_v 2) (_n 1))) (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 3)) (_v 4))))) (_B 6 (_L (_le (_n 0) (_v 5))) (_L (_le (_g (_v 6)) (_v 7)))))) (_B 11 (_B 9 (_B 8 (_L (_le (_n 64) (_v 6))) (_L (_le (_v 6) (_n 64)))) (_B 10 (_L (_le (_s (_v 8) (_v 2)) (_m 2 (_v 9)))) (_L (_le (_m 2 (_v 9)) (_s (_v 8) (_v 2)))))) (_B 13 (_B 12 (_L (_le (_a (_s (_v 3) (_v 8)) (_v 4)) (_m 64 (_v 10)))) (_L (_le (_m 64 (_v 10)) (_a (_s (_v 3) (_v 8)) (_v 4))))) (_B 14 (_L (_le (_v 11) (_m 512 (_v 12)))) (_L (_le (_m 512 (_v 12)) (_v 11))))))) (_B 22 (_B 18 (_B 16 (_L (_le (_m 8 (_v 6)) (_v 11))) (_B 17 (_L (_le (_v 1) (_v 2))) (_L (_le (_v 4) (_s (_a (_m 2 (_v 11)) (_v 5)) (_v 8)))))) (_B 20 (_B 19 (_L (_le (_s (_a (_m 2 (_v 11)) (_v 5)) (_v 8)) (_v 4))) (_L (_le (_v 4) (_s (_a (_m 2 (_v 8)) (_v 0)) (_m 4 (_v 1)))))) (_B 21 (_L (_le (_m 5 (_v 4)) (_a (_a (_s (_a (_m 4 (_v 11)) (_m 4 (_v 8))) (_m 2 (_v 2))) (_m 5 (_v 0))) (_n 2)))) (_L (_al (_le (_v 1) (_n 0)) (_bo (_le (_v 5) (_n 1)) (_le (_n 1) (_v 5)))))))) (_B 26 (_B 24 (_B 23 (_L (_al (_le (_n 0) (_v 7)) (_bo (_le (_s (_a (_s (_v 3) (_v 8)) (_v 4)) (_n 64)) (_m 128 (_v 13))) (_le (_m 128 (_v 13)) (_s (_a (_s (_v 3) (_v 8)) (_v 4)) (_n 64)))))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2501 (_v 3))) (_m 2504 (_v 8))) (_m (-4999) (_v 2))) (_m (-472) (_v 4))) (_m (-2499) (_v 11))) (_m 6551 (_v 0))) (_m (-9999) (_v 1))) (_m 2500 (_v 7))) (_m 7029 (_v 2))) (_n 0)))) (_B 25 (_L _0) (_L _0))) (_B 28 (_B 27 (_L _0) (_L _0)) (_B 29 (_L _0) (_L _0)))))) (_J 22 (_V 11 0x1d4f0a103e782833a980a5835ec2931fba0a48fcc829004e20a3c9c402871fba0a14d0882800617) (_E (_v 10) 10 (_E (_v 13) 4 (_V 12 0x7ca82840d7b0a588db429227a60a407bf4281160b0a3dfe1028730d40a188db428541720a001af60039a0517) (_V 4 0x118010b801a4019)) (_E (_v 0) 0 (_E (_v 9) 170 (_V 9 0x70301140512060f090930070505121b051a) (_J 21 (_E (_v 12) 1 (_V 13 0x511e0a542e74294722d0a417d0c28d30d90a30cd3428a30d40a20c35028645e20a02fa180039c669a0a6c30d9003990517) (_V 12 0x753c2840f9e0a5435ec2931fba0a48be5029004e20a38ea602883a980a187ee828534220a0027100039c0617)) (_E (_v 12) 1 (_V 14 0x9020b9d0a542e74291270f0a4083f428d09c50a307ca828a09c40a20271028619970a0107e80039d3e540a6c09c5003990117) (_V 12 0x753c2841fba0a7035ec2931fba0a48be502900f9e0a04138828e3a980a20ea6028643c00a0027100039d0617)))) (_E (_v 12) 1 (_V 12 0x672028203ad0a50cd342931d260a41251828d3a9e0a30ea602883a980a1a4a300039b53dc0a683a9e003990617) (_V 12 0x753c2840d7b0a4c7ee82922f940a403e7828104e20a38ea602883a980a187ee828509c4000e6d0f0029a0617))))) 24 ⟨⟨⟨⟨rr0,⟨rr2,rr3⟩⟩,⟨⟨rr4,rr7⟩,⟨rr10,rr11⟩⟩⟩,⟨⟨⟨rr12.1,rr12.2⟩,⟨rr13.1,rr13.2⟩⟩,⟨⟨rr14.1,rr14.2⟩,⟨rr15.1,rr15.2⟩⟩⟩⟩,⟨⟨⟨rr19,⟨rr20,rr21.1⟩⟩,⟨⟨rr21.2,rr22⟩,⟨rr23,rr24⟩⟩⟩,⟨⟨⟨rr28,bad⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)

def T75L556 : ueU  :=  ⟨2133,10004,-9999,2132,-9999,10002,-9999,10000,10001⟩
theorem T75gL556 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=6) : T75L556.Good72 1135 j l  :=  by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩ := u4V ft lj
 have pd:64∣(2:ℤ)^l := show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l := dvd_trans (by decide : (2:ℤ)∣64) pd
 have gd:512∣g := (mul_dvd_mul_left 8 pd).trans gg
 have td := pd.trans tt
 have ds := pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g := fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0)  :=  (ng hn).1
 have lh:(2:ℤ)^l=64 := by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0)  :=  (ng hn).2
 have cs := ft.cases
 have an := ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩ := ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L556,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd := node g0
  have sh := sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:64 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 64 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 64*((k-r+w)/64) ∧ 64*((k-r+w)/64) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*64*(g/512) ∧ 8*64*(g/512) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 64*(((2:ℤ)^l*D)/64) ∧ 64*(((2:ℤ)^l*D)/64) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:g ≤ 0 ∧ 0 ≤ g := by clear * - g0 ii iv vn eu en;omega
  have rr20:w ≤ r+i := by clear * - wi ii iv vn eu en;omega
  have rr21:0 ≤ w ∨ -w ≤ k := by clear * - zero ii iv vn eu en;omega
  have rr22:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0 := by clear * - z3 ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k := by clear * - z3 ii iv vn eu en;omega
  have rr24:i+v ≤ 0 ∨ e ≤ 0 := by clear * - nd ii iv vn eu en;omega
  have rr25:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w ∨ k ≤ 1 := by clear * - sh ii iv vn eu en;omega
  have rr26:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D) := by clear * - zl ii iv vn eu en;omega
  have rr27:g-((2:ℤ)^l*D) ≤ 64*((g-(2:ℤ)^l*D)/64) ∧ 64*((g-(2:ℤ)^l*D)/64) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr28:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr30:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-64 ≤ 2*64*((k-r+w-64)/128) ∧ 2*64*((k-r+w-64)/128) ≤ k-r+w-64 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2133)*k+(10004)*r+(-9999)*e+(2132)*w+(-9999)*g+(10002)*i+(-9999)*v+(10000)*((2:ℤ)^l*D)+(10001)*0+(1135)*cash ≤ 0 := by clear * - hn g0;omega
  exact _go 120 (_B 6 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (v)) (_L (e)))) (_B 4 (_L (r)) (_B 5 (_L (k)) (_L (w))))) (_B 9 (_B 7 (_L (cash)) (_B 8 (_L (((2:ℤ)^l))) (_L (((2:ℤ)^l*D))))) (_B 10 (_L ((r-e)/2)) (_B 11 (_L (g)) (_L ((k-r+w-64)/128)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_a (_v 0) (_v 1)) (_n 1))))) (_B 5 (_B 4 (_L (_le (_v 2) (_n 1))) (_L (_le (_n 0) (_v 3)))) (_B 6 (_L (_le (_n 0) (_a (_v 4) (_v 0)))) (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 4)) (_v 5))))))) (_B 10 (_B 8 (_L (_le (_s (_s (_s (_m 8 (_v 4)) (_m 4 (_v 5))) (_n 34)) (_m 31 (_v 0))) (_v 6))) (_B 9 (_L (_le (_n 0) (_v 6))) (_L (_le (_g (_v 7)) (_v 8))))) (_B 12 (_B 11 (_L (_le (_n 64) (_v 7))) (_L (_le (_v 7) (_n 64)))) (_B 13 (_L (_le (_s (_v 3) (_v 2)) (_m 2 (_v 9)))) (_L (_le (_m 2 (_v 9)) (_s (_v 3) (_v 2)))))))) (_B 21 (_B 17 (_B 15 (_L (_al (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_g (_v 7))) (_al (_le (_v 7) (_a (_s (_v 4) (_v 3)) (_v 5))) (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 0)) (_le (_n 0) (_a (_s (_v 4) (_v 3)) (_v 5))))))) (_B 16 (_L (_le (_v 10) (_n 0))) (_L (_le (_n 0) (_v 10))))) (_B 19 (_B 18 (_L (_le (_v 5) (_a (_v 3) (_v 0)))) (_L (_al (_le (_n 0) (_v 5)) (_le (_g (_v 5)) (_v 4))))) (_B 20 (_L (_al (_le (_v 1) (_n 0)) (_bo (_le (_n 2) (_v 3)) (_le (_v 5) (_n 0))))) (_L (_al (_le (_v 1) (_n 0)) (_al (_le (_n 0) (_v 5)) (_le (_s (_n 1) (_v 5)) (_v 4)))))))) (_B 24 (_B 22 (_L (_al (_le (_a (_v 0) (_v 1)) (_n 0)) (_le (_v 2) (_n 0)))) (_B 23 (_L (_al (_le (_s (_s (_v 3) (_v 4)) (_v 5)) (_v 8)) (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_v 8)))) (_L (_al (_le (_n 0) (_v 8)) (_bo (_le (_s (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 64)) (_m 128 (_v 11))) (_le (_m 128 (_v 11)) (_s (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 64)))))))) (_B 26 (_B 25 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2133 (_v 4))) (_m 10004 (_v 3))) (_m (-9999) (_v 2))) (_m 2132 (_v 5))) (_m (-9999) (_v 10))) (_m 10002 (_v 0))) (_m (-9999) (_v 1))) (_m 10000 (_v 8))) (_m 10001 (_n 0))) (_m 1135 (_v 6))) (_n 0))) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_J 23 (_J 18 (_J 21 (_E (_v 9) (-1) (_V 4 0x1040103010c0219) (_V 11 0x237828808550a1938802972cca0a54641c2920a114e1e0a3d387828d61e50a0270f02990218)) (_J 14 (_V 11 0x162b0a207ae0286af9d0a170d40297c34b0a54042f00392486b0a0b0d2c28fc3640a3b0d9028a0518) (_J 14 (_V 11 0x70850a21388028706bdf80e101a3ec0397068f850e540ea6ac391068f850e081a3e1438f03d7470e380f5d1c38a2b18) (_V 10 0x46f0288270f0a19be182849c400a5e70f029575290a4a70f028f2cca0a389c6c2800418)))) (_J 21 (_E (_v 9) (-1) (_V 4 0x1040103010c0219) (_V 11 0xd4d0a2004183c11d4c029775290a5463f4292752d0a3dd4b428dea5c0a03a9682990318)) (_J 19 (_V 10 0xd4d0a200419d4f028475300a5dd4b429575290a4c63f4292752d0a3dd4cc2800318) (_V 10 0xd4d0a200419d4c0297752d0a55d4f029318fd0a49d4a4282752d0a3fa9702800318)))) (_J 22 (_J 21 (_E (_v 9) (-1) (_V 4 0x1040103010c021a) (_J 14 (_V 11 0x70850a21388028703a9ab0e141af7e0384068f850e0c1a3ec0396068f850e541a3e1438f0662140e3819885038a2b18) (_J 14 (_V 12 0x11bc28709630a0c9c4029697940a54d4d4291270f0a3c12f428e1dac0a3412f428a70850a04ed6029a0118) (_V 11 0x35342880106190c0a11d4c029675290a55d4b428f5c330a39d4b428dea5c0a03a96829a0318)))) (_J 14 (_V 11 0x70850a21388028703a9ab0e141af7e0384068fb00e581a3e14395068f850e081a3e1438f0662140e3819885038a2b18) (_J 14 (_V 11 0x46f0a1c76b028427100a589c3c29535350a465e50282270f0a3c12f428e04bd0a29c2142810118) (_J 19 (_V 10 0x46f0a20bda028427100a589c3c295270f0a4c04449c3c28f1ebb0a389c442800118) (_V 10 0xd4d0a200419d4c0296752d0a5638e429375290a09d4b428f5c330a3ba9702800318))))) (_J 18 (_J 21 (_E (_v 9) (-1) (_V 4 0x1040103010c021a) (_J 14 (_E (_v 9) 31 (_V 9 0x105010301150112010e010c010a0101021b) (_V 12 0x46f0a2010b42860516165b0a543218292270f0a3c9c3c28d270b0a2c9c2c28930e60a01387829b0118)) (_J 14 (_V 11 0x70850a21388028706bdf80e101a3e14383068fb00e581a3e1439503a9ab0e441a3e1438f0a66f70e38299bdc38a2b18) (_V 11 0x46f0a2010b428627100a58596c2950c860a489c3c28f270b0a6c9c3c28d30e60a01387829a0118)))) (_J 14 (_E (_v 9) 31 (_V 9 0x105011501120102010e010c010a0101021a) (_V 12 0x46f0288270f0a189c6c28553e50a594f442959c440a4a70f028f486b0a35216c28b485b0a26435829a0418)) (_J 14 (_V 11 0x70850a21388028706bdf80e101a3ec0396068f850e540ea6ac391068f850e081a3e1438f0a66f70e38299bdc38a2b18) (_V 10 0x46f0288270f0a189c6c285486b0a1271002969c3c0a5671102929c3c0a3d216c29a0418)))) (_J 21 (_E (_v 9) (-1) (_V 4 0x1040103010c021a) (_J 14 (_E (_v 9) 31 (_V 6 0x1030112010e010c010a021b) (_V 12 0x353428801060f1675290a546430292752d0a3dd4b428d75210a2dd484289ea5c0a03a96829b0318)) (_J 14 (_V 11 0x70850a21388028706bdf80e101a3e14383068fb00e581a3e1439503a9ab0e441a3e1438f0a66f70e38299bdc38a2b18) (_V 11 0x3534288010675300a59d4a4295190c0a49d4b428f75210a6dd4b428dea5c0a03a96829a0318)))) (_J 19 (_V 10 0x353428801060c0475300a59d4b429575290a4e38b4292752d0a3dd4cc2800318) (_J 14 (_J 20 (_V 11 0x3534288010675300a59d4b429575290a5238e4292752d0a3c30383029d4cc2800318) (_J 20 (_V 11 0x11bc0a209c3c2869c400a5a70f029575290a51be182929c3c0a3c403840289c6c2800418) (_V 11 0x3534288010675300a59d4b42958e390a51d4a4282752d0a3c3038302ba9702800318))) (_J 14 (_V 11 0x3b500a21388428704baf00e5812eb4439503a9ab0e6820bafc39304bad10e0812eb4438f082e430e3820b90c38a1f18) (_V 10 0xd4d0a200419d4c0296752d0a5638e429375290a09d4b428f8e2d0a6fa9702800318)))))))) 25 ⟨⟨⟨⟨rr0,⟨rr1,rr2⟩⟩,⟨⟨rr4,rr5⟩,⟨rr6,rr7⟩⟩⟩,⟨⟨rr8,⟨rr9,rr11⟩⟩,⟨⟨rr12.1,rr12.2⟩,⟨rr13.1,rr13.2⟩⟩⟩⟩,⟨⟨⟨rr17,⟨rr19.1,rr19.2⟩⟩,⟨⟨rr20,rr21⟩,⟨rr22,rr23⟩⟩⟩,⟨⟨rr24,⟨rr26,rr30⟩⟩,⟨⟨bad,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g := by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:64 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 64 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 64*((k-r+w)/64) ∧ 64*((k-r+w)/64) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*64*(g/512) ∧ 8*64*(g/512) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 64*(((2:ℤ)^l*D)/64) ∧ 64*(((2:ℤ)^l*D)/64) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:g ≤ r := by clear * - gr ii iv vn eu en;omega
  have rr22:2*g ≤ w+r ∨ 2*g-i ≤ r := by clear * - far ii iv vn eu en;omega
  have rr23:5*g ≤ 4*r ∨ 2*g ≤ w+r := by clear * - fd ii iv vn eu en;omega
  have rr24:w ≤ r+i ∨ w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wf ii iv vn eu en;omega
  have rr25:w ≤ 2*r+i := by clear * - wc ii iv vn eu en;omega
  have rr26:g-((2:ℤ)^l*D) ≤ 64*((g-(2:ℤ)^l*D)/64) ∧ 64*((g-(2:ℤ)^l*D)/64) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr27:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-64 ≤ 2*64*((k-r+w-64)/128) ∧ 2*64*((k-r+w-64)/128) ≤ k-r+w-64 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2133)*k+(10004)*r+(-9999)*e+(2132)*w+(-9999)*g+(10002)*i+(-9999)*v+(10000)*((2:ℤ)^l*D)+(10001)*e+(1135)*cash ≤ 0 := by clear * - hn;omega
  obtain rr23|rr23 := rr23
  ·linarith only[bad,rr1,rr11,rr12,rr19,rr2,rr23,rr3,rr6,rr8,rr9]
  ·linarith only[bad,rr11,rr12,rr19,rr2,rr20,rr21,rr23,rr7,rr8,rr9]
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:64 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 64 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 64*((k-r+w)/64) ∧ 64*((k-r+w)/64) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*64*(g/512) ∧ 8*64*(g/512) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 64*(((2:ℤ)^l*D)/64) ∧ 64*(((2:ℤ)^l*D)/64) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:k ≤ r-w ∧ r-w ≤ k := by clear * - kn ii iv vn eu en;omega
  have rr22:g-((2:ℤ)^l*D) ≤ r+i := by clear * - lg ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 2 ≤ r := by clear * - vr ii iv vn eu en;omega
  have rr24:g-((2:ℤ)^l*D) ≤ 64*((g-(2:ℤ)^l*D)/64) ∧ 64*((g-(2:ℤ)^l*D)/64) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr25:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr26:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-64 ≤ 2*64*((k-r+w-64)/128) ∧ 2*64*((k-r+w-64)/128) ≤ k-r+w-64 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2133)*k+(10004)*r+(-9999)*e+(2132)*w+(-9999)*g+(10002)*i+(-9999)*v+(10000)*((2:ℤ)^l*D)+(10001)*e+(1135)*cash ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 6 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (v)) (_L (e)))) (_B 4 (_L (r)) (_B 5 (_L (k)) (_L (w))))) (_B 9 (_B 7 (_L (cash)) (_B 8 (_L (((2:ℤ)^l))) (_L ((r-e)/2)))) (_B 10 (_L (g)) (_B 11 (_L (((2:ℤ)^l*D))) (_L ((g-((2:ℤ)^l*D))/64)))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_a (_v 0) (_v 1)) (_n 1))) (_L (_le (_v 2) (_n 1))))) (_B 4 (_L (_le (_n 0) (_v 3))) (_B 5 (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 4)) (_v 5)))) (_L (_le (_n 0) (_v 6)))))) (_B 9 (_B 7 (_L (_le (_n 64) (_v 7))) (_B 8 (_L (_le (_v 7) (_n 64))) (_L (_le (_s (_v 3) (_v 2)) (_m 2 (_v 8)))))) (_B 10 (_L (_le (_m 2 (_v 8)) (_s (_v 3) (_v 2)))) (_B 11 (_L (_le (_m 8 (_v 7)) (_v 9))) (_L (_le (_v 1) (_v 2))))))) (_B 18 (_B 15 (_B 13 (_L (_le (_v 4) (_s (_v 3) (_v 5)))) (_B 14 (_L (_le (_s (_v 3) (_v 5)) (_v 4))) (_L (_le (_s (_v 9) (_v 10)) (_a (_v 3) (_v 0)))))) (_B 16 (_L (_al (_le (_v 1) (_n 0)) (_le (_n 2) (_v 3)))) (_B 17 (_L (_le (_s (_v 9) (_v 10)) (_m 64 (_v 11)))) (_L (_le (_m 64 (_v 11)) (_s (_v 9) (_v 10))))))) (_B 21 (_B 19 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2133 (_v 4))) (_m 10004 (_v 3))) (_m (-9999) (_v 2))) (_m 2132 (_v 5))) (_m (-9999) (_v 9))) (_m 10002 (_v 0))) (_m (-9999) (_v 1))) (_m 10000 (_v 10))) (_m 10001 (_v 2))) (_m 1135 (_v 6))) (_n 0))) (_B 20 (_L _0) (_L _0))) (_B 22 (_L _0) (_B 23 (_L _0) (_L _0)))))) (_J 15 (_V 11 0x3534285010419090a0dd48c28f75300a3863f428d060b030a180603000312) (_E (_v 0) 0 (_E (_v 1) 0 (_V 11 0x3534285010419090a3dd4c028e18fd0a34182c0c2860180c01d48c2940312) (_E (_v 8) 0 (_V 4 0x102010f01080215) (_E (_v 4) 2 (_V 8 0x104010d010b01090316021505140313) (_E (_v 11) 0 (_V 13 0x11bc28527100a40215028d2f6a0a2c0428bda0289080627120a0027100039701165ed00a54216c2940112) (_V 12 0x3534285010419090a4638e428e18fd0a34182dd48c281030a18065c1d0a001909003970312))))) (_V 11 0xd4d0a140410642428f75300a3863f428d060b75230a040c286019d4982930312))) 19 ⟨⟨⟨⟨rr0,⟨rr2,rr4⟩⟩,⟨rr5,⟨rr7,rr9⟩⟩⟩,⟨⟨rr12.1,⟨rr12.2,rr13.1⟩⟩,⟨rr13.2,⟨rr19,rr20⟩⟩⟩⟩,⟨⟨⟨rr21.1,⟨rr21.2,rr22⟩⟩,⟨rr23,⟨rr24.1,rr24.2⟩⟩⟩,⟨⟨bad,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:64 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 64 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 64*((k-r+w)/64) ∧ 64*((k-r+w)/64) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*64*(g/512) ∧ 8*64*(g/512) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 64*(((2:ℤ)^l*D)/64) ∧ 64*(((2:ℤ)^l*D)/64) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wm ii iv vn eu en;omega
  have rr22:w ≤ 2*r+i-4*v := by clear * - wv ii iv vn eu en;omega
  have rr23:5*w ≤ 4*g+4*r-2*e+5*i+2 := by clear * - wp ii iv vn eu en;omega
  have rr24:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a := by clear * - va ii iv vn eu en;omega
  have rr25:g-((2:ℤ)^l*D) ≤ 64*((g-(2:ℤ)^l*D)/64) ∧ 64*((g-(2:ℤ)^l*D)/64) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr26:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-64 ≤ 2*64*((k-r+w-64)/128) ∧ 2*64*((k-r+w-64)/128) ≤ k-r+w-64 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2133)*k+(10004)*r+(-9999)*e+(2132)*w+(-9999)*g+(10002)*i+(-9999)*v+(10000)*((2:ℤ)^l*D)+(10001)*e+(1135)*cash ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 7 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (v)) (_L (e)))) (_B 5 (_B 4 (_L (k)) (_L (w))) (_B 6 (_L (cash)) (_L (a))))) (_B 11 (_B 9 (_B 8 (_L (((2:ℤ)^l))) (_L (((2:ℤ)^l*D)))) (_B 10 (_L (r)) (_L ((r-e)/2)))) (_B 13 (_B 12 (_L ((k-r+w)/64)) (_L (g))) (_B 14 (_L (g/512)) (_L ((k-r+w-64)/128)))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_a (_v 0) (_v 1)) (_n 1))))) (_B 5 (_B 4 (_L (_le (_n 0) (_v 2))) (_L (_le (_v 2) (_n 1)))) (_B 6 (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 3)) (_v 4)))) (_L (_le (_s (_s (_s (_m 8 (_v 3)) (_m 4 (_v 4))) (_n 34)) (_m 31 (_v 0))) (_v 5)))))) (_B 11 (_B 9 (_B 8 (_L (_le (_n 0) (_v 5))) (_L (_le (_n 0) (_v 6)))) (_B 10 (_L (_le (_g (_v 7)) (_v 8))) (_L (_le (_n 64) (_v 7))))) (_B 13 (_B 12 (_L (_le (_v 7) (_n 64))) (_L (_le (_s (_v 9) (_v 2)) (_m 2 (_v 10))))) (_B 14 (_L (_le (_m 2 (_v 10)) (_s (_v 9) (_v 2)))) (_L (_le (_a (_s (_v 3) (_v 9)) (_v 4)) (_m 64 (_v 11)))))))) (_B 22 (_B 18 (_B 16 (_L (_le (_m 64 (_v 11)) (_a (_s (_v 3) (_v 9)) (_v 4)))) (_B 17 (_L (_le (_v 12) (_m 512 (_v 13)))) (_L (_le (_m 512 (_v 13)) (_v 12))))) (_B 20 (_B 19 (_L (_le (_m 8 (_v 7)) (_v 12))) (_L (_le (_v 1) (_v 2)))) (_B 21 (_L (_le (_v 4) (_s (_a (_m 2 (_v 12)) (_v 6)) (_v 9)))) (_L (_le (_s (_a (_m 2 (_v 12)) (_v 6)) (_v 9)) (_v 4)))))) (_B 26 (_B 24 (_B 23 (_L (_le (_v 4) (_s (_a (_m 2 (_v 9)) (_v 0)) (_m 4 (_v 1))))) (_L (_le (_m 5 (_v 4)) (_a (_a (_s (_a (_m 4 (_v 12)) (_m 4 (_v 9))) (_m 2 (_v 2))) (_m 5 (_v 0))) (_n 2))))) (_B 25 (_L (_al (_le (_n 0) (_v 8)) (_bo (_le (_s (_a (_s (_v 3) (_v 9)) (_v 4)) (_n 64)) (_m 128 (_v 14))) (_le (_m 128 (_v 14)) (_s (_a (_s (_v 3) (_v 9)) (_v 4)) (_n 64)))))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2133 (_v 3))) (_m 10004 (_v 9))) (_m (-9999) (_v 2))) (_m 2132 (_v 4))) (_m (-9999) (_v 12))) (_m 10002 (_v 0))) (_m (-9999) (_v 1))) (_m 10000 (_v 8))) (_m 10001 (_v 2))) (_m 1135 (_v 5))) (_n 0))))) (_B 28 (_B 27 (_L _0) (_L _0)) (_B 29 (_L _0) (_L _0)))))) (_J 24 (_V 12 0xb15828729a90a14061a803980d0f0a5cc5c0296efac0a5468c829324860a480490c038aefac0a225bf82800a19) (_E (_v 11) 10 (_E (_v 14) 4 (_V 13 0x58ac2872f6a0a14d4ac2988e390a54284c166428259270a480817a038ac3500a2638e42883ab50a006a560039c0519) (_V 4 0x11a010e801c401b)) (_E (_v 10) 170 (_V 14 0x2378286a43b0a1245e4296270f0a540558dc382579a0a3e90fc28c4e200a2d3880289270f0a200d37f438101487e0e70579a0039b0219) (_E (_v 13) 1 (_V 14 0x58ac2860134050e0cd4d429702f5e40e0806607c390db010a3f264428dc3500a2f0d402890232990e040cc0f80049d0193220e70db010039b0519) (_V 13 0x35340a1cc7f82851a320a0c3434297432f0a580469783952bd40a4407530038b01d4c00e24046978388ba6e0a015ea00039d0c19))))) 26 ⟨⟨⟨⟨rr0,⟨rr1,rr2⟩⟩,⟨⟨rr3,rr4⟩,⟨rr7,rr8⟩⟩⟩,⟨⟨⟨rr9,rr10⟩,⟨rr11,rr12.1⟩⟩,⟨⟨rr12.2,rr13.1⟩,⟨rr13.2,rr14.1⟩⟩⟩⟩,⟨⟨⟨rr14.2,⟨rr15.1,rr15.2⟩⟩,⟨⟨rr19,rr20⟩,⟨rr21.1,rr21.2⟩⟩⟩,⟨⟨⟨rr22,rr23⟩,⟨rr28,bad⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)

def T75L372 : ueU  :=  ⟨2135,10011,-9997,2132,-9997,10005,2,9999,10000⟩
theorem T75gL372 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=6) : T75L372.Good72 1136 j l  :=  by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩ := u4V ft lj
 have pd:64∣(2:ℤ)^l := show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l := dvd_trans (by decide : (2:ℤ)∣64) pd
 have gd:512∣g := (mul_dvd_mul_left 8 pd).trans gg
 have td := pd.trans tt
 have ds := pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g := fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0)  :=  (ng hn).1
 have lh:(2:ℤ)^l=64 := by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0)  :=  (ng hn).2
 have cs := ft.cases
 have an := ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩ := ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L372,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd := node g0
  have sh := sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:64 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 64 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 64*((k-r+w)/64) ∧ 64*((k-r+w)/64) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*64*(g/512) ∧ 8*64*(g/512) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 64*(((2:ℤ)^l*D)/64) ∧ 64*(((2:ℤ)^l*D)/64) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:g ≤ 0 ∧ 0 ≤ g := by clear * - g0 ii iv vn eu en;omega
  have rr20:w ≤ r+i := by clear * - wi ii iv vn eu en;omega
  have rr21:0 ≤ w ∨ -w ≤ k := by clear * - zero ii iv vn eu en;omega
  have rr22:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0 := by clear * - z3 ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k := by clear * - z3 ii iv vn eu en;omega
  have rr24:i+v ≤ 0 ∨ e ≤ 0 := by clear * - nd ii iv vn eu en;omega
  have rr25:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w ∨ k ≤ 1 := by clear * - sh ii iv vn eu en;omega
  have rr26:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D) := by clear * - zl ii iv vn eu en;omega
  have rr27:g-((2:ℤ)^l*D) ≤ 64*((g-(2:ℤ)^l*D)/64) ∧ 64*((g-(2:ℤ)^l*D)/64) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr28:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr30:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-64 ≤ 2*64*((k-r+w-64)/128) ∧ 2*64*((k-r+w-64)/128) ≤ k-r+w-64 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2135)*k+(10011)*r+(-9997)*e+(2132)*w+(-9997)*g+(10005)*i+(2)*v+(9999)*((2:ℤ)^l*D)+(10000)*0+(1136)*cash ≤ 0 := by clear * - hn g0;omega
  exact _go 120 (_B 6 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (v)) (_L (e)))) (_B 4 (_L (r)) (_B 5 (_L (k)) (_L (w))))) (_B 9 (_B 7 (_L (cash)) (_B 8 (_L (((2:ℤ)^l))) (_L (((2:ℤ)^l*D))))) (_B 10 (_L ((r-e)/2)) (_B 11 (_L (g)) (_L ((k-r+w-64)/128)))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_a (_v 0) (_v 1)) (_n 1))))) (_B 4 (_L (_le (_v 2) (_n 1))) (_B 5 (_L (_le (_n 0) (_v 3))) (_L (_le (_n 0) (_a (_v 4) (_v 0))))))) (_B 9 (_B 7 (_L (_le (_s (_s (_s (_m 8 (_v 4)) (_m 4 (_v 5))) (_n 34)) (_m 31 (_v 0))) (_v 6))) (_B 8 (_L (_le (_n 0) (_v 6))) (_L (_le (_g (_v 7)) (_v 8))))) (_B 10 (_L (_le (_n 64) (_v 7))) (_B 11 (_L (_le (_v 7) (_n 64))) (_L (_le (_s (_v 3) (_v 2)) (_m 2 (_v 9)))))))) (_B 18 (_B 15 (_B 13 (_L (_le (_m 2 (_v 9)) (_s (_v 3) (_v 2)))) (_B 14 (_L (_al (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_g (_v 7))) (_al (_le (_v 7) (_a (_s (_v 4) (_v 3)) (_v 5))) (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 0)) (_le (_n 0) (_a (_s (_v 4) (_v 3)) (_v 5))))))) (_L (_le (_v 10) (_n 0))))) (_B 16 (_L (_le (_n 0) (_v 10))) (_B 17 (_L (_le (_v 5) (_a (_v 3) (_v 0)))) (_L (_al (_le (_n 0) (_v 5)) (_le (_g (_v 5)) (_v 4))))))) (_B 21 (_B 19 (_L (_al (_le (_a (_v 0) (_v 1)) (_n 0)) (_le (_v 2) (_n 0)))) (_B 20 (_L (_al (_le (_s (_s (_v 3) (_v 4)) (_v 5)) (_v 8)) (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_v 8)))) (_L (_al (_le (_n 0) (_v 8)) (_bo (_le (_s (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 64)) (_m 128 (_v 11))) (_le (_m 128 (_v 11)) (_s (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 64)))))))) (_B 23 (_B 22 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2135 (_v 4))) (_m 10011 (_v 3))) (_m (-9997) (_v 2))) (_m 2132 (_v 5))) (_m (-9997) (_v 10))) (_m 10005 (_v 0))) (_m 2 (_v 1))) (_m 9999 (_v 8))) (_m 10000 (_n 0))) (_m 1136 (_v 6))) (_n 0))) (_L _0)) (_B 24 (_L _0) (_L _0)))))) (_J 20 (_J 17 (_J 18 (_E (_v 9) (-1) (_V 4 0x1040103010b0216) (_V 11 0x4700a1c215c2850e04270f0a502150291270d0a389c3428c02011ebe0a0138682960115)) (_V 10 0x4700a1c215c285085d0a109c3c294270d0a489c482911ebe0a409c3428e02010115)) (_J 18 (_E (_v 9) (-1) (_V 4 0x1040103010b0216) (_V 11 0x11c028703050e04270f0a502150291270d0a389c3428c020127120a0138682960115)) (_V 10 0x11c028727180a109c3c294270d0a48215c2910310270d0a3808049c482800115))) (_J 19 (_J 18 (_E (_v 9) (-1) (_V 4 0x1040103010b0217) (_J 13 (_V 11 0x25ef828727120a18075564385075b5d0e101a3cbc383068f850e4c1a3cbc38e05c5b10e341716c438956012b15) (_J 13 (_V 12 0x11c0286095e0a0c9c3c29397be0a48d50c290270d0a38132028d1daf0a30132028997c00a04ed782970115) (_V 11 0x4700a1c2188284270f0a4c0c409c3428e1eb80a349c3428c020127120a0138682970115)))) (_J 13 (_V 11 0x25ef828727120a18075564385075b5d0e101a3e14393068f2f0e481a3cbc38e05c5b10e341716c438956012b15) (_J 13 (_V 11 0x4700a1876bc284270f0a4c9c3429235430a425ef8282270d0a38132028d04c80a265f002810115) (_V 10 0x11c02872f6f0a109c3c293270d0a480c409c3428e1eb80a3408049c482800115)))) (_J 17 (_J 18 (_E (_v 9) (-1) (_V 4 0x1040103010b0217) (_J 13 (_E (_v 9) 31 (_V 9 0x105010301120111010d010b010901010218) (_V 12 0x11c028708650a14384c2188291270d0a389c3428c27010a289c0428802011eb00a0138682980115)) (_J 13 (_V 11 0x25ef828727120a181d6d74384068f2f0e0c1a3e1439301d5590e401a3cbc38e092eb20e3424bac838956012b15) (_V 11 0x11c028708650a149c3c29308620a449c3428e27010a609c3428c02011eb00a0138682970115)))) (_J 13 (_E (_v 9) 31 (_V 9 0x105011201110102010d010b010901010217) (_V 12 0x4700a1c9c542851ebe0a4c7ac029227120a449c3428e085d0a30214428a08510a20080442e82970115)) (_J 13 (_V 11 0x25ef828727120a181d6d74384068f850e4c1a3cbc39201d5590e401a3cbc38e092eb20e3424bac838956012b15) (_V 10 0x4700a1c9c54285085d0a109c3c293270d0a489c48291270d0a38214429702010115)))) (_J 18 (_E (_v 9) (-1) (_V 4 0x1040103010b0217) (_J 13 (_E (_v 9) 31 (_V 6 0x1030111010d010b01090218) (_V 12 0x4700a1c0c14384c2188291270d0a389c3428c27010a289c04288020127120a0138682980115)) (_J 13 (_V 11 0x25ef828727120a181d6d74384068f2f0e0c1a3e1439301d5590e401a3cbc38e092eb20e3424bac838956012b15) (_V 11 0x4700a1c0c149c3c29308620a449c3428e27010a609c3428c020127120a0138682970115)))) (_V 10 0x4700a1c24109c3c293270d0a48bd982910310270d0a3808049c482800115))))) 22 ⟨⟨⟨⟨rr0,⟨rr1,rr2⟩⟩,⟨rr4,⟨rr5,rr6⟩⟩⟩,⟨⟨rr8,⟨rr9,rr11⟩⟩,⟨rr12.1,⟨rr12.2,rr13.1⟩⟩⟩⟩,⟨⟨⟨rr13.2,⟨rr17,rr19.1⟩⟩,⟨rr19.2,⟨rr20,rr21⟩⟩⟩,⟨⟨rr24,⟨rr26,rr30⟩⟩,⟨⟨bad,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g := by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:64 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 64 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 64*((k-r+w)/64) ∧ 64*((k-r+w)/64) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*64*(g/512) ∧ 8*64*(g/512) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 64*(((2:ℤ)^l*D)/64) ∧ 64*(((2:ℤ)^l*D)/64) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:g ≤ r := by clear * - gr ii iv vn eu en;omega
  have rr22:2*g ≤ w+r ∨ 2*g-i ≤ r := by clear * - far ii iv vn eu en;omega
  have rr23:5*g ≤ 4*r ∨ 2*g ≤ w+r := by clear * - fd ii iv vn eu en;omega
  have rr24:w ≤ r+i ∨ w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wf ii iv vn eu en;omega
  have rr25:w ≤ 2*r+i := by clear * - wc ii iv vn eu en;omega
  have rr26:g-((2:ℤ)^l*D) ≤ 64*((g-(2:ℤ)^l*D)/64) ∧ 64*((g-(2:ℤ)^l*D)/64) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr27:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-64 ≤ 2*64*((k-r+w-64)/128) ∧ 2*64*((k-r+w-64)/128) ≤ k-r+w-64 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2135)*k+(10011)*r+(-9997)*e+(2132)*w+(-9997)*g+(10005)*i+(2)*v+(9999)*((2:ℤ)^l*D)+(10000)*e+(1136)*cash ≤ 0 := by clear * - hn;omega
  obtain rr23|rr23 := rr23
  ·linarith only[bad,rr1,rr11,rr12,rr19,rr2,rr23,rr3,rr6,rr8,rr9]
  ·linarith only[bad,rr0,rr1,rr11,rr12,rr19,rr21,rr23,rr3,rr7,rr9]
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:64 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 64 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 64*((k-r+w)/64) ∧ 64*((k-r+w)/64) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*64*(g/512) ∧ 8*64*(g/512) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 64*(((2:ℤ)^l*D)/64) ∧ 64*(((2:ℤ)^l*D)/64) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:k ≤ r-w ∧ r-w ≤ k := by clear * - kn ii iv vn eu en;omega
  have rr22:g-((2:ℤ)^l*D) ≤ r+i := by clear * - lg ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 2 ≤ r := by clear * - vr ii iv vn eu en;omega
  have rr24:g-((2:ℤ)^l*D) ≤ 64*((g-(2:ℤ)^l*D)/64) ∧ 64*((g-(2:ℤ)^l*D)/64) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr25:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr26:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-64 ≤ 2*64*((k-r+w-64)/128) ∧ 2*64*((k-r+w-64)/128) ≤ k-r+w-64 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2135)*k+(10011)*r+(-9997)*e+(2132)*w+(-9997)*g+(10005)*i+(2)*v+(9999)*((2:ℤ)^l*D)+(10000)*e+(1136)*cash ≤ 0 := by clear * - hn;omega
  linarith only[bad,rr0,rr1,rr12,rr19,rr21,rr22,rr3,rr5,rr6,rr9]
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:64 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 64 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 64*((k-r+w)/64) ∧ 64*((k-r+w)/64) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*64*(g/512) ∧ 8*64*(g/512) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 64*(((2:ℤ)^l*D)/64) ∧ 64*(((2:ℤ)^l*D)/64) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wm ii iv vn eu en;omega
  have rr22:w ≤ 2*r+i-4*v := by clear * - wv ii iv vn eu en;omega
  have rr23:5*w ≤ 4*g+4*r-2*e+5*i+2 := by clear * - wp ii iv vn eu en;omega
  have rr24:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a := by clear * - va ii iv vn eu en;omega
  have rr25:g-((2:ℤ)^l*D) ≤ 64*((g-(2:ℤ)^l*D)/64) ∧ 64*((g-(2:ℤ)^l*D)/64) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr26:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-64 ≤ 2*64*((k-r+w-64)/128) ∧ 2*64*((k-r+w-64)/128) ≤ k-r+w-64 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(2135)*k+(10011)*r+(-9997)*e+(2132)*w+(-9997)*g+(10005)*i+(2)*v+(9999)*((2:ℤ)^l*D)+(10000)*e+(1136)*cash ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 7 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (v)) (_L (e)))) (_B 5 (_B 4 (_L (k)) (_L (w))) (_B 6 (_L (cash)) (_L (a))))) (_B 10 (_B 8 (_L (((2:ℤ)^l))) (_B 9 (_L (((2:ℤ)^l*D))) (_L (r)))) (_B 12 (_B 11 (_L ((k-r+w)/64)) (_L (g))) (_B 13 (_L (g/512)) (_L ((k-r+w-64)/128)))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_a (_v 0) (_v 1)) (_n 1))))) (_B 4 (_L (_le (_n 0) (_v 2))) (_B 5 (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 3)) (_v 4)))) (_L (_le (_s (_s (_s (_m 8 (_v 3)) (_m 4 (_v 4))) (_n 34)) (_m 31 (_v 0))) (_v 5)))))) (_B 9 (_B 7 (_L (_le (_n 0) (_v 5))) (_B 8 (_L (_le (_n 0) (_v 6))) (_L (_le (_g (_v 7)) (_v 8))))) (_B 10 (_L (_le (_n 64) (_v 7))) (_B 11 (_L (_le (_v 7) (_n 64))) (_L (_le (_a (_s (_v 3) (_v 9)) (_v 4)) (_m 64 (_v 10)))))))) (_B 18 (_B 15 (_B 13 (_L (_le (_m 64 (_v 10)) (_a (_s (_v 3) (_v 9)) (_v 4)))) (_B 14 (_L (_le (_v 11) (_m 512 (_v 12)))) (_L (_le (_m 512 (_v 12)) (_v 11))))) (_B 16 (_L (_le (_m 8 (_v 7)) (_v 11))) (_B 17 (_L (_le (_v 4) (_s (_a (_m 2 (_v 11)) (_v 6)) (_v 9)))) (_L (_le (_s (_a (_m 2 (_v 11)) (_v 6)) (_v 9)) (_v 4)))))) (_B 21 (_B 19 (_L (_le (_v 4) (_s (_a (_m 2 (_v 9)) (_v 0)) (_m 4 (_v 1))))) (_B 20 (_L (_le (_m 5 (_v 4)) (_a (_a (_s (_a (_m 4 (_v 11)) (_m 4 (_v 9))) (_m 2 (_v 2))) (_m 5 (_v 0))) (_n 2)))) (_L (_al (_le (_n 0) (_v 8)) (_bo (_le (_s (_a (_s (_v 3) (_v 9)) (_v 4)) (_n 64)) (_m 128 (_v 13))) (_le (_m 128 (_v 13)) (_s (_a (_s (_v 3) (_v 9)) (_v 4)) (_n 64)))))))) (_B 23 (_B 22 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 2135 (_v 3))) (_m 10011 (_v 9))) (_m (-9997) (_v 2))) (_m 2132 (_v 4))) (_m (-9997) (_v 11))) (_m 10005 (_v 0))) (_m 2 (_v 1))) (_m 9999 (_v 8))) (_m 10000 (_v 2))) (_m 1136 (_v 5))) (_n 0))) (_L _0)) (_B 24 (_L _0) (_L _0)))))) (_J 20 (_V 12 0x6a8028619050a108e30283ea5a0a5046f4293a3ae0a44586828fb0d00a268eb828764200a051af82800615) (_E (_v 10) 10 (_E (_v 13) 4 (_V 13 0x58c02862f750a103c0cd4dc2948e500a45657c28f0207ad0e270d2c2888e500a1ef778281350a0a006a6e003980515) (_V 4 0x116010b80184017)) (_E (_v 12) 1 (_V 13 0x4700a141f7c28303ee0a4c867429297be0a08db1428d2bd70a309c3c28a270f0a200478d03816d8a000e602bd7003970115) (_V 13 0x1aa00a186414284238c0a0c46f4293a3ae0a44586828eea5a0a2ba968288a3ae0a1d908028146be0a00b0d0003980615)))) 22 ⟨⟨⟨⟨rr0,⟨rr1,rr2⟩⟩,⟨rr3,⟨rr7,rr8⟩⟩⟩,⟨⟨rr9,⟨rr10,rr11⟩⟩,⟨rr12.1,⟨rr12.2,rr14.1⟩⟩⟩⟩,⟨⟨⟨rr14.2,⟨rr15.1,rr15.2⟩⟩,⟨rr19,⟨rr21.1,rr21.2⟩⟩⟩,⟨⟨rr22,⟨rr23,rr28⟩⟩,⟨⟨bad,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)

def T75L485 : ueU  :=  ⟨955,4483,-4574,952,-4469,10005,-6748,4471,10000⟩
theorem T75gL485 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=4) : T75L485.Good72 909 j l  :=  by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩ := u4V ft lj
 have pd:16∣(2:ℤ)^l := show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l := dvd_trans (by decide : (2:ℤ)∣16) pd
 have gd:128∣g := (mul_dvd_mul_left 8 pd).trans gg
 have td := pd.trans tt
 have ds := pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g := fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0)  :=  (ng hn).1
 have lh:(2:ℤ)^l=16 := by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0)  :=  (ng hn).2
 have cs := ft.cases
 have an := ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩ := ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L485,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd := node g0
  have sh := sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:16 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 16 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 16*((k-r+w)/16) ∧ 16*((k-r+w)/16) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*16*(g/128) ∧ 8*16*(g/128) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 16*(((2:ℤ)^l*D)/16) ∧ 16*(((2:ℤ)^l*D)/16) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:g ≤ 0 ∧ 0 ≤ g := by clear * - g0 ii iv vn eu en;omega
  have rr20:w ≤ r+i := by clear * - wi ii iv vn eu en;omega
  have rr21:0 ≤ w ∨ -w ≤ k := by clear * - zero ii iv vn eu en;omega
  have rr22:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0 := by clear * - z3 ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k := by clear * - z3 ii iv vn eu en;omega
  have rr24:i+v ≤ 0 ∨ e ≤ 0 := by clear * - nd ii iv vn eu en;omega
  have rr25:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w ∨ k ≤ 1 := by clear * - sh ii iv vn eu en;omega
  have rr26:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D) := by clear * - zl ii iv vn eu en;omega
  have rr27:g-((2:ℤ)^l*D) ≤ 16*((g-(2:ℤ)^l*D)/16) ∧ 16*((g-(2:ℤ)^l*D)/16) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr28:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr30:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-16 ≤ 2*16*((k-r+w-16)/32) ∧ 2*16*((k-r+w-16)/32) ≤ k-r+w-16 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(955)*k+(4483)*r+(-4574)*e+(952)*w+(-4469)*g+(10005)*i+(-6748)*v+(4471)*((2:ℤ)^l*D)+(10000)*0+(909)*cash ≤ 0 := by clear * - hn g0;omega
  exact _go 120 (_B 6 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (v)) (_L (e)))) (_B 4 (_L (r)) (_B 5 (_L (k)) (_L (w))))) (_B 9 (_B 7 (_L (cash)) (_B 8 (_L (((2:ℤ)^l))) (_L (((2:ℤ)^l*D))))) (_B 10 (_L ((r-e)/2)) (_B 11 (_L (g)) (_L ((k-r+w-16)/32)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_a (_v 0) (_v 1)) (_n 1))))) (_B 5 (_B 4 (_L (_le (_v 2) (_n 1))) (_L (_le (_n 0) (_v 3)))) (_B 6 (_L (_le (_n 0) (_a (_v 4) (_v 0)))) (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 4)) (_v 5))))))) (_B 10 (_B 8 (_L (_le (_s (_s (_s (_m 8 (_v 4)) (_m 4 (_v 5))) (_n 34)) (_m 31 (_v 0))) (_v 6))) (_B 9 (_L (_le (_n 0) (_v 6))) (_L (_le (_g (_v 7)) (_v 8))))) (_B 12 (_B 11 (_L (_le (_n 16) (_v 7))) (_L (_le (_v 7) (_n 16)))) (_B 13 (_L (_le (_s (_v 3) (_v 2)) (_m 2 (_v 9)))) (_L (_le (_m 2 (_v 9)) (_s (_v 3) (_v 2)))))))) (_B 21 (_B 17 (_B 15 (_L (_al (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_g (_v 7))) (_al (_le (_v 7) (_a (_s (_v 4) (_v 3)) (_v 5))) (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 0)) (_le (_n 0) (_a (_s (_v 4) (_v 3)) (_v 5))))))) (_B 16 (_L (_le (_v 10) (_n 0))) (_L (_le (_n 0) (_v 10))))) (_B 19 (_B 18 (_L (_le (_v 5) (_a (_v 3) (_v 0)))) (_L (_al (_le (_n 0) (_v 5)) (_le (_g (_v 5)) (_v 4))))) (_B 20 (_L (_al (_le (_v 1) (_n 0)) (_bo (_le (_n 2) (_v 3)) (_le (_v 5) (_n 0))))) (_L (_al (_le (_v 1) (_n 0)) (_al (_le (_n 0) (_v 5)) (_le (_s (_n 1) (_v 5)) (_v 4)))))))) (_B 25 (_B 23 (_B 22 (_L (_al (_le (_a (_v 0) (_v 1)) (_n 0)) (_le (_v 2) (_n 0)))) (_L (_al (_le (_s (_s (_v 3) (_v 4)) (_v 5)) (_v 8)) (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_v 8))))) (_B 24 (_L (_al (_le (_n 0) (_v 8)) (_bo (_le (_s (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 16)) (_m 32 (_v 11))) (_le (_m 32 (_v 11)) (_s (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 16)))))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 955 (_v 4))) (_m 4483 (_v 3))) (_m (-4574) (_v 2))) (_m 952 (_v 5))) (_m (-4469) (_v 10))) (_m 10005 (_v 0))) (_m (-6748) (_v 1))) (_m 4471 (_v 8))) (_m 10000 (_n 0))) (_m 909 (_v 6))) (_n 0))))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_J 18 (_J 23 (_J 21 (_E (_v 9) (-1) (_V 4 0x1040103010c0219) (_J 14 (_V 11 0x38d0a201a5c28608100a14477828311770a5c6f4829211750a3c460c28e11830a282d002800118) (_J 14 (_V 11 0x57410a2105b8287028b310e100c012838302eefd0e5c11b5d03950311a90e440bba9c38f02abd90e380aaf6438a2b18) (_V 11 0xe3428801b00a1845dc297139c0a54143429211750a3d6c68477828d35a10a008ef02990118)))) (_J 14 (_V 11 0x38d0a201a5c28608100a1445dc29711de0a546f4829211750a3c460c28e11830a282d002800118) (_J 14 (_V 11 0x57410a2105b8287028b310e100bbbf439703004a0e540c46a4391046d740e080bba9c38f02abd90e380aaf6438a2b18) (_V 10 0xe3428806970a18204028411770a5c477829513c20a4845d428f09730a384d402800118)))) (_J 22 (_J 21 (_E (_v 9) (-1) (_V 4 0x1040103010c021a) (_J 14 (_V 11 0x38d0a201a5c28608100a14477828311770a586f4829211750a3c8be828e22fa0a282d002800118) (_J 14 (_V 12 0xe342870ad70a0c45dc296719d0a54aa7c29111750a3c3ab028e07070a343ab028a57410a04383829a0118) (_V 11 0x38d0a2006c028611770a584e70295050d0a4845d428f111c0a38477828d35a10a008ef029a0118)))) (_J 14 (_V 11 0x38d0a201a5c28608100a1445dc29611de0a546f4829211750a3c8be828e22fa0a282d002800118) (_J 14 (_V 11 0x38d0a1c1c1c28411770a5847782952a9f0a45c67428211750a3c3ab028e0eac0a295d042810118) (_V 10 0xe3428806970a1845dc29611de0a546f4829208100a4445d428f1aea0a382d002800118)))) (_J 21 (_E (_v 9) (-1) (_V 4 0x1040103010c021a) (_J 14 (_E (_v 9) 7 (_V 9 0x105010301150112010e010c010a0101021b) (_V 12 0x71a0a200eec286b60325cc0a542cac29222ea0a3c8c1828d22ee0a2c8bb828968c50a01183029b0218)) (_J 14 (_V 11 0x57410a2105b8287028b310e100c012838302eefd0e5811b5d03950311a90e440bba9c38f059ad60e38166b5838a2b18) (_V 11 0x38d0a2006c028611770a584e70295050d0a4845d428f11d20a6c477828d35a10a008ef029a0118)))) (_V 10 0x38d0a201a5c28608040a1445dc29611de0a546f482920c1111750a3c2d002800118)))) (_J 22 (_J 21 (_E (_v 9) (-1) (_V 4 0x1040103010c0219) (_J 23 (_V 11 0xe342880106035e0a1036f829703b90a58696029511750a3c477828d416a0a008ef02990118) (_J 14 (_V 11 0x90150a2105a82870105e30e181078a838304066d0e5807eea039504e4d40e481017dc38f080f9e0e38203e7838a3b18) (_J 14 (_V 12 0xe342870ad70a0c45dc296719d0a54aa7c29111750a3c3ab028e07070a343ab028a57410a0438382990118) (_V 11 0xe342880106035e0a1045dc2961a580a5445d428f0dbe0a38477828d416a0a008ef02990118))))) (_J 23 (_J 19 (_V 10 0x38d0a20041854f02840dbe0a5c0ee429611de0a54696029311750a3c9c482800118) (_V 10 0x38d0a20041836f829703b90a584778295153c0a4c696028211750a3d05a82800118)) (_J 14 (_V 11 0x90150a2105a82870105e30e181019b4396041e2a0e5413935039201fba80e081017dc38f080f9e0e38203e7838a3b18) (_J 14 (_V 11 0x38d0a1c1c1c28411770a5847782952a9f0a45c67428211750a3c3ab028e0eac0a295d042810118) (_J 19 (_V 10 0x38d0a2054ec28411770a5847782951a5c0a4c0c4445d428f0dbc0a389c482800118) (_V 10 0x38d0a20041845dc29611de0a5454f02931a580a0845d428f0dbe0a3905a82800118)))))) (_J 21 (_E (_v 9) (-1) (_V 4 0x1040103010c0219) (_J 23 (_J 14 (_V 11 0xe34288010611de0a0c45dc2971a580a5454f029211750a3c460c28e11830a2905a82800118) (_J 14 (_V 11 0x57410a2105b8287028b310e100c012838302eefd0e5811b5d03950311a90e440bba9c38f059ad60e38166b5838a2b18) (_V 11 0x38d0a20041845dc2971a580a540d7829211750a3d6c68477828d416a0a008ef02990118))) (_J 14 (_E (_v 9) 7 (_V 6 0x1030112010e010c010a021b) (_V 12 0xe3428801065b031a580a540ee429211750a3c460c28d11770a2c45dc289416a0a008c1829b0118)) (_J 14 (_V 11 0x57410a2105b8287028b310e100c012838302eefd0e5811b5d03950311a90e440bba9c38f059ad60e38166b5838a2b18) (_V 11 0xe34288010611770a586960295035e0a4845d428f11d20a6c477828d416a0a008ef02990118))))) (_J 19 (_V 10 0xe3428801060c0411770a5847782951a580a4c54c029211750a3c9c482800118) (_J 23 (_V 10 0x38d0a20041845dc29711de0a54460c29303b90a48696028211750a3d05a82800118) (_J 14 (_J 20 (_V 11 0xe34288010611770a5847782951a580a5054f029211750a3c303830289c482800118) (_J 20 (_V 11 0x38d0a201a5c28608100a1445dc29611de0a546f4829411750a3c303830282d002800118) (_E (_v 1) 0 (_V 11 0xe3428811770a584778295153e0a500c6445d428f0c0e0c0a27150a00697029b0118) (_E (_v 9) 8 (_V 6 0x1150114010e010c010a021c) (_V 12 0xe3428801065b1503b90a50696028211750a3c460c28d11770a2c45dc289416a0a008c1829c0118))))) (_J 14 (_V 11 0x2ca20a2105c4287021d690e5808a7883950311a90e641278283930331240e080874ac38f049c960e3812725838a1f18) (_V 10 0x38d0a20041845dc29611de0a5454f02931a580a0845d428f15300a6d05a82800118)))))))) 25 ⟨⟨⟨⟨rr0,⟨rr1,rr2⟩⟩,⟨⟨rr4,rr5⟩,⟨rr6,rr7⟩⟩⟩,⟨⟨rr8,⟨rr9,rr11⟩⟩,⟨⟨rr12.1,rr12.2⟩,⟨rr13.1,rr13.2⟩⟩⟩⟩,⟨⟨⟨rr17,⟨rr19.1,rr19.2⟩⟩,⟨⟨rr20,rr21⟩,⟨rr22,rr23⟩⟩⟩,⟨⟨⟨rr24,rr26⟩,⟨rr30,bad⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g := by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:16 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 16 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 16*((k-r+w)/16) ∧ 16*((k-r+w)/16) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*16*(g/128) ∧ 8*16*(g/128) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 16*(((2:ℤ)^l*D)/16) ∧ 16*(((2:ℤ)^l*D)/16) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:g ≤ r := by clear * - gr ii iv vn eu en;omega
  have rr22:2*g ≤ w+r ∨ 2*g-i ≤ r := by clear * - far ii iv vn eu en;omega
  have rr23:5*g ≤ 4*r ∨ 2*g ≤ w+r := by clear * - fd ii iv vn eu en;omega
  have rr24:w ≤ r+i ∨ w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wf ii iv vn eu en;omega
  have rr25:w ≤ 2*r+i := by clear * - wc ii iv vn eu en;omega
  have rr26:g-((2:ℤ)^l*D) ≤ 16*((g-(2:ℤ)^l*D)/16) ∧ 16*((g-(2:ℤ)^l*D)/16) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr27:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-16 ≤ 2*16*((k-r+w-16)/32) ∧ 2*16*((k-r+w-16)/32) ≤ k-r+w-16 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(955)*k+(4483)*r+(-4574)*e+(952)*w+(-4469)*g+(10005)*i+(-6748)*v+(4471)*((2:ℤ)^l*D)+(10000)*e+(909)*cash ≤ 0 := by clear * - hn;omega
  obtain rr23|rr23 := rr23
  ·linarith only[bad,rr11,rr12,rr19,rr2,rr20,rr23,rr6,rr7,rr8,rr9]
  ·linarith only[bad,rr0,rr11,rr12,rr19,rr20,rr21,rr23,rr3,rr7,rr9]
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:16 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 16 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 16*((k-r+w)/16) ∧ 16*((k-r+w)/16) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*16*(g/128) ∧ 8*16*(g/128) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 16*(((2:ℤ)^l*D)/16) ∧ 16*(((2:ℤ)^l*D)/16) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:k ≤ r-w ∧ r-w ≤ k := by clear * - kn ii iv vn eu en;omega
  have rr22:g-((2:ℤ)^l*D) ≤ r+i := by clear * - lg ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 2 ≤ r := by clear * - vr ii iv vn eu en;omega
  have rr24:g-((2:ℤ)^l*D) ≤ 16*((g-(2:ℤ)^l*D)/16) ∧ 16*((g-(2:ℤ)^l*D)/16) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr25:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr26:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-16 ≤ 2*16*((k-r+w-16)/32) ∧ 2*16*((k-r+w-16)/32) ≤ k-r+w-16 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(955)*k+(4483)*r+(-4574)*e+(952)*w+(-4469)*g+(10005)*i+(-6748)*v+(4471)*((2:ℤ)^l*D)+(10000)*e+(909)*cash ≤ 0 := by clear * - hn;omega
  obtain rr23|rr23 := rr23
  ·linarith only[bad,rr0,rr12,rr19,rr20,rr21,rr22,rr23,rr5,rr7,rr9]
  ·linarith only[bad,rr0,rr12,rr19,rr20,rr21,rr22,rr23,rr4,rr7,rr9]
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:16 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 16 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 16*((k-r+w)/16) ∧ 16*((k-r+w)/16) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*16*(g/128) ∧ 8*16*(g/128) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 16*(((2:ℤ)^l*D)/16) ∧ 16*(((2:ℤ)^l*D)/16) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wm ii iv vn eu en;omega
  have rr22:w ≤ 2*r+i-4*v := by clear * - wv ii iv vn eu en;omega
  have rr23:5*w ≤ 4*g+4*r-2*e+5*i+2 := by clear * - wp ii iv vn eu en;omega
  have rr24:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a := by clear * - va ii iv vn eu en;omega
  have rr25:g-((2:ℤ)^l*D) ≤ 16*((g-(2:ℤ)^l*D)/16) ∧ 16*((g-(2:ℤ)^l*D)/16) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr26:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-16 ≤ 2*16*((k-r+w-16)/32) ∧ 2*16*((k-r+w-16)/32) ≤ k-r+w-16 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(955)*k+(4483)*r+(-4574)*e+(952)*w+(-4469)*g+(10005)*i+(-6748)*v+(4471)*((2:ℤ)^l*D)+(10000)*e+(909)*cash ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 7 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (v)) (_L (e)))) (_B 5 (_B 4 (_L (k)) (_L (w))) (_B 6 (_L (cash)) (_L (a))))) (_B 11 (_B 9 (_B 8 (_L (((2:ℤ)^l))) (_L (((2:ℤ)^l*D)))) (_B 10 (_L (r)) (_L ((r-e)/2)))) (_B 13 (_B 12 (_L ((k-r+w)/16)) (_L (g))) (_B 14 (_L (g/128)) (_L ((k-r+w-16)/32)))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_v 1)))) (_B 3 (_L (_le (_n 0) (_v 2))) (_L (_le (_v 2) (_n 1))))) (_B 6 (_B 5 (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 3)) (_v 4)))) (_L (_le (_s (_s (_s (_m 8 (_v 3)) (_m 4 (_v 4))) (_n 34)) (_m 31 (_v 0))) (_v 5)))) (_B 7 (_L (_le (_n 0) (_v 5))) (_L (_le (_n 0) (_v 6)))))) (_B 12 (_B 10 (_B 9 (_L (_le (_g (_v 7)) (_v 8))) (_L (_le (_n 16) (_v 7)))) (_B 11 (_L (_le (_v 7) (_n 16))) (_L (_le (_s (_v 9) (_v 2)) (_m 2 (_v 10)))))) (_B 14 (_B 13 (_L (_le (_m 2 (_v 10)) (_s (_v 9) (_v 2)))) (_L (_le (_a (_s (_v 3) (_v 9)) (_v 4)) (_m 16 (_v 11))))) (_B 15 (_L (_le (_m 16 (_v 11)) (_a (_s (_v 3) (_v 9)) (_v 4)))) (_L (_le (_v 12) (_m 128 (_v 13)))))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L (_le (_m 128 (_v 13)) (_v 12))) (_L (_le (_m 8 (_v 7)) (_v 12)))) (_B 19 (_L (_le (_v 1) (_v 2))) (_L (_le (_v 4) (_s (_a (_m 2 (_v 12)) (_v 6)) (_v 9)))))) (_B 22 (_B 21 (_L (_le (_s (_a (_m 2 (_v 12)) (_v 6)) (_v 9)) (_v 4))) (_L (_le (_v 4) (_s (_a (_m 2 (_v 9)) (_v 0)) (_m 4 (_v 1)))))) (_B 23 (_L (_le (_m 5 (_v 4)) (_a (_a (_s (_a (_m 4 (_v 12)) (_m 4 (_v 9))) (_m 2 (_v 2))) (_m 5 (_v 0))) (_n 2)))) (_L (_al (_le (_n 0) (_v 8)) (_bo (_le (_s (_a (_s (_v 3) (_v 9)) (_v 4)) (_n 16)) (_m 32 (_v 14))) (_le (_m 32 (_v 14)) (_s (_a (_s (_v 3) (_v 9)) (_v 4)) (_n 16))))))))) (_B 28 (_B 26 (_B 25 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 955 (_v 3))) (_m 4483 (_v 9))) (_m (-4574) (_v 2))) (_m 952 (_v 4))) (_m (-4469) (_v 12))) (_m 10005 (_v 0))) (_m (-6748) (_v 1))) (_m 4471 (_v 8))) (_m 10000 (_v 2))) (_m 909 (_v 5))) (_n 0))) (_L _0)) (_B 27 (_L _0) (_L _0))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_L _0)))))) (_J 23 (_V 12 0x55382860b310a11b4d028268ca0a5c5f6c295395c0a5047e029209fa0a453f40289395c0a1ec4402800618) (_E (_v 11) 10 (_E (_v 0) 0 (_E (_v 14) 4 (_V 13 0x11c10a1855042843b320a085f6c2973fb40a50bb20292281f0a47a69428957530a20fed028783a60a000bed8039c0518) (_V 4 0x119010d201c101a)) (_V 13 0x11c10a1855042843b320a08fed02942ec80a48a07c29117db0a37a69428957530a20fed028783a60a6c05f6c039a0518)) (_E (_v 10) 42 (_V 14 0xe342864acc0a0c9c5429527120a50f2bc29103bb0a397ff828b01d4010e2445dc28827120a1e07e0281bffc0a6ceec029a0118) (_E (_v 0) 0 (_E (_v 3) 90 (_E (_v 13) 1 (_V 10 0xc080458103c14380430080029e051d051c021b501a) (_V 13 0x38d0a18372c28415320a08460c29411910a4045dc28a11770a20460c2871cd00a0423220039e17db0a74093029c0118)) (_E (_v 11) 11 (_E (_v 13) 1 (_V 14 0xe3428501dd0a08697029211750a3c29f028d07070a3045dc28a11770a2022ea0039fa7c00a78aa7c29d46fe0a70383829b0118) (_V 14 0x470428615410a10ecc82823fb40a50bb20292281f0a405f6c28d57530a295d4c2883fb40a1e0e98280140f800e7c05f6c039e0518)) (_E (_v 13) 1 (_V 13 0xaa70a158cb828211cc0a589b842957b8f0a3d81a428e34650a28d1942884c700a04f71e0039f0606900e7805535c39c0318) (_V 13 0x154e0a182cc42846d340a085f6c295395c0a5047e029209fa0a41a32828a68ca0a20e570287b1100a0013f40039f0618)))) (_E (_v 13) 1 (_V 14 0x11c10a194178282031683cc0a495d5428f12a70a39a8a828c57530a295d4c2882baa800e770d6829cd4540a6c04a9c039a0518) (_V 13 0x154e0a182cc42846d340a085f6c295395c0a5047e029209fa0a41a32828a68ca0a20e57028704fd000e76c44029c0618)))))) 25 ⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr3,rr4⟩⟩,⟨⟨rr7,rr8⟩,⟨rr9,rr10⟩⟩⟩,⟨⟨⟨rr11,rr12.1⟩,⟨rr12.2,rr13.1⟩⟩,⟨⟨rr13.2,rr14.1⟩,⟨rr14.2,rr15.1⟩⟩⟩⟩,⟨⟨⟨⟨rr15.2,rr19⟩,⟨rr20,rr21.1⟩⟩,⟨⟨rr21.2,rr22⟩,⟨rr23,rr28⟩⟩⟩,⟨⟨⟨bad,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)

def T75L449 : ueU  :=  ⟨35516,160525,2700,35513,-160510,1000005,-176028,160513,0⟩
theorem T75gL449 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=3) : T75L449.Good72 33334 j l  :=  by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩ := u4V ft lj
 have pd:8∣(2:ℤ)^l := show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l := dvd_trans (by decide : (2:ℤ)∣8) pd
 have gd:64∣g := (mul_dvd_mul_left 8 pd).trans gg
 have td := pd.trans tt
 have ds := pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g := fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0)  :=  (ng hn).1
 have lh:(2:ℤ)^l=8 := by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0)  :=  (ng hn).2
 have cs := ft.cases
 have an := ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩ := ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L449,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd := node g0
  have sh := sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 8*((k-r+w)/8) ∧ 8*((k-r+w)/8) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*8*(g/64) ∧ 8*8*(g/64) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 8*(((2:ℤ)^l*D)/8) ∧ 8*(((2:ℤ)^l*D)/8) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:g ≤ 0 ∧ 0 ≤ g := by clear * - g0 ii iv vn eu en;omega
  have rr20:w ≤ r+i := by clear * - wi ii iv vn eu en;omega
  have rr21:0 ≤ w ∨ -w ≤ k := by clear * - zero ii iv vn eu en;omega
  have rr22:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0 := by clear * - z3 ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k := by clear * - z3 ii iv vn eu en;omega
  have rr24:i+v ≤ 0 ∨ e ≤ 0 := by clear * - nd ii iv vn eu en;omega
  have rr25:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w ∨ k ≤ 1 := by clear * - sh ii iv vn eu en;omega
  have rr26:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D) := by clear * - zl ii iv vn eu en;omega
  have rr27:g-((2:ℤ)^l*D) ≤ 8*((g-(2:ℤ)^l*D)/8) ∧ 8*((g-(2:ℤ)^l*D)/8) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr28:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr30:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-8 ≤ 2*8*((k-r+w-8)/16) ∧ 2*8*((k-r+w-8)/16) ≤ k-r+w-8 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(35516)*k+(160525)*r+(2700)*e+(35513)*w+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*((2:ℤ)^l*D)+(33334)*cash ≤ 0 := by clear * - hn g0;omega
  exact _go 120 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (v))) (_B 3 (_L (e)) (_B 4 (_L (r)) (_L (k))))) (_B 8 (_B 6 (_L (w)) (_B 7 (_L (cash)) (_L (((2:ℤ)^l))))) (_B 9 (_L (((2:ℤ)^l*D))) (_B 10 (_L (g)) (_L ((k-r+w-8)/16)))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_a (_v 0) (_v 1)) (_n 1))) (_L (_le (_n 0) (_v 2))))) (_B 4 (_L (_le (_n 0) (_v 3))) (_B 5 (_L (_le (_n 0) (_a (_v 4) (_v 0)))) (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 4)) (_v 5))))))) (_B 9 (_B 7 (_L (_le (_s (_s (_s (_m 8 (_v 4)) (_m 4 (_v 5))) (_n 34)) (_m 31 (_v 0))) (_v 6))) (_B 8 (_L (_le (_n 0) (_v 6))) (_L (_le (_g (_v 7)) (_v 8))))) (_B 10 (_L (_le (_n 8) (_v 7))) (_B 11 (_L (_le (_v 7) (_n 8))) (_L (_al (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_g (_v 7))) (_al (_le (_v 7) (_a (_s (_v 4) (_v 3)) (_v 5))) (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 0)) (_le (_n 0) (_a (_s (_v 4) (_v 3)) (_v 5))))))))))) (_B 18 (_B 15 (_B 13 (_L (_le (_v 9) (_n 0))) (_B 14 (_L (_le (_n 0) (_v 9))) (_L (_le (_v 5) (_a (_v 3) (_v 0)))))) (_B 16 (_L (_al (_le (_n 0) (_v 5)) (_le (_g (_v 5)) (_v 4)))) (_B 17 (_L (_al (_le (_v 1) (_n 0)) (_bo (_le (_n 2) (_v 3)) (_le (_v 5) (_n 0))))) (_L (_al (_le (_v 1) (_n 0)) (_al (_le (_n 0) (_v 5)) (_le (_s (_n 1) (_v 5)) (_v 4)))))))) (_B 21 (_B 19 (_L (_al (_le (_s (_s (_v 3) (_v 4)) (_v 5)) (_v 8)) (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_v 8)))) (_B 20 (_L (_al (_le (_n 0) (_v 8)) (_bo (_le (_s (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 8)) (_m 16 (_v 10))) (_le (_m 16 (_v 10)) (_s (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 8)))))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 35516 (_v 4))) (_m 160525 (_v 3))) (_m 2700 (_v 2))) (_m 35513 (_v 5))) (_m (-160510) (_v 9))) (_m 1000005 (_v 0))) (_m (-176028) (_v 1))) (_m 160513 (_v 8))) (_m 33334 (_v 6))) (_n 0))))) (_B 22 (_L _0) (_B 23 (_L _0) (_L _0)))))) (_J 15 (_J 19 (_J 11 (_V 11 0x82360a1eaf9c28501a5fb0e1009cc043930a8c0a080ea6b438f0272fe0e3009cc3438b02730d0e242e62543800114) (_J 11 (_V 11 0x3ed340e1c47c77838638d8ca0e0da544ac39301c5840e0b5d5ba438e737f340e05a542a838ca6dc840e2e9b72103892b14) (_V 10 0x208d8287abe70a140697ec3830273010e4c2a302820203b20e3c09cbf838ccd120a2c34fa403800114))) (_J 18 (_J 11 (_V 11 0x82360a1eaf9c28501a5fb0e102a302820273010e480ea6b438f0272fe0e3013983838b04e60e0e242e62543800114) (_J 11 (_J 16 (_E (_v 0) 0 (_V 11 0x82360a1bd3b82830a8c0a0809cc0439202af9c0e40186a2c38e0272fe0e3008a5ac38b02296b0e241a73403960114) (_V 11 0x208d828702fdc60e0c2a302828abc0a480abe70390030e0272fe0e3007a11438a01e8450e203d09083960114)) (_V 11 0x82360a182a302820273010e48186a2c396070f790e400abe703810272fe0e3008a5ac38b02296b0e2408b55c3800114)) (_V 10 0x208d8287abe70a140697ec3830a8c0a0809cc043920203b20e3c09cbf838c0340130e2c34fa403800114))) (_V 10 0x82360a1eaf9c28501a5ef0e102a302820273010e480ea6b438f0c0e0272fe0e302e62543800114))) (_J 18 (_J 19 (_J 16 (_V 10 0x82360a1c04140bf71c38301e8470e4c2a302828aba0a480abe603900272fe0e303d09083800114) (_V 10 0x82360a1c041407a11c3930a8c0a0a2ae829202fdc70e400abe603810272fe0e3047c7683800114)) (_J 11 (_V 11 0xae790a1d57cc2860157ce0e14546028204e6020e4817ee3838f04e5fc0e3027307038b09cc1c0e244052cc3800214) (_J 11 (_J 16 (_E (_v 0) 0 (_V 11 0x82360a1bd3b82830a8c0a0809cc0439202af9c0e40186a2c38e0272fe0e3008a5ac38b02296b0e241a73403960114) (_V 11 0x208d828702fdc60e0c2a302828abc0a480abe70390030e0272fe0e3007a11438a01e8450e203d09083960114)) (_V 11 0x82360a182a302820273010e48186a2c396070f790e400abe703810272fe0e3008a5ac38b02296b0e2408b55c3800114)) (_J 16 (_V 10 0x82360a1c04140bf71c3830a8c0a0809cc0439202af980e4009cbf838c01e8470e2c3d09083800114) (_V 10 0x82360a1c04142a302820273010e480bf71c39002af980e0409cbf838c01e8470e2c47c7683800114))))) (_J 16 (_V 10 0x208d828701050c030a8c0a0809cc0439202af980e400bf6ec38f0272fe0e303d09083800114) (_J 19 (_V 10 0x82360a1c041409cc043930a8c0a0809cc343908aba0a3c0abe603810272fe0e3047c7683800114) (_J 11 (_J 17 (_V 11 0x208d828701050a8c0a0809cc0439202af980e440bf71c38f0272fe0e30302c30243d09083800114) (_J 17 (_V 11 0x82360a1eaf9c2850a8c0a0809cc043920203b20e440697ec38f0272fe0e30302c302434fa403800114) (_V 11 0x208d828701050a8c0a0809cc0439202fdc70e440abe603810272fe0e30302c302447c7683800114))) (_J 11 (_V 11 0x82360a182a302820273010e48186a2c395070f790e400abe703810272fe0e301c3db438b070f6d0e2408b55c3800114) (_V 10 0x82360a1c04142a302820273010e480bf71c39002af980e0409cbf838c02fdbb0e5c47c7683800114))))))) 21 ⟨⟨⟨⟨rr0,⟨rr2,rr3⟩⟩,⟨rr5,⟨rr6,rr7⟩⟩⟩,⟨⟨rr8,⟨rr9,rr11⟩⟩,⟨rr12.1,⟨rr12.2,rr17⟩⟩⟩⟩,⟨⟨⟨rr19.1,⟨rr19.2,rr20⟩⟩,⟨rr21,⟨rr22,rr23⟩⟩⟩,⟨⟨rr26,⟨rr30,bad⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g := by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 8*((k-r+w)/8) ∧ 8*((k-r+w)/8) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*8*(g/64) ∧ 8*8*(g/64) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 8*(((2:ℤ)^l*D)/8) ∧ 8*(((2:ℤ)^l*D)/8) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:g ≤ r := by clear * - gr ii iv vn eu en;omega
  have rr22:2*g ≤ w+r ∨ 2*g-i ≤ r := by clear * - far ii iv vn eu en;omega
  have rr23:5*g ≤ 4*r ∨ 2*g ≤ w+r := by clear * - fd ii iv vn eu en;omega
  have rr24:w ≤ r+i ∨ w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wf ii iv vn eu en;omega
  have rr25:w ≤ 2*r+i := by clear * - wc ii iv vn eu en;omega
  have rr26:g-((2:ℤ)^l*D) ≤ 8*((g-(2:ℤ)^l*D)/8) ∧ 8*((g-(2:ℤ)^l*D)/8) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr27:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-8 ≤ 2*8*((k-r+w-8)/16) ∧ 2*8*((k-r+w-8)/16) ≤ k-r+w-8 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(35516)*k+(160525)*r+(2700)*e+(35513)*w+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*((2:ℤ)^l*D)+(33334)*cash ≤ 0 := by clear * - hn;omega
  obtain rr23|rr23 := rr23
  ·linarith only[bad,rr0,rr11,rr12,rr19,rr2,rr20,rr23,rr6,rr8,rr9]
  ·linarith only[bad,rr0,rr11,rr12,rr19,rr2,rr20,rr21,rr23,rr7,rr9]
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 8*((k-r+w)/8) ∧ 8*((k-r+w)/8) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*8*(g/64) ∧ 8*8*(g/64) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 8*(((2:ℤ)^l*D)/8) ∧ 8*(((2:ℤ)^l*D)/8) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:k ≤ r-w ∧ r-w ≤ k := by clear * - kn ii iv vn eu en;omega
  have rr22:g-((2:ℤ)^l*D) ≤ r+i := by clear * - lg ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 2 ≤ r := by clear * - vr ii iv vn eu en;omega
  have rr24:g-((2:ℤ)^l*D) ≤ 8*((g-(2:ℤ)^l*D)/8) ∧ 8*((g-(2:ℤ)^l*D)/8) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr25:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr26:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-8 ≤ 2*8*((k-r+w-8)/16) ∧ 2*8*((k-r+w-8)/16) ≤ k-r+w-8 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(35516)*k+(160525)*r+(2700)*e+(35513)*w+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*((2:ℤ)^l*D)+(33334)*cash ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 6 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (v)) (_L (e)))) (_B 4 (_L (r)) (_B 5 (_L (k)) (_L (w))))) (_B 9 (_B 7 (_L (cash)) (_B 8 (_L (((2:ℤ)^l))) (_L ((r-e)/2)))) (_B 10 (_L (g)) (_B 11 (_L (((2:ℤ)^l*D))) (_L ((g-((2:ℤ)^l*D))/8)))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_a (_v 0) (_v 1)) (_n 1)))) (_B 3 (_L (_le (_v 2) (_n 1))) (_B 4 (_L (_le (_n 0) (_v 3))) (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 4)) (_v 5))))))) (_B 8 (_B 6 (_L (_le (_n 0) (_v 6))) (_B 7 (_L (_le (_n 8) (_v 7))) (_L (_le (_v 7) (_n 8))))) (_B 9 (_L (_le (_s (_v 3) (_v 2)) (_m 2 (_v 8)))) (_B 10 (_L (_le (_m 2 (_v 8)) (_s (_v 3) (_v 2)))) (_L (_le (_m 8 (_v 7)) (_v 9))))))) (_B 17 (_B 14 (_B 12 (_L (_le (_v 1) (_v 2))) (_B 13 (_L (_le (_v 4) (_s (_v 3) (_v 5)))) (_L (_le (_s (_v 3) (_v 5)) (_v 4))))) (_B 15 (_L (_le (_s (_v 9) (_v 10)) (_a (_v 3) (_v 0)))) (_B 16 (_L (_al (_le (_v 1) (_n 0)) (_le (_n 2) (_v 3)))) (_L (_le (_s (_v 9) (_v 10)) (_m 8 (_v 11))))))) (_B 20 (_B 18 (_L (_le (_m 8 (_v 11)) (_s (_v 9) (_v 10)))) (_B 19 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 35516 (_v 4))) (_m 160525 (_v 3))) (_m 2700 (_v 2))) (_m 35513 (_v 5))) (_m (-160510) (_v 9))) (_m 1000005 (_v 0))) (_m (-176028) (_v 1))) (_m 160513 (_v 10))) (_m 33334 (_v 6))) (_n 0))) (_L _0))) (_B 21 (_L _0) (_B 22 (_L _0) (_L _0)))))) (_J 15 (_V 11 0x208d828501048ac60a0c0a943038f0273010e3a2ae828d0a8c0a2c0c286018333d043800112) (_E (_v 1) 0 (_V 11 0x208d828501048ac60a3c09cc0438e8aba0a342a3028b030a18060ccf410e000a94303930112) (_E (_v 8) 0 (_V 4 0x102010f01080214) (_E (_v 4) 2 (_V 8 0x104010d010b03010109031502140813) (_E (_v 11) 0 (_V 13 0x208d82850273010e422ae428d0308520e2c0c280bf71838918060f42450e004e6020396031505fb8c0e5162d82930112) (_V 12 0x82360a1404122b1829102fdc70e3a2ae828d0a8c0a2c0a9430381030a18060ee9870e001158c03960112)))))) 19 ⟨⟨⟨⟨rr0,rr2⟩,⟨rr4,⟨rr5,rr7⟩⟩⟩,⟨⟨rr9,⟨rr12.1,rr12.2⟩⟩,⟨rr13.1,⟨rr13.2,rr19⟩⟩⟩⟩,⟨⟨⟨rr20,⟨rr21.1,rr21.2⟩⟩,⟨rr22,⟨rr23,rr24.1⟩⟩⟩,⟨⟨rr24.2,⟨bad,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 8*((k-r+w)/8) ∧ 8*((k-r+w)/8) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*8*(g/64) ∧ 8*8*(g/64) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 8*(((2:ℤ)^l*D)/8) ∧ 8*(((2:ℤ)^l*D)/8) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wm ii iv vn eu en;omega
  have rr22:w ≤ 2*r+i-4*v := by clear * - wv ii iv vn eu en;omega
  have rr23:5*w ≤ 4*g+4*r-2*e+5*i+2 := by clear * - wp ii iv vn eu en;omega
  have rr24:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a := by clear * - va ii iv vn eu en;omega
  have rr25:g-((2:ℤ)^l*D) ≤ 8*((g-(2:ℤ)^l*D)/8) ∧ 8*((g-(2:ℤ)^l*D)/8) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr26:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-8 ≤ 2*8*((k-r+w-8)/16) ∧ 2*8*((k-r+w-8)/16) ≤ k-r+w-8 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(35516)*k+(160525)*r+(2700)*e+(35513)*w+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*((2:ℤ)^l*D)+(33334)*cash ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 7 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (v)) (_L (e)))) (_B 5 (_B 4 (_L (k)) (_L (w))) (_B 6 (_L (cash)) (_L (a))))) (_B 11 (_B 9 (_B 8 (_L (((2:ℤ)^l))) (_L (((2:ℤ)^l*D)))) (_B 10 (_L (r)) (_L ((r-e)/2)))) (_B 13 (_B 12 (_L ((k-r+w)/8)) (_L (g))) (_B 14 (_L (g/64)) (_L ((k-r+w-8)/16)))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_v 1)))) (_B 3 (_L (_le (_a (_v 0) (_v 1)) (_n 1))) (_L (_le (_n 0) (_v 2))))) (_B 6 (_B 5 (_L (_le (_v 2) (_n 1))) (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 3)) (_v 4))))) (_B 7 (_L (_le (_n 0) (_v 5))) (_L (_le (_n 0) (_v 6)))))) (_B 12 (_B 10 (_B 9 (_L (_le (_g (_v 7)) (_v 8))) (_L (_le (_n 8) (_v 7)))) (_B 11 (_L (_le (_v 7) (_n 8))) (_L (_le (_s (_v 9) (_v 2)) (_m 2 (_v 10)))))) (_B 14 (_B 13 (_L (_le (_m 2 (_v 10)) (_s (_v 9) (_v 2)))) (_L (_le (_a (_s (_v 3) (_v 9)) (_v 4)) (_m 8 (_v 11))))) (_B 15 (_L (_le (_m 8 (_v 11)) (_a (_s (_v 3) (_v 9)) (_v 4)))) (_L (_le (_v 12) (_m 64 (_v 13)))))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L (_le (_m 64 (_v 13)) (_v 12))) (_L (_le (_m 8 (_v 7)) (_v 12)))) (_B 19 (_L (_le (_v 1) (_v 2))) (_L (_le (_v 4) (_s (_a (_m 2 (_v 12)) (_v 6)) (_v 9)))))) (_B 22 (_B 21 (_L (_le (_s (_a (_m 2 (_v 12)) (_v 6)) (_v 9)) (_v 4))) (_L (_le (_v 4) (_s (_a (_m 2 (_v 9)) (_v 0)) (_m 4 (_v 1)))))) (_B 23 (_L (_le (_m 5 (_v 4)) (_a (_a (_s (_a (_m 4 (_v 12)) (_m 4 (_v 9))) (_m 2 (_v 2))) (_m 5 (_v 0))) (_n 2)))) (_L (_al (_le (_v 1) (_n 0)) (_bo (_le (_v 6) (_n 1)) (_le (_n 1) (_v 6)))))))) (_B 28 (_B 26 (_B 25 (_L (_al (_le (_n 0) (_v 8)) (_bo (_le (_s (_a (_s (_v 3) (_v 9)) (_v 4)) (_n 8)) (_m 16 (_v 14))) (_le (_m 16 (_v 14)) (_s (_a (_s (_v 3) (_v 9)) (_v 4)) (_n 8)))))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 35516 (_v 3))) (_m 160525 (_v 9))) (_m 2700 (_v 2))) (_m 35513 (_v 4))) (_m (-160510) (_v 12))) (_m 1000005 (_v 0))) (_m (-176028) (_v 1))) (_m 160513 (_v 8))) (_m 33334 (_v 5))) (_n 0)))) (_B 27 (_L _0) (_L _0))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0))))))) (_J 24 (_V 12 0x124f9838602704e0e1404f688383160b090e61bd6c296039ad10e5434619c3940268740e444d0e803890d18670e1df0efac3800919) (_E (_v 0) 0 (_E (_v 11) 10 (_V 13 0x28b0e0e180bf73038508f9550e50d2f02920142200e0816ced03910345ec0e34857a6c3890c3f050e2023e5543874494150e0068bd8039c0519) (_E (_v 10) 21 (_E (_v 2) 0 (_V 10 0x11501140211030b100901070401031e061d011b) (_E (_v 10) 20 (_V 9 0x704011605140611090b30090507121f051b) (_J 23 (_E (_v 13) 1 (_V 14 0x28b0e0e1835b83039703160c3f020e3c0ad6b038e0ef4e10e3030fc1438a0c3f050e21312d28380030fc080128077a70839f0f29a30e7856b58039c0519) (_V 9 0x1c10045814501840242c141c06002a0121d051b)) (_V 14 0xa2c383866105630e11312d283a00e965e0e580d6e0c3954c4b4a0e5147f89839102b5ac0e39f99b6c38b0283b22b122430fc14388fccdb60e7456b58039c0519)))) (_E (_v 13) 1 (_V 14 0x28b0e0e1806ee5c38303160d6e0c0e4830fc0838f02b5ac0e383bd38438c0c3f050e2830fc143884c4b4a0e000c3f020049e1de9c20e7456b58039c0519) (_V 13 0x493e60e1809c138385013da20e0dbd6c296039ad10e5434619c3940268740e40582c2438a160b090e2034619c3877c3beb0e0268740039e0919)))) (_V 12 0x61a88386d01a0a147e9028301a2f60e54104cec394cd7c0a47b48c28a0759030e20104cec38701bd6c0e04a6ce2c39b0319))) 26 ⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr2,rr3⟩⟩,⟨⟨rr4,rr7⟩,⟨rr9,rr10⟩⟩⟩,⟨⟨⟨rr11,rr12.1⟩,⟨rr12.2,rr13.1⟩⟩,⟨⟨rr13.2,rr14.1⟩,⟨rr14.2,rr15.1⟩⟩⟩⟩,⟨⟨⟨⟨rr15.2,rr19⟩,⟨rr20,rr21.1⟩⟩,⟨⟨rr21.2,rr22⟩,⟨rr23,rr24⟩⟩⟩,⟨⟨⟨rr28,bad⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxHeartbeats 14000000
def T75L411 : ueU  :=  ⟨3404,4412,-2458,-381,-4397,10005,-9382,4400,0⟩
theorem T75gL411 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=2) : T75L411.Good75 1000 j l  :=  by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor bonus
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩ := u4V ft lj
 have pd:4∣(2:ℤ)^l := show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l := dvd_trans (by decide : (2:ℤ)∣4) pd
 have gd:32∣g := (mul_dvd_mul_left 8 pd).trans gg
 have td := pd.trans tt
 have ds := pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g := fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0)  :=  (ng hn).1
 have lh:(2:ℤ)^l=4 := by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0)  :=  (ng hn).2
 have cs := ft.cases
 have an := ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩ := ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L411,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd := node g0
  have sh := sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:4 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 4 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 4*((k-r+w)/4) ∧ 4*((k-r+w)/4) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*4*(g/32) ∧ 8*4*(g/32) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 4*(((2:ℤ)^l*D)/4) ∧ 4*(((2:ℤ)^l*D)/4) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:g ≤ 0 ∧ 0 ≤ g := by clear * - g0 ii iv vn eu en;omega
  have rr20:w ≤ r+i := by clear * - wi ii iv vn eu en;omega
  have rr21:0 ≤ w ∨ -w ≤ k := by clear * - zero ii iv vn eu en;omega
  have rr22:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0 := by clear * - z3 ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k := by clear * - z3 ii iv vn eu en;omega
  have rr24:i+v ≤ 0 ∨ e ≤ 0 := by clear * - nd ii iv vn eu en;omega
  have rr25:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w ∨ k ≤ 1 := by clear * - sh ii iv vn eu en;omega
  have rr26:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D) := by clear * - zl ii iv vn eu en;omega
  have rr27:g-((2:ℤ)^l*D) ≤ 4*((g-(2:ℤ)^l*D)/4) ∧ 4*((g-(2:ℤ)^l*D)/4) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr28:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr30:k ≤ 2 ∨ 1 ≤ r ∨ w ≤ -1 ∨ 1 ≤ w ∨ 1 ≤ i ∨ 1 ≤ v ∨ 4 ≤ cash := by clear * - bonus rn g0 ii iv vn eu en;omega
  have rr31:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-4 ≤ 2*4*((k-r+w-4)/8) ∧ 2*4*((k-r+w-4)/8) ≤ k-r+w-4 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(3404)*k+(4412)*r+(-2458)*e+(-381)*w+(-4397)*g+(10005)*i+(-9382)*v+(4400)*((2:ℤ)^l*D)+(1000)*cash ≤ 0 := by clear * - hn g0;omega
  exact _go 120 (_B 6 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (v)) (_L (e)))) (_B 4 (_L (r)) (_B 5 (_L (k)) (_L (w))))) (_B 9 (_B 7 (_L (cash)) (_B 8 (_L (((2:ℤ)^l))) (_L (((2:ℤ)^l*D))))) (_B 10 (_L ((r-e)/2)) (_B 11 (_L (g)) (_L ((k-r+w-4)/8)))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_a (_v 0) (_v 1)) (_n 1))))) (_B 5 (_B 4 (_L (_le (_v 2) (_n 1))) (_L (_le (_n 0) (_v 3)))) (_B 6 (_L (_le (_n 0) (_a (_v 4) (_v 0)))) (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 4)) (_v 5))))))) (_B 11 (_B 9 (_B 8 (_L (_le (_s (_s (_s (_m 8 (_v 4)) (_m 4 (_v 5))) (_n 34)) (_m 31 (_v 0))) (_v 6))) (_L (_le (_n 0) (_v 6)))) (_B 10 (_L (_le (_g (_v 7)) (_v 8))) (_L (_le (_n 4) (_v 7))))) (_B 13 (_B 12 (_L (_le (_v 7) (_n 4))) (_L (_le (_s (_v 3) (_v 2)) (_m 2 (_v 9))))) (_B 14 (_L (_le (_m 2 (_v 9)) (_s (_v 3) (_v 2)))) (_L (_al (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_g (_v 7))) (_al (_le (_v 7) (_a (_s (_v 4) (_v 3)) (_v 5))) (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 0)) (_le (_n 0) (_a (_s (_v 4) (_v 3)) (_v 5))))))))))) (_B 22 (_B 18 (_B 16 (_L (_le (_v 10) (_n 0))) (_B 17 (_L (_le (_n 0) (_v 10))) (_L (_le (_v 5) (_a (_v 3) (_v 0)))))) (_B 20 (_B 19 (_L (_al (_le (_n 0) (_v 5)) (_le (_g (_v 5)) (_v 4)))) (_L (_al (_le (_v 1) (_n 0)) (_bo (_le (_n 2) (_v 3)) (_le (_v 5) (_n 0)))))) (_B 21 (_L (_al (_le (_v 1) (_n 0)) (_al (_le (_n 0) (_v 5)) (_le (_s (_n 1) (_v 5)) (_v 4))))) (_L (_al (_le (_a (_v 0) (_v 1)) (_n 0)) (_le (_v 2) (_n 0))))))) (_B 26 (_B 24 (_B 23 (_L (_al (_le (_v 3) (_n 0)) (_al (_le (_n 2) (_v 3)) (_al (_le (_v 5) (_n 0)) (_al (_le (_n 2) (_v 5)) (_le (_v 4) (_n 1))))))) (_L (_al (_le (_s (_s (_v 3) (_v 4)) (_v 5)) (_v 8)) (_le (_a (_s (_v 4) (_v 3)) (_v 5)) (_v 8))))) (_B 25 (_L (_al (_le (_v 4) (_n 2)) (_al (_le (_n 1) (_v 3)) (_al (_le (_v 5) (_g (_n 1))) (_al (_le (_n 1) (_v 5)) (_al (_le (_n 1) (_v 0)) (_al (_le (_n 1) (_v 1)) (_le (_n 4) (_v 6))))))))) (_L (_al (_le (_n 0) (_v 8)) (_bo (_le (_s (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 4)) (_m 8 (_v 11))) (_le (_m 8 (_v 11)) (_s (_a (_s (_v 4) (_v 3)) (_v 5)) (_n 4)))))))) (_B 28 (_B 27 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 3404 (_v 4))) (_m 4412 (_v 3))) (_m (-2458) (_v 2))) (_m (-381) (_v 5))) (_m (-4397) (_v 10))) (_m 10005 (_v 0))) (_m (-9382) (_v 1))) (_m 4400 (_v 8))) (_m 1000 (_v 6))) (_n 0))) (_L _0)) (_B 29 (_L _0) (_L _0)))))) (_J 23 (_J 21 (_J 18 (_E (_v 9) (-1) (_V 4 0x1040103010c021b) (_J 25 (_V 11 0x3e80a201a9828607a20a1044c02990a0e0a5414a4292112d0a3c266828d1d310a004cd029b011a) (_J 14 (_V 11 0x13880a20b4cc2863e420a14c00828355f00a5c09c82957bee0a49578428fac1c0a3ab07028a051a) (_J 14 (_J 24 (_V 6 0x11801150111010e010a0101) (_J 24 (_J 22 (_Z 22 24) (_J 22 (_V 11 0x3e80a2026682830d4c0a5c3efc29624a60a543b24291112d0a3c0f9028b03e40a24f3c8280011a) (_J 22 (_V 11 0x2d5d0a212eec2870129a60e0c1841403980214d00e5c155c6c39604701a0e540851cc38f01e53c0e380794f038a1f1a) (_J 22 (_V 11 0x3e80a2026682830d4c0a5c3efc29624a60a547a20291112d0a3c0f9028b03e40a24b4cc280011a) (_V 6 0x11601150111010e010a0101))))) (_J 24 (_Z 18 24) (_J 24 (_J 22 (_V 5 0x1180116011501110101) (_J 22 (_V 11 0x3e80a2026682830d4c0a5c3efc29624a60a543b24291112d0a3c0f9028b03e40a24f3c8280011a) (_J 22 (_Z 22 24) (_J 22 (_V 11 0x3e80a2026682830d4c0a5c3efc29624a60a547a20291112d0a3c0f9028b03e40a24b4cc280011a) (_V 6 0x11601150111010e010a0101))))) (_J 24 (_V 3 0x11801150101) (_J 24 (_V 3 0x11801150100) (_V 12 0x189428403e80a60353029724a60a543b24291112d0a3c266828d03e40a2c0f902893cf20a004cd029b011a))))))) (_V 11 0x7d00a20494c28605360a10898029719670a48896828f2c6e0a384cd028d17310a0099a029b021a))))) (_E (_v 9) (-1) (_V 4 0x1040103010c021b) (_J 25 (_V 11 0xbb80a203b2428616e60a10ce4029932ce0a54294829233870a3c733828d7bb20a00e67029b031a) (_J 14 (_V 11 0xbb80a203b242861cce0a0cce4029732ce0a54f81829233870a3d9d1028e67440a29eec8280031a) (_J 14 (_J 24 (_V 6 0x11801150111010e010a0101) (_J 24 (_J 22 (_Z 22 24) (_J 22 (_V 11 0x3e80a2026682830d4c0a5c3efc29624a60a543b24291112d0a3c0f9028b03e40a24f3c8280011a) (_J 22 (_V 11 0x2d5d0a212eec2870129a60e0c1841403980214d00e5c155c6c39604701a0e540851cc38f01e53c0e380794f038a1f1a) (_J 22 (_V 11 0x3e80a2026682830d4c0a5c3efc29624a60a547a20291112d0a3c0f9028b03e40a24b4cc280011a) (_V 6 0x11601150111010e010a0101))))) (_J 24 (_V 12 0xfa0287342e0a10f6a429811300a5d480c295112d0a3c6d7028e099a0a346d7028a2d5d0a044cd029b011a) (_J 24 (_J 22 (_V 5 0x1180116011501110101) (_J 22 (_V 11 0x3e80a2026682830d4c0a5c3efc29624a60a543b24291112d0a3c0f9028b03e40a24f3c8280011a) (_J 22 (_Z 22 24) (_J 22 (_V 11 0x3e80a2026682830d4c0a5c3efc29624a60a547a20291112d0a3c0f9028b03e40a24b4cc280011a) (_V 6 0x11601150111010e010a0101))))) (_J 24 (_V 3 0x11801150101) (_J 24 (_V 3 0x11801150100) (_V 12 0x189428403e80a60353029724a60a543b24291112d0a3c266828d03e40a2c0f902893cf20a004cd029b011a))))))) (_V 11 0xbb80a203b2428621380a10ce4029732ce0a54ce1c28f293e0a38733828d7bb20a00e67029b031a)))))) (_J 25 (_J 19 (_V 10 0x2ee02880ec90a18f818284293e0a6429482971cce0a54cb3829333870a3d2390280031a) (_V 10 0x2ee02880ec90a18a4f82990a520a5c73382953e060a4ccb3828233870a3deec8280031a)) (_J 14 (_V 11 0xbb80a203b242863e060a10ce402971cce0a54cb3828233870a3ca4f828e293e0a29eec8280031a) (_J 14 (_J 19 (_J 24 (_V 11 0x3e80a203efc2843cf20a6044c0297099a0a552eec29124a60a0844b428f390e0a38e43828a011a) (_J 24 (_V 11 0x3e80a203efc2980d4c0a5c266829524a60a4c3b24291112d0a3c0f9028b03e40a246130280011a) (_J 24 (_V 11 0x52030a209c5428704eb200e100e7d4c3980214d00e5c04a69839504701a0e4c0851cc38fc00c0a3b003028a1f1a) (_J 24 (_V 11 0x3e80a203efc2980d4c0a5c266829524a60a4c7a20291112d0a3c0f9028b03e40a242234280011a) (_J 24 (_V 11 0x3e80a203efc284184c0a603530297099a0a5492982930ec90a4444b428f03e40a2c0f90289011a) (_J 24 (_Z 19 24) (_V 11 0xfbf0a100fa02980d4c0a5c266829524a60a4c3b24291112d0a3c0f9028b03e40a246130280011a))))))) (_V 11 0x2d5d0a212eec2870214d00e5c04a69839505571b0e7018414039304701a0e080851cc38f01e53c0e380794f038a1f1a)) (_J 19 (_V 10 0xfa02880fbf0a1044c0297099a0a5492982930ec90a4444b428f03e40a386130280011a) (_V 10 0x2ee02880ec90a18ce402971cce0a54f81829332ce0a08ce1c28f293e0a39eec8280031a)))))) (_J 18 (_J 21 (_E (_v 9) (-1) (_V 4 0x1040103010c021b) (_J 25 (_V 11 0x7d00a20494c28618520a6428382971e9d0a4814d8291225a0a3c4cd028d11fb0a0099a029b021a) (_J 14 (_E (_v 9) 1 (_V 9 0x105010301150112010e010c010a0101021d) (_V 12 0x1f4028812530a1814d82850f440a5c7a74292225a0a3c4cd028d131c0a2c4c7028911fb0a0099a029d021a)) (_J 14 (_V 12 0xfa028806250a1044c029724a60a543b24291112d0a3c79f028e099a0a3479f028a3cf20a004cd029b011a) (_V 11 0x7d00a20494c28605360a1489802971e9d0a48896828f131c0a744cd028d11fb0a0099a029b021a))))) (_J 25 (_V 10 0x1f4028812530a1861a828418520a64283829713340a54659c292225a0a3c5cc4280021a) (_J 14 (_E (_v 0) 0 (_V 11 0x7d00a20494c286186a0a14898029713340a54c744292225a0a3c6038602804e429c021a) (_V 11 0x3e80a207a2028511300a5c26682950fbf0a489298282112d0a3c30383028b4cc29c011a)) (_J 14 (_V 11 0x3e80a2044c0297099a0a543efc2921e880a449298282112d0a3c79f028e1e7c0a28b4cc280011a) (_V 10 0x1f4028812530a185cc428501390a10898029713340a54c260292225a0a3c048429c021a))))) (_J 21 (_E (_v 9) (-1) (_V 4 0x1040103010c021b) (_J 25 (_V 11 0xbb80a203b2428616e60a10ce4029932ce0a54294829233870a3c733828d7bb20a00e67029b031a) (_J 14 (_E (_v 9) 1 (_V 6 0x1030112010e010c010a021d) (_V 12 0x2ee02880ec90a185b9829732ce0a5484e029233870a3c733828d1caa0a2c72a82897bb20a00e67029d031a)) (_J 14 (_V 12 0xfa028806250a1044c029724a60a543b24291112d0a3c79f028e099a0a3479f028a3cf20a004cd029b011a) (_V 11 0xbb80a203b2428633900a5ccb3829521380a48ce1c28f1caa0a74733828d7bb20a00e67029b031a))))) (_J 19 (_V 10 0xbb80a203b24286240433900a5c733829532ce0a4cf78829233870a3d2390280031a) (_J 25 (_V 10 0x2ee02880ec90a18ce402991cce0a54ced02930a520a48cb3828233870a3deec8280031a) (_J 14 (_J 20 (_V 11 0xbb80a203b2428633900a5c733829532ce0a50f81829233870a3c903890292390280031a) (_J 20 (_V 11 0x7d00a20494c28622600a5c4cd029519670a5061a8292225a0a3c603860285cc4280021a) (_V 11 0xbb80a203b2428633900a5c73382953e060a50cb3828233870a3c90389029eec8280031a))) (_J 14 (_V 11 0x3e80a2044c0297099a0a543b2429b1e880a4c9298282112d0a3c79f028e1e7c0a292eec280011a) (_V 10 0x2ee02880ec90a18ce402971cce0a54f81829332ce0a08ce1c28f3de20a75eec8280031a)))))))) 27 ⟨⟨⟨⟨rr0,⟨rr1,rr2⟩⟩,⟨⟨rr4,rr5⟩,⟨rr6,rr7⟩⟩⟩,⟨⟨⟨rr8,rr9⟩,⟨rr11,rr12.1⟩⟩,⟨⟨rr12.2,rr13.1⟩,⟨rr13.2,rr17⟩⟩⟩⟩,⟨⟨⟨rr19.1,⟨rr19.2,rr20⟩⟩,⟨⟨rr21,rr22⟩,⟨rr23,rr24⟩⟩⟩,⟨⟨⟨rr25,rr26⟩,⟨rr30,rr31⟩⟩,⟨⟨bad,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g := by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:4 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 4 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 4*((k-r+w)/4) ∧ 4*((k-r+w)/4) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*4*(g/32) ∧ 8*4*(g/32) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 4*(((2:ℤ)^l*D)/4) ∧ 4*(((2:ℤ)^l*D)/4) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:g ≤ r := by clear * - gr ii iv vn eu en;omega
  have rr22:2*g ≤ w+r ∨ 2*g-i ≤ r := by clear * - far ii iv vn eu en;omega
  have rr23:5*g ≤ 4*r ∨ 2*g ≤ w+r := by clear * - fd ii iv vn eu en;omega
  have rr24:w ≤ r+i ∨ w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wf ii iv vn eu en;omega
  have rr25:w ≤ 2*r+i := by clear * - wc ii iv vn eu en;omega
  have rr26:g-((2:ℤ)^l*D) ≤ 4*((g-(2:ℤ)^l*D)/4) ∧ 4*((g-(2:ℤ)^l*D)/4) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr27:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-4 ≤ 2*4*((k-r+w-4)/8) ∧ 2*4*((k-r+w-4)/8) ≤ k-r+w-4 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(3404)*k+(4412)*r+(-2458)*e+(-381)*w+(-4397)*g+(10005)*i+(-9382)*v+(4400)*((2:ℤ)^l*D)+(1000)*cash ≤ 0 := by clear * - hn;omega
  obtain rr22|rr22 := rr22
  ·linarith only[bad,rr0,rr11,rr12,rr19,rr20,rr21,rr22,rr4,rr7,rr9]
  ·linarith only[bad,rr11,rr12,rr19,rr2,rr22,rr4,rr6,rr7,rr8,rr9]
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:4 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 4 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 4*((k-r+w)/4) ∧ 4*((k-r+w)/4) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*4*(g/32) ∧ 8*4*(g/32) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 4*(((2:ℤ)^l*D)/4) ∧ 4*(((2:ℤ)^l*D)/4) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:k ≤ r-w ∧ r-w ≤ k := by clear * - kn ii iv vn eu en;omega
  have rr22:g-((2:ℤ)^l*D) ≤ r+i := by clear * - lg ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 2 ≤ r := by clear * - vr ii iv vn eu en;omega
  have rr24:g-((2:ℤ)^l*D) ≤ 4*((g-(2:ℤ)^l*D)/4) ∧ 4*((g-(2:ℤ)^l*D)/4) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr25:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr26:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-4 ≤ 2*4*((k-r+w-4)/8) ∧ 2*4*((k-r+w-4)/8) ≤ k-r+w-4 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(3404)*k+(4412)*r+(-2458)*e+(-381)*w+(-4397)*g+(10005)*i+(-9382)*v+(4400)*((2:ℤ)^l*D)+(1000)*cash ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 6 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (v)) (_L (e)))) (_B 4 (_L (r)) (_B 5 (_L (k)) (_L (w))))) (_B 9 (_B 7 (_L (cash)) (_B 8 (_L (((2:ℤ)^l))) (_L ((r-e)/2)))) (_B 10 (_L (g)) (_B 11 (_L (((2:ℤ)^l*D))) (_L ((g-((2:ℤ)^l*D))/4)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_a (_v 0) (_v 1)) (_n 1))))) (_B 5 (_B 4 (_L (_le (_v 2) (_n 1))) (_L (_le (_n 0) (_v 3)))) (_B 6 (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 4)) (_v 5)))) (_L (_le (_n 0) (_v 6)))))) (_B 10 (_B 8 (_L (_le (_n 4) (_v 7))) (_B 9 (_L (_le (_v 7) (_n 4))) (_L (_le (_s (_v 3) (_v 2)) (_m 2 (_v 8)))))) (_B 12 (_B 11 (_L (_le (_m 2 (_v 8)) (_s (_v 3) (_v 2)))) (_L (_le (_m 8 (_v 7)) (_v 9)))) (_B 13 (_L (_le (_v 1) (_v 2))) (_L (_le (_v 4) (_s (_v 3) (_v 5)))))))) (_B 21 (_B 17 (_B 15 (_L (_le (_s (_v 3) (_v 5)) (_v 4))) (_B 16 (_L (_le (_s (_v 9) (_v 10)) (_a (_v 3) (_v 0)))) (_L (_al (_le (_v 1) (_n 0)) (_le (_n 2) (_v 3)))))) (_B 19 (_B 18 (_L (_le (_s (_v 9) (_v 10)) (_m 4 (_v 11)))) (_L (_le (_m 4 (_v 11)) (_s (_v 9) (_v 10))))) (_B 20 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 3404 (_v 4))) (_m 4412 (_v 3))) (_m (-2458) (_v 2))) (_m (-381) (_v 5))) (_m (-4397) (_v 9))) (_m 10005 (_v 0))) (_m (-9382) (_v 1))) (_m 4400 (_v 10))) (_m 1000 (_v 6))) (_n 0))) (_L _0)))) (_B 24 (_B 22 (_L _0) (_B 23 (_L _0) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_E (_v 8) (-1) (_V 4 0x104010301090214) (_J 16 (_E (_v 2) 0 (_V 11 0xbb80a183b242850a760a10cb3829033900a3c294828e090b480715540a0073382950313) (_E (_v 0) 0 (_E (_v 4) 0 (_V 8 0x105010e010a04010317031601150214) (_V 11 0xfa028601710a1426682831ee20a4044c028f0c0d030b180711920a0029d82970113)) (_V 12 0x2ee02860ec90a14496028332ce0a40ce4028f0a520a38242c29d828a480715540a5853b02940313))) (_E (_v 0) 0 (_E (_v 8) 0 (_V 4 0x103011001090216) (_E (_v 1) 0 (_V 12 0x2ee02860ec90a14496028333900a3c294828e090b0a760a29201c555028032ce0a5c53b02960313) (_E (_v 4) 2 (_V 8 0x105010e010c010a0318051702160315) (_E (_v 11) 0 (_V 13 0x3e80a1844c0291017d0a34189428c1e810a080c2c3efc28a180745960a0113002990ec90a607df82960113) (_E (_v 8) 1 (_V 7 0x1030112010f0109021a04190115) (_E (_v 11) 1 (_V 13 0xbb80a183b2428533900a44294828e21380a304658282090b3e060a29201d69e8280ce400a6df03029a0313) (_V 12 0x2ee02860ec90a1473382830a760a48f81828f0a520a38cb38282090b48073dac0a00a76029b0313))))))) (_V 11 0xbb80a183b242851cce0a0c29d829033900a3c294828e32ce0a08242d201d20882950313)))) 20 ⟨⟨⟨⟨rr0,⟨rr1,rr2⟩⟩,⟨⟨rr4,rr5⟩,⟨rr7,rr9⟩⟩⟩,⟨⟨rr12.1,⟨rr12.2,rr13.1⟩⟩,⟨⟨rr13.2,rr19⟩,⟨rr20,rr21.1⟩⟩⟩⟩,⟨⟨⟨rr21.2,⟨rr22,rr23⟩⟩,⟨⟨rr24.1,rr24.2⟩,⟨bad,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:4 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 4 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 4*((k-r+w)/4) ∧ 4*((k-r+w)/4) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*4*(g/32) ∧ 8*4*(g/32) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 4*(((2:ℤ)^l*D)/4) ∧ 4*(((2:ℤ)^l*D)/4) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wm ii iv vn eu en;omega
  have rr22:w ≤ 2*r+i-4*v := by clear * - wv ii iv vn eu en;omega
  have rr23:5*w ≤ 4*g+4*r-2*e+5*i+2 := by clear * - wp ii iv vn eu en;omega
  have rr24:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a := by clear * - va ii iv vn eu en;omega
  have rr25:g-((2:ℤ)^l*D) ≤ 4*((g-(2:ℤ)^l*D)/4) ∧ 4*((g-(2:ℤ)^l*D)/4) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr26:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-4 ≤ 2*4*((k-r+w-4)/8) ∧ 2*4*((k-r+w-4)/8) ≤ k-r+w-4 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(3404)*k+(4412)*r+(-2458)*e+(-381)*w+(-4397)*g+(10005)*i+(-9382)*v+(4400)*((2:ℤ)^l*D)+(1000)*cash ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 7 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (v)) (_L (e)))) (_B 5 (_B 4 (_L (k)) (_L (w))) (_B 6 (_L (cash)) (_L (a))))) (_B 11 (_B 9 (_B 8 (_L (((2:ℤ)^l))) (_L (((2:ℤ)^l*D)))) (_B 10 (_L (r)) (_L ((r-e)/2)))) (_B 13 (_B 12 (_L ((k-r+w)/4)) (_L (g))) (_B 14 (_L (g/32)) (_L ((k-r+w-4)/8)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_v 1)))) (_B 3 (_L (_le (_a (_v 0) (_v 1)) (_n 1))) (_L (_le (_n 0) (_v 2))))) (_B 6 (_B 5 (_L (_le (_v 2) (_n 1))) (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 3)) (_v 4))))) (_B 7 (_L (_le (_n 0) (_v 5))) (_L (_le (_n 0) (_v 6)))))) (_B 12 (_B 10 (_B 9 (_L (_le (_g (_v 7)) (_v 8))) (_L (_le (_n 4) (_v 7)))) (_B 11 (_L (_le (_v 7) (_n 4))) (_L (_le (_s (_v 9) (_v 2)) (_m 2 (_v 10)))))) (_B 14 (_B 13 (_L (_le (_m 2 (_v 10)) (_s (_v 9) (_v 2)))) (_L (_le (_a (_s (_v 3) (_v 9)) (_v 4)) (_m 4 (_v 11))))) (_B 15 (_L (_le (_m 4 (_v 11)) (_a (_s (_v 3) (_v 9)) (_v 4)))) (_B 16 (_L (_le (_v 12) (_m 32 (_v 13)))) (_L (_le (_m 32 (_v 13)) (_v 12)))))))) (_B 25 (_B 21 (_B 19 (_B 18 (_L (_le (_m 8 (_v 7)) (_v 12))) (_L (_le (_v 1) (_v 2)))) (_B 20 (_L (_le (_v 4) (_s (_a (_m 2 (_v 12)) (_v 6)) (_v 9)))) (_L (_le (_s (_a (_m 2 (_v 12)) (_v 6)) (_v 9)) (_v 4))))) (_B 23 (_B 22 (_L (_le (_v 4) (_s (_a (_m 2 (_v 9)) (_v 0)) (_m 4 (_v 1))))) (_L (_le (_m 5 (_v 4)) (_a (_a (_s (_a (_m 4 (_v 12)) (_m 4 (_v 9))) (_m 2 (_v 2))) (_m 5 (_v 0))) (_n 2))))) (_B 24 (_L (_al (_le (_v 1) (_n 0)) (_bo (_le (_v 6) (_n 1)) (_le (_n 1) (_v 6))))) (_L (_al (_le (_n 0) (_v 8)) (_bo (_le (_s (_a (_s (_v 3) (_v 9)) (_v 4)) (_n 4)) (_m 8 (_v 14))) (_le (_m 8 (_v 14)) (_s (_a (_s (_v 3) (_v 9)) (_v 4)) (_n 4))))))))) (_B 29 (_B 27 (_B 26 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 3404 (_v 3))) (_m 4412 (_v 9))) (_m (-2458) (_v 2))) (_m (-381) (_v 4))) (_m (-4397) (_v 12))) (_m 10005 (_v 0))) (_m (-9382) (_v 1))) (_m 4400 (_v 8))) (_m 1000 (_v 5))) (_n 0))) (_L _0)) (_B 28 (_L _0) (_L _0))) (_B 31 (_B 30 (_L _0) (_L _0)) (_B 32 (_L _0) (_B 33 (_L _0) (_L _0))))))) (_J 24 (_V 12 0x1194028677ac0a166ac82840135600e6024442962d3f0a56ddd8294157e0a46afc0289b7760a1ff7882801219) (_E (_v 11) 10 (_E (_v 14) 4 (_E (_v 0) 0 (_E (_v 2) 0 (_V 13 0x13880a18b54428518260a60f81829401fa0a4898ac291db680a2557c02883e060a1cedd828031fc0a7b04c029c0519) (_E (_v 10) 11 (_V 12 0x1050504021803140611050b3009030704010a1f031d101c) (_J 23 (_E (_v 13) 1 (_V 14 0xfa028606a60a14283829705290a501b6c28f0c130a3044c028a11300a2014a428713230a036d802a018260a7c09e429e0119) (_V 14 0x4e202862d510a14c00828418260a6007e82973e060a5098ac29055f00a2957c02883e060a1cedd828004c5600e8304c029c0519)) (_V 13 0x13880a18b54428530020a1060982983e060a80f81829401fa0a0898ac291db680a2557c02883d700a0304c029c0519)))) (_V 13 0x13880a18b54428530020a1060982983e060a5007e8282262b0a476da028955f00a20f8182873d700a7704c029c0519)) (_V 4 0x11a010d081c041b)) (_E (_v 0) 0 (_E (_v 10) 10 (_V 9 0x704011605140611090b30090507121d051c) (_E (_v 3) 22 (_E (_v 13) 1 (_V 10 0x3030116040f050e010c801f051e021d051c141b) (_V 10 0x20501140210010e01070801401f051e061c041b)) (_J 23 (_E (_v 13) 1 (_V 13 0x13880a1a5038297017d0a588cc02925bd50a3d40e028c55f00a2957c0288bbf80a002dea8039f427c0a7a81c029d0519) (_E (_v 2) 0 (_V 13 0xbb80a184fc82850c130a546e3829403950a40ce4028a33900a206e3828712220a04b5582801cce0a81ca8029f0319) (_E (_v 11) 21 (_V 14 0x4e202862d510a14c00828401fa0a5cf818294262b0a40609828d55f00a2957c02883e060a1cedd828060980a8413158039f0519) (_V 13 0x5dc00a1a5344285c97c0a1039e829647130a57ac40294157e0a3806720038a019c800e23ac40287015c100e0157e02a11819)))) (_E (_v 1) 0 (_E (_v 13) 1 (_V 14 0xfa0286017d0a5c05f4293091f0a48509c28f12b90a3044c028a11300a209c542800284e00e846e1c2a00d4c0a7895c829d0119) (_V 13 0x23280a18ef582853e440a11ab4029f0c130a59ab402940abf0a426ac028a9ab00a21bf702800157e00e8569f82a00919)) (_E (_v 13) 1 (_V 14 0xfa0286099a0a11487c3c6c295521410890a3c353028e11300a2844c028817fa0a000844803a117c60a80d4c029b0119) (_V 13 0xbb80a184fc82851cce0a106e3829f0c130a546e3829403950a40ce4028a33900a20b55828072a00a8448882a00319)))))) (_E (_v 13) 1 (_V 14 0xfa0286099a0a103c6c295521410890a3c353028e11300a2844c0288520717c60a0408448039d17fa0a70d4c029b0119) (_V 13 0xbb80a184fc82851cce0a10304c2951b8e0a500e5429033900a28ce402881b8e0a1c488828172a00a74b55829c0319))))) 26 ⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr2,rr3⟩⟩,⟨⟨rr4,rr7⟩,⟨rr9,rr10⟩⟩⟩,⟨⟨⟨rr11,rr12.1⟩,⟨rr12.2,rr13.1⟩⟩,⟨⟨rr13.2,rr14.1⟩,⟨rr14.2,⟨rr15.1,rr15.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr19,rr20⟩,⟨rr21.1,rr21.2⟩⟩,⟨⟨rr22,rr23⟩,⟨rr24,rr28⟩⟩⟩,⟨⟨⟨bad,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
def T75L664 : ueU  :=  ⟨4245,6441,-3179,-130,-6426,10005,2,6429,0⟩
theorem T75gL664 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=1) : T75L664.Good75 1094 j l  :=  by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor bonus
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩ := u4V ft lj
 have pd:2∣(2:ℤ)^l := show (2:ℤ)^1∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l := dvd_trans (by decide : (2:ℤ)∣2) pd
 have gd:16∣g := (mul_dvd_mul_left 8 pd).trans gg
 have td := pd.trans tt
 have ds := pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g := fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0)  :=  (ng hn).1
 have lh:(2:ℤ)^l=2 := by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0)  :=  (ng hn).2
 have cs := ft.cases
 have an := ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩ := ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L664,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd := node g0
  have sh := sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:2 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 2 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 2*((k-r+w)/2) ∧ 2*((k-r+w)/2) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*2*(g/16) ∧ 8*2*(g/16) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 2*(((2:ℤ)^l*D)/2) ∧ 2*(((2:ℤ)^l*D)/2) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:g ≤ 0 ∧ 0 ≤ g := by clear * - g0 ii iv vn eu en;omega
  have rr20:w ≤ r+i := by clear * - wi ii iv vn eu en;omega
  have rr21:0 ≤ w ∨ -w ≤ k := by clear * - zero ii iv vn eu en;omega
  have rr22:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0 := by clear * - z3 ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k := by clear * - z3 ii iv vn eu en;omega
  have rr24:i+v ≤ 0 ∨ e ≤ 0 := by clear * - nd ii iv vn eu en;omega
  have rr25:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w ∨ k ≤ 1 := by clear * - sh ii iv vn eu en;omega
  have rr26:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D) := by clear * - zl ii iv vn eu en;omega
  have rr27:g-((2:ℤ)^l*D) ≤ 2*((g-(2:ℤ)^l*D)/2) ∧ 2*((g-(2:ℤ)^l*D)/2) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr28:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr30:k ≤ 1 ∨ 1 ≤ r ∨ w ≤ -1 ∨ 1 ≤ w ∨ 1 ≤ i ∨ 1 ≤ v ∨ 4 ≤ cash := by clear * - bonus rn g0 ii iv vn eu en;omega
  have rr31:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-2 ≤ 2*2*((k-r+w-2)/4) ∧ 2*2*((k-r+w-2)/4) ≤ k-r+w-2 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(4245)*k+(6441)*r+(-3179)*e+(-130)*w+(-6426)*g+(10005)*i+(2)*v+(6429)*((2:ℤ)^l*D)+(1094)*cash ≤ 0 := by clear * - hn g0;omega
  exact _go 120 (_B 6 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (v)) (_L (e)))) (_B 4 (_L (r)) (_B 5 (_L (k)) (_L (cash))))) (_B 9 (_B 7 (_L (((2:ℤ)^l))) (_B 8 (_L (((2:ℤ)^l*D))) (_L ((r-e)/2)))) (_B 10 (_L (w)) (_B 11 (_L (g)) (_L ((k-r+w-2)/4)))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_a (_v 0) (_v 1)) (_n 1))))) (_B 4 (_L (_le (_v 2) (_n 1))) (_B 5 (_L (_le (_n 0) (_v 3))) (_L (_le (_n 0) (_a (_v 4) (_v 0))))))) (_B 9 (_B 7 (_L (_le (_n 0) (_v 5))) (_B 8 (_L (_le (_g (_v 6)) (_v 7))) (_L (_le (_n 2) (_v 6))))) (_B 11 (_B 10 (_L (_le (_v 6) (_n 2))) (_L (_le (_s (_v 3) (_v 2)) (_m 2 (_v 8))))) (_B 12 (_L (_le (_m 2 (_v 8)) (_s (_v 3) (_v 2)))) (_L (_al (_le (_a (_s (_v 4) (_v 3)) (_v 9)) (_g (_v 6))) (_al (_le (_v 6) (_a (_s (_v 4) (_v 3)) (_v 9))) (_bo (_le (_a (_s (_v 4) (_v 3)) (_v 9)) (_n 0)) (_le (_n 0) (_a (_s (_v 4) (_v 3)) (_v 9))))))))))) (_B 20 (_B 16 (_B 14 (_L (_le (_v 10) (_n 0))) (_B 15 (_L (_le (_n 0) (_v 10))) (_L (_le (_v 9) (_a (_v 3) (_v 0)))))) (_B 18 (_B 17 (_L (_al (_le (_n 0) (_v 9)) (_le (_g (_v 9)) (_v 4)))) (_L (_al (_le (_v 1) (_n 0)) (_bo (_le (_n 2) (_v 3)) (_le (_v 9) (_n 0)))))) (_B 19 (_L (_al (_le (_a (_v 0) (_v 1)) (_n 0)) (_le (_v 2) (_n 0)))) (_L (_al (_le (_v 3) (_n 0)) (_al (_le (_n 2) (_v 3)) (_al (_le (_v 9) (_n 0)) (_al (_le (_n 2) (_v 9)) (_le (_v 4) (_n 1)))))))))) (_B 23 (_B 21 (_L (_al (_le (_s (_s (_v 3) (_v 4)) (_v 9)) (_v 7)) (_le (_a (_s (_v 4) (_v 3)) (_v 9)) (_v 7)))) (_B 22 (_L (_al (_le (_v 4) (_n 1)) (_al (_le (_n 1) (_v 3)) (_al (_le (_v 9) (_g (_n 1))) (_al (_le (_n 1) (_v 9)) (_al (_le (_n 1) (_v 0)) (_al (_le (_n 1) (_v 1)) (_le (_n 4) (_v 5))))))))) (_L (_al (_le (_n 0) (_v 7)) (_bo (_le (_s (_a (_s (_v 4) (_v 3)) (_v 9)) (_n 2)) (_m 4 (_v 11))) (_le (_m 4 (_v 11)) (_s (_a (_s (_v 4) (_v 3)) (_v 9)) (_n 2)))))))) (_B 25 (_B 24 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 4245 (_v 4))) (_m 6441 (_v 3))) (_m (-3179) (_v 2))) (_m (-130) (_v 9))) (_m (-6426) (_v 10))) (_m 10005 (_v 0))) (_m 2 (_v 1))) (_m 6429 (_v 7))) (_m 1094 (_v 5))) (_n 0))) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_J 16 (_J 22 (_J 18 (_E (_v 8) (-1) (_V 4 0x1040103010a0218) (_V 11 0x4460a1842542850c3c0a106474296820f191a0a3431ac28b020115fe0a0063582980117)) (_V 10 0x111828610950a14629c284191d0a5831ac292820f191a0a34080457f82800117)) (_J 18 (_J 20 (_E (_v 8) (-1) (_V 4 0x1040103010a0219) (_J 12 (_V 11 0x4460a18a6f82850c6b0a0c647429402a90a48629c290191a0a34c91828c32460a200aac2810117) (_J 12 (_J 21 (_V 6 0x1150112010f010c01080101) (_J 21 (_J 19 (_Z 19 21) (_J 19 (_V 11 0x11182860c6b0a0c425429418a70a4c445c28f191a0a34222028908880a1c080457f82800117) (_J 19 (_V 11 0x11182860c6b0a0ca6f829510950a50445c293191a0a34222028908880a1c08049c542800117) (_J 19 (_V 11 0x4460a1831ac28310950a50629c29302a90a48a6f828f191a0a34222028908880a1c0aac2810117) (_V 6 0x1130112010f010c01080101))))) (_J 21 (_Z 16 21) (_J 21 (_J 19 (_V 5 0x11501130112010f0101) (_J 19 (_V 11 0x11182860c6b0a0c425429418a70a4c445c28f191a0a34222028908880a1c080457f82800117) (_J 19 (_Z 19 21) (_J 19 (_V 11 0x4460a1831ac28310950a50629c29302a90a48a6f828f191a0a34222028908880a1c0aac2810117) (_V 6 0x1130112010f010c01080101))))) (_J 21 (_V 3 0x11501120101) (_J 21 (_V 3 0x11501120100) (_V 12 0x4460a5442542940c3c0a40754c28f191a0a3431ac28b08880a242220287020109c20a0063582990117))))))) (_V 11 0x1118286191d0a5030f02901d530a3c646828d08880a3031ac28b020109c20a0063582990117)))) (_E (_v 8) (-1) (_V 4 0x1040103010a0219) (_J 12 (_E (_v 8) 0 (_V 9 0x105010301120110010c010a01080101021a) (_V 12 0x4460a18754c2850cbe0a5030f0290191a0a3431ac28b0c5f0a24317c287020109c20a00635829a0117)) (_J 12 (_V 12 0x4460a1830f0284191d0a50445c28f191a0a34a6c828c0c6b0a2ca6c8288020115fe0a0063582990117) (_V 11 0x11182861d530a1464742940c3c0a40646828d0c5f0a6831ac28b020109c20a0063582990117))))) (_J 20 (_J 12 (_V 11 0x111828627150a140aa4284191d0a5031ac29215fe0a40646828d2f9d0a30be7428802010117) (_J 12 (_J 21 (_V 11 0x111828618a70a1057f8295191d0a5031ac29227150a3c646828d0d760a3035d828802010117) (_J 21 (_V 11 0x111828618a70a5442542940c6b0a48445c28f191a0a34222028908880a1c080457f82800117) (_J 21 (_Z 16 21) (_J 21 (_V 11 0x111828602a90a1057f829510950a5031ac29227150a3c646828d08880a24222028702010117) (_J 21 (_V 11 0x111828618a70a1057f829510950a5031ac29211170a3c646828d08880a24222028702010117) (_J 21 (_J 17 (_Z 17 21) (_V 11 0x1118286021510950a5031ac29211170a64a6f8291191a0a34222028908880a1c9c542800117)) (_V 11 0x629c28404460a5442542940c6b0a48445c28f191a0a34222028908880a1c080457f82800117))))))) (_V 10 0x4460a18629c284191d0a5031ac29211170a3c646828d08880a30080457f82800117))) (_J 12 (_E (_v 8) 0 (_V 9 0x105011201100102010c010a010801010219) (_V 12 0x4460a189c5428516800a50270829215fe0a40646828d02a90a2c0a74289029d0a1c080415482990117)) (_J 12 (_V 11 0x111828618a70a1064742940c6b0a48445c28f191a0a34a6c828c29b20a20080457f82800117) (_V 10 0x4460a189c5428502a90a1064742940c6b0a4857f8290191a0a340a7429902010117)))))) (_J 20 (_J 18 (_E (_v 8) (-1) (_V 4 0x1040103010a0218) (_J 22 (_V 11 0x11182860c3c0a10222029610950a50445c28f191a0a3431ac28b020115fe0a0063582980117) (_J 12 (_V 11 0x111828611170a1431ac283191d0a50629c290191a0a34c91828c32460a20080457f82800117) (_J 12 (_J 21 (_V 6 0x1150112010f010c01080101) (_J 21 (_J 19 (_Z 19 21) (_J 19 (_V 11 0x11182860c6b0a0c425429418a70a4c445c28f191a0a34222028908880a1c080457f82800117) (_J 19 (_V 11 0x11182860c6b0a0ca6f829510950a50445c293191a0a34222028908880a1c08049c542800117) (_J 19 (_V 11 0x4460a1831ac28310950a50629c29302a90a48a6f828f191a0a34222028908880a1c0aac2810117) (_V 6 0x1130112010f010c01080101))))) (_J 21 (_V 12 0x4460a18754c28411170a544254294191a0a3431ac28b08880a242220287020127150a0063582980117) (_J 21 (_J 19 (_V 5 0x11501130112010f0101) (_J 19 (_V 11 0x11182860c6b0a0c425429418a70a4c445c28f191a0a34222028908880a1c080457f82800117) (_J 19 (_Z 19 21) (_J 19 (_V 11 0x4460a1831ac28310950a50629c29302a90a48a6f828f191a0a34222028908880a1c0aac2810117) (_V 6 0x1130112010f010c01080101))))) (_J 21 (_V 3 0x11501120101) (_J 21 (_V 3 0x11501120100) (_V 12 0xc3c0a10111829510950a50445c28f191a0a3431ac28b08880a242220287020115fe0a0063582980117))))))) (_V 11 0x11182860c3c0a10647429411170a3c646828d08880a3031ac28b020115fe0a0063582980117))))) (_J 22 (_V 10 0x111828610950a14629c284191d0a5831ac292820f191a0a34080457f82800117) (_J 12 (_V 11 0x111828611170a1464742940c6b0a48629c290191a0a34c91828c32460a20080457f82800117) (_J 12 (_J 21 (_V 11 0x111828618a70a1057f8295191d0a5031ac29227150a3c646828d0d760a3035d828802010117) (_J 21 (_V 11 0x111828618a70a5442542940c6b0a48445c28f191a0a34222028908880a1c080457f82800117) (_J 21 (_V 11 0x111828629be0a10445c29510950a5031ac292191a0a34222028908880a1c08049c542800117) (_J 21 (_V 11 0x111828602a90a1057f829510950a5031ac29227150a3c646828d08880a24222028702010117) (_J 21 (_V 11 0x111828618a70a1057f829510950a5031ac29211170a3c646828d08880a24222028702010117) (_J 21 (_J 17 (_Z 17 21) (_V 11 0x1118286021510950a5031ac29211170a64a6f8291191a0a34222028908880a1c9c542800117)) (_V 11 0x629c28404460a5442542940c6b0a48445c28f191a0a34222028908880a1c080457f82800117))))))) (_V 10 0x4460a18629c284191d0a5031ac29211170a3c646828d08880a30080457f82800117))))) (_J 18 (_E (_v 8) (-1) (_V 4 0x1040103010a0218) (_J 22 (_V 11 0x111828611170a14317c2960cbe0a5030f0290191a0a3431ac28b020115fe0a0063582980117) (_J 12 (_E (_v 8) 0 (_V 6 0x1030110010c010a0108021a) (_V 12 0x4460a18445c2850cbe0a5030f0290191a0a3431ac28b0c5f0a24317c287020115fe0a00635829a0117)) (_J 12 (_V 12 0x4460a1830f0284191d0a50445c28f191a0a34a6c828c0c6b0a2ca6c8288020115fe0a0063582980117) (_V 11 0x111828611170a1464742940c3c0a40646828d0c5f0a6831ac28b020115fe0a0063582980117))))) (_V 10 0x1118286110b0a1464742940c6b0a48629c2900c0f191a0a34080457f82800117)))) 24 ⟨⟨⟨⟨rr0,⟨rr1,rr2⟩⟩,⟨rr4,⟨rr5,rr6⟩⟩⟩,⟨⟨rr9,⟨rr11,rr12.1⟩⟩,⟨⟨rr12.2,rr13.1⟩,⟨rr13.2,rr17⟩⟩⟩⟩,⟨⟨⟨rr19.1,⟨rr19.2,rr20⟩⟩,⟨⟨rr21,rr22⟩,⟨rr24,rr25⟩⟩⟩,⟨⟨rr26,⟨rr30,rr31⟩⟩,⟨⟨bad,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g := by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:2 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 2 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 2*((k-r+w)/2) ∧ 2*((k-r+w)/2) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*2*(g/16) ∧ 8*2*(g/16) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 2*(((2:ℤ)^l*D)/2) ∧ 2*(((2:ℤ)^l*D)/2) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:g ≤ r := by clear * - gr ii iv vn eu en;omega
  have rr22:2*g ≤ w+r ∨ 2*g-i ≤ r := by clear * - far ii iv vn eu en;omega
  have rr23:5*g ≤ 4*r ∨ 2*g ≤ w+r := by clear * - fd ii iv vn eu en;omega
  have rr24:w ≤ r+i ∨ w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wf ii iv vn eu en;omega
  have rr25:w ≤ 2*r+i := by clear * - wc ii iv vn eu en;omega
  have rr26:g-((2:ℤ)^l*D) ≤ 2*((g-(2:ℤ)^l*D)/2) ∧ 2*((g-(2:ℤ)^l*D)/2) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr27:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr29:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-2 ≤ 2*2*((k-r+w-2)/4) ∧ 2*2*((k-r+w-2)/4) ≤ k-r+w-2 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(4245)*k+(6441)*r+(-3179)*e+(-130)*w+(-6426)*g+(10005)*i+(2)*v+(6429)*((2:ℤ)^l*D)+(1094)*cash ≤ 0 := by clear * - hn;omega
  obtain rr23|rr23 := rr23
  ·linarith only[bad,rr0,rr1,rr11,rr12,rr19,rr23,rr4,rr6,rr7,rr9]
  ·linarith only[bad,rr0,rr1,rr11,rr12,rr19,rr21,rr23,rr4,rr7,rr9]
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:2 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 2 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 2*((k-r+w)/2) ∧ 2*((k-r+w)/2) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*2*(g/16) ∧ 8*2*(g/16) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 2*(((2:ℤ)^l*D)/2) ∧ 2*(((2:ℤ)^l*D)/2) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:k ≤ r-w ∧ r-w ≤ k := by clear * - kn ii iv vn eu en;omega
  have rr22:g-((2:ℤ)^l*D) ≤ r+i := by clear * - lg ii iv vn eu en;omega
  have rr23:v ≤ 0 ∨ 2 ≤ r := by clear * - vr ii iv vn eu en;omega
  have rr24:g-((2:ℤ)^l*D) ≤ 2*((g-(2:ℤ)^l*D)/2) ∧ 2*((g-(2:ℤ)^l*D)/2) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr25:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr26:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-2 ≤ 2*2*((k-r+w-2)/4) ∧ 2*2*((k-r+w-2)/4) ≤ k-r+w-2 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(4245)*k+(6441)*r+(-3179)*e+(-130)*w+(-6426)*g+(10005)*i+(2)*v+(6429)*((2:ℤ)^l*D)+(1094)*cash ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 6 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (v)) (_L (e)))) (_B 4 (_L (r)) (_B 5 (_L (k)) (_L (w))))) (_B 9 (_B 7 (_L (cash)) (_B 8 (_L (((2:ℤ)^l))) (_L ((r-e)/2)))) (_B 10 (_L (g)) (_B 11 (_L (((2:ℤ)^l*D))) (_L ((g-((2:ℤ)^l*D))/2)))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_a (_v 0) (_v 1)) (_n 1))))) (_B 4 (_L (_le (_v 2) (_n 1))) (_B 5 (_L (_le (_n 0) (_v 3))) (_L (_le (_n 0) (_a (_v 4) (_v 0))))))) (_B 9 (_B 7 (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 4)) (_v 5)))) (_B 8 (_L (_le (_n 0) (_v 6))) (_L (_le (_n 2) (_v 7))))) (_B 10 (_L (_le (_v 7) (_n 2))) (_B 11 (_L (_le (_s (_v 3) (_v 2)) (_m 2 (_v 8)))) (_L (_le (_m 2 (_v 8)) (_s (_v 3) (_v 2)))))))) (_B 18 (_B 15 (_B 13 (_L (_le (_m 8 (_v 7)) (_v 9))) (_B 14 (_L (_le (_v 4) (_s (_v 3) (_v 5)))) (_L (_le (_s (_v 3) (_v 5)) (_v 4))))) (_B 16 (_L (_le (_s (_v 9) (_v 10)) (_a (_v 3) (_v 0)))) (_B 17 (_L (_le (_s (_v 9) (_v 10)) (_m 2 (_v 11)))) (_L (_le (_m 2 (_v 11)) (_s (_v 9) (_v 10))))))) (_B 21 (_B 19 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 4245 (_v 4))) (_m 6441 (_v 3))) (_m (-3179) (_v 2))) (_m (-130) (_v 5))) (_m (-6426) (_v 9))) (_m 10005 (_v 0))) (_m 2 (_v 1))) (_m 6429 (_v 10))) (_m 1094 (_v 6))) (_n 0))) (_B 20 (_L _0) (_L _0))) (_B 23 (_B 22 (_L _0) (_L _0)) (_B 24 (_L _0) (_L _0)))))) (_E (_v 8) (-1) (_V 4 0x1040103010a0213) (_E (_v 11) 0 (_V 13 0x111828782060f910a14317c2900cbe0a3c0c3031ac28b1808020a0a04250028018be0a5063582930112) (_E (_v 4) (-1) (_V 8 0x1060111010f010e0402080103150214) (_E (_v 0) 0 (_E (_v 2) 0 (_V 12 0x334828711170a183ed42915b0c0a3c3e4428e090c480844620a04950429719120a587da82940312) (_E (_v 8) 0 (_V 7 0x1030111010f010a021801160214) (_V 12 0x334828711170a1856302834b570a3c3e4428e090c0fb50a2d202111882811f6a0a6025742960312))) (_V 11 0x4460a1dd81831ac283191d0a3c30340c30602007682810c960a583ed42950112))))) 19 ⟨⟨⟨⟨rr0,⟨rr1,rr2⟩⟩,⟨rr4,⟨rr5,rr6⟩⟩⟩,⟨⟨rr7,⟨rr9,rr12.1⟩⟩,⟨rr12.2,⟨rr13.1,rr13.2⟩⟩⟩⟩,⟨⟨⟨rr19,⟨rr21.1,rr21.2⟩⟩,⟨rr22,⟨rr24.1,rr24.2⟩⟩⟩,⟨⟨bad,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have rr0:0 ≤ i := by clear * - ii ii iv vn eu en;omega
  have rr1:0 ≤ v := by clear * - vn ii iv vn eu en;omega
  have rr2:i+v ≤ 1 := by clear * - iv ii iv vn eu en;omega
  have rr3:0 ≤ e := by clear * - en ii iv vn eu en;omega
  have rr4:e ≤ 1 := by clear * - eu ii iv vn eu en;omega
  have rr5:0 ≤ r := by clear * - rn ii iv vn eu en;omega
  have rr6:0 ≤ k+i := by clear * - ki ii iv vn eu en;omega
  have rr7:4*v-3*i ≤ 2*k-w := by clear * - so bn ii iv vn eu en;omega
  have rr8:8*k-4*w-34-31*i ≤ cash := by clear * - floor ii iv vn eu en;omega
  have rr9:0 ≤ cash := by clear * - pos ii iv vn eu en;omega
  have rr10:0 ≤ a := by clear * - an ii iv vn eu en;omega
  have rr11:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D) := by clear * - lo ii iv vn eu en;omega
  have rr12:2 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 2 := by clear * - lh ii iv vn eu en;omega
  have rr13:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er ii iv vn eu en;omega
  have rr14:k-r+w ≤ 2*((k-r+w)/2) ∧ 2*((k-r+w)/2) ≤ k-r+w := by clear * - td ii iv vn eu en;omega
  have rr15:g ≤ 8*2*(g/16) ∧ 8*2*(g/16) ≤ g := by clear * - gd ii iv vn eu en;omega
  have rr16:((2:ℤ)^l*D) ≤ 2*(((2:ℤ)^l*D)/2) ∧ 2*(((2:ℤ)^l*D)/2) ≤ ((2:ℤ)^l*D) := by clear * - ds ii iv vn eu en;omega
  have rr17:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w := by clear * - stp ii iv vn eu en;omega
  have rr18:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w := by clear * - mov ii iv vn eu en;omega
  have rr19:8*((2:ℤ)^l) ≤ g := by clear * - upp ii iv vn eu en;omega
  have rr20:v ≤ e := by clear * - ve ii iv vn eu en;omega
  have rr21:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - wm ii iv vn eu en;omega
  have rr22:w ≤ 2*r+i-4*v := by clear * - wv ii iv vn eu en;omega
  have rr23:5*w ≤ 4*g+4*r-2*e+5*i+2 := by clear * - wp ii iv vn eu en;omega
  have rr24:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a := by clear * - va ii iv vn eu en;omega
  have rr25:g-((2:ℤ)^l*D) ≤ 2*((g-(2:ℤ)^l*D)/2) ∧ 2*((g-(2:ℤ)^l*D)/2) ≤ g-((2:ℤ)^l*D) := by clear * - ds gd ii iv vn eu en;omega
  have rr26:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr27:r+((2:ℤ)^l)-e ≤ 2*((r+(2:ℤ)^l-e)/2) ∧ 2*((r+(2:ℤ)^l-e)/2) ≤ r+((2:ℤ)^l)-e := by clear * - er hh75 ii iv vn eu en;omega
  have rr28:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-2 ≤ 2*2*((k-r+w-2)/4) ∧ 2*2*((k-r+w-2)/4) ≤ k-r+w-2 := by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have bad:1+(4245)*k+(6441)*r+(-3179)*e+(-130)*w+(-6426)*g+(10005)*i+(2)*v+(6429)*((2:ℤ)^l*D)+(1094)*cash ≤ 0 := by clear * - hn;omega
  exact _go 120 (_B 7 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (v)) (_L (e)))) (_B 5 (_B 4 (_L (k)) (_L (w))) (_B 6 (_L (cash)) (_L (a))))) (_B 11 (_B 9 (_B 8 (_L (((2:ℤ)^l))) (_L (((2:ℤ)^l*D)))) (_B 10 (_L (r)) (_L ((r-e)/2)))) (_B 13 (_B 12 (_L ((k-r+w)/2)) (_L (g))) (_B 14 (_L (g/16)) (_L ((k-r+w-2)/4)))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_v 1)))) (_B 3 (_L (_le (_a (_v 0) (_v 1)) (_n 1))) (_L (_le (_n 0) (_v 2))))) (_B 6 (_B 5 (_L (_le (_v 2) (_n 1))) (_L (_le (_s (_m 4 (_v 1)) (_m 3 (_v 0))) (_s (_m 2 (_v 3)) (_v 4))))) (_B 7 (_L (_le (_n 0) (_v 5))) (_L (_le (_n 0) (_v 6)))))) (_B 12 (_B 10 (_B 9 (_L (_le (_g (_v 7)) (_v 8))) (_L (_le (_n 2) (_v 7)))) (_B 11 (_L (_le (_v 7) (_n 2))) (_L (_le (_s (_v 9) (_v 2)) (_m 2 (_v 10)))))) (_B 14 (_B 13 (_L (_le (_m 2 (_v 10)) (_s (_v 9) (_v 2)))) (_L (_le (_a (_s (_v 3) (_v 9)) (_v 4)) (_m 2 (_v 11))))) (_B 15 (_L (_le (_m 2 (_v 11)) (_a (_s (_v 3) (_v 9)) (_v 4)))) (_L (_le (_v 12) (_m 16 (_v 13)))))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L (_le (_m 16 (_v 13)) (_v 12))) (_L (_le (_m 8 (_v 7)) (_v 12)))) (_B 19 (_L (_le (_v 4) (_s (_a (_m 2 (_v 12)) (_v 6)) (_v 9)))) (_L (_le (_s (_a (_m 2 (_v 12)) (_v 6)) (_v 9)) (_v 4))))) (_B 22 (_B 21 (_L (_le (_v 4) (_s (_a (_m 2 (_v 9)) (_v 0)) (_m 4 (_v 1))))) (_L (_le (_m 5 (_v 4)) (_a (_a (_s (_a (_m 4 (_v 12)) (_m 4 (_v 9))) (_m 2 (_v 2))) (_m 5 (_v 0))) (_n 2))))) (_B 23 (_L (_al (_le (_n 0) (_v 8)) (_bo (_le (_s (_a (_s (_v 3) (_v 9)) (_v 4)) (_n 2)) (_m 4 (_v 14))) (_le (_m 4 (_v 14)) (_s (_a (_s (_v 3) (_v 9)) (_v 4)) (_n 2)))))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 4245 (_v 3))) (_m 6441 (_v 9))) (_m (-3179) (_v 2))) (_m (-130) (_v 4))) (_m (-6426) (_v 12))) (_m 10005 (_v 0))) (_m 2 (_v 1))) (_m 6429 (_v 8))) (_m 1094 (_v 5))) (_n 0)))))) (_B 28 (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_L _0)))))) (_J 22 (_V 12 0x133b0286953d0a16681028401c40a0e588b042950139de0e4c93902910127200e2404e7783870255180e0547f82801217) (_E (_v 11) 10 (_E (_v 14) 4 (_E (_v 2) 0 (_V 13 0x155e0a18eb5428522c10a596c3029338960a44051c7c3897d910a216c30287eb5e0a044ba82803e170a6e2c1029a0517) (_E (_v 10) 5 (_V 12 0x10505040216031303020611050b3009030707010a1c081a) (_V 14 0x33482861da40a1423d828409890a58969c2931c4b0a312d5c28a4b570a20969c28776960a04714c28038960a70989029a0317))) (_V 4 0x118010d041a0219)) (_E (_v 0) 0 (_E (_v 10) 5 (_E (_v 2) 0 (_V 10 0x11401130211030b100901070401031c061b011a) (_E (_v 10) 4 (_V 9 0x704011505130611090b30090507121d051a) (_E (_v 3) 11 (_E (_v 13) 1 (_V 10 0x115040f050e010c401f051e021d031c051a0a19) (_V 11 0x105010401130210010b01070401201f021e021b031a)) (_E (_v 13) 1 (_V 13 0x4460a186854660828f18c10a30647428a191d0a2008049a4c2800198200e7c425429e31820a74322829c0117) (_V 9 0x704011505130610090b0507601f121b051a))))) (_E (_v 13) 1 (_V 14 0x334828611170a14d72c2834b4e0a3c3e4428e5b0c0a312d5c28a4b570a21118828141fa0a0012d38039cb6180a6c7c882990317) (_V 13 0x4cec0a1a54f42859a040a108b042950139de0e4c939029001c40a0e280710283880139de0e1c09546038151fe0a0009390039c1217))) (_E (_v 13) 1 (_V 14 0x334828625410a10eb5429407900a4cf0b828f31bf0a392d5c28a4b570a201e40287eb5a0a040f0b8039b3a6a0a698df82990317) (_V 13 0x19a40a18c6fc2854a820a108b0429451740a4c313029096ae0a2a5ab828851740a1c054830381c4c00a6cca0029a0617))))) 24 ⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr2,rr3⟩⟩,⟨⟨rr4,rr7⟩,⟨rr9,rr10⟩⟩⟩,⟨⟨⟨rr11,rr12.1⟩,⟨rr12.2,rr13.1⟩⟩,⟨⟨rr13.2,rr14.1⟩,⟨rr14.2,rr15.1⟩⟩⟩⟩,⟨⟨⟨⟨rr15.2,rr19⟩,⟨rr21.1,rr21.2⟩⟩,⟨⟨rr22,rr23⟩,⟨rr28,bad⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.T60

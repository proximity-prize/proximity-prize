import ProximityPrize.SubmissionBinaryLower.TMoveAt69
set_option Elab.async false
set_option linter.all false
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
  obtain rr26|rr26 := rr26
  ·obtain rr24|rr24 := rr24
   ·obtain rr21|rr21 := rr21
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·linarith only[bad,hh3,rr0,rr13,rr19,rr20,rr24,rr26,rr5,rr7]
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·linarith only[bad,hh3,rr0,rr13,rr19,rr20,rr24,rr26,rr5,rr7]
   ·obtain rr30|rr30 := rr30
    ·obtain rr22|rr22 := rr22
     ·linarith only[bad,rr0,rr19,rr22,rr24,rr26,rr30,rr5,rr7]
     ·linarith only[bad,rr0,rr19,rr2,rr22,rr24,rr26,rr30,rr7]
    ·obtain rr17|rr17|rr17 := rr17
     ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr24,rr26,rr5,rr7]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr22,rr24,rr26,rr5]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr22,rr24,rr26]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr0,rr17,rr19,rr22,rr24,rr26,rr5,rr7]
      ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr24,rr26,rr7]
  ·obtain rr21|rr21 := rr21
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr30|rr30 := rr30
      ·linarith only[bad,hh3,rr0,rr13,rr19,rr21,rr24,rr26,rr30,rr7]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain hh6|hh6 := lt_or_ge e (1:ℤ)
        ·linarith only[bad,hh6,rr12,rr17,rr19,rr21,rr24,rr26,rr6,rr7]
        ·obtain hh7|hh7 := lt_or_ge ((r-e)/2) (2:ℤ)
         ·linarith only[hh7,rr1,rr12,rr13,rr17,rr21,rr24,rr4,rr6]
         ·linarith only[bad,hh6,hh7,rr0,rr11,rr12,rr13,rr19,rr21,rr24,rr7]
       ·linarith only[bad,hh3,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr5]
       ·linarith only[bad,hh3,rr0,rr13,rr17,rr19,rr21,rr24,rr26,rr7]
    ·obtain rr30|rr30 := rr30
     ·linarith only[bad,rr0,rr19,rr21,rr24,rr26,rr30,rr5,rr7]
     ·obtain rr17|rr17|rr17 := rr17
      ·obtain hh5|hh5 := lt_or_ge i (1:ℤ)
       ·linarith only[bad,hh5,rr12,rr17,rr19,rr21,rr24,rr26,rr6,rr7]
       ·linarith only[bad,hh5,rr12,rr17,rr19,rr2,rr21,rr24,rr26,rr6]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr20,rr24,rr26,rr5]
      ·linarith only[bad,rr17,rr19,rr21,rr24,rr26,rr5,rr6,rr7]
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr30|rr30 := rr30
      ·linarith only[bad,hh3,rr0,rr13,rr19,rr21,rr24,rr30,rr5,rr7]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain hh6|hh6 := lt_or_ge ((r-e)/2) (2:ℤ)
        ·linarith only[hh6,rr12,rr13,rr17,rr21,rr4]
        ·linarith only[bad,hh6,rr0,rr11,rr12,rr13,rr19,rr21,rr24,rr26,rr7]
       ·linarith only[bad,hh3,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr5]
       ·linarith only[bad,hh3,rr0,rr13,rr17,rr19,rr21,rr24,rr26,rr7]
    ·obtain rr22|rr22 := rr22
     ·linarith only[bad,rr0,rr19,rr21,rr22,rr24,rr26,rr5,rr7]
     ·obtain rr30|rr30 := rr30
      ·linarith only[bad,rr0,rr19,rr2,rr21,rr22,rr24,rr30,rr7]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain rr23|rr23|rr23 := rr23
        ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr23,rr24,rr26,rr7]
        ·linarith only[bad,rr12,rr17,rr19,rr21,rr23,rr24,rr26,rr6,rr7]
        ·obtain hh7|hh7 := lt_or_ge v (1:ℤ)
         ·linarith only[bad,hh7,rr0,rr12,rr17,rr19,rr22,rr23,rr24,rr26]
         ·obtain hh8|hh8 := lt_or_ge ((r-e)/2) (3:ℤ)
          ·linarith only[hh8,rr12,rr13,rr17,rr23,rr24]
          ·linarith only[bad,hh8,rr0,rr11,rr12,rr13,rr19,rr2,rr23,rr3,rr7]
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr22,rr24,rr26]
       ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr24,rr26,rr7]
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
  obtain hh0|hh0 := lt_or_ge ((r-e)/2) (0:ℤ)
  ·linarith only[hh0,rr13,rr4,rr5]
  ·obtain rr23|rr23 := rr23
   ·obtain hh2|hh2 := lt_or_ge e (1:ℤ)
    ·linarith only[bad,hh2,rr0,rr12,rr19,rr21,rr22,rr23,rr5,rr7]
    ·obtain hh3|hh3 := lt_or_ge k (0:ℤ)
     ·linarith only[hh0,hh2,hh3,rr1,rr13,rr2,rr21,rr7]
     ·obtain hh4|hh4 := lt_or_ge i (1:ℤ)
      ·obtain hh5|hh5 := lt_or_ge k (1:ℤ)
       ·linarith only[hh0,hh2,hh4,hh5,rr1,rr13,rr21,rr7]
       ·obtain hh6|hh6 := lt_or_ge ((r-e)/2) (1:ℤ)
        ·linarith only[bad,hh5,hh6,rr0,rr12,rr13,rr19,rr21,rr22,rr23,rr4]
        ·obtain hh7|hh7 := lt_or_ge ((g-(2:ℤ)^l*D)/4) (1:ℤ)
         ·linarith only[bad,hh2,hh5,hh6,hh7,rr0,rr12,rr13,rr19,rr23,rr24,rr7]
         ·linarith only[bad,hh7,rr0,rr12,rr19,rr21,rr22,rr23,rr24,rr4,rr7]
      ·linarith only[bad,hh3,hh4,rr12,rr19,rr21,rr22,rr23,rr4,rr7]
   ·obtain hh2|hh2 := lt_or_ge i (1:ℤ)
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (1:ℤ)
     ·linarith only[hh3,rr13,rr23,rr4]
     ·obtain hh4|hh4 := lt_or_ge v (1:ℤ)
      ·obtain hh5|hh5 := lt_or_ge e (1:ℤ)
       ·linarith only[bad,hh4,hh5,rr0,rr12,rr19,rr21,rr22,rr23,rr7]
       ·obtain hh6|hh6 := lt_or_ge ((g-(2:ℤ)^l*D)/4) (1:ℤ)
        ·linarith only[bad,hh3,hh4,hh5,hh6,rr0,rr12,rr13,rr19,rr21,rr24,rr7]
        ·linarith only[bad,hh4,hh6,rr0,rr12,rr19,rr21,rr22,rr24,rr4,rr7]
      ·obtain hh5|hh5 := lt_or_ge k (3:ℤ)
       ·linarith only[hh2,hh3,hh4,hh5,rr13,rr20,rr21,rr7]
       ·obtain hh6|hh6 := lt_or_ge ((g-(2:ℤ)^l*D)/4) (1:ℤ)
        ·linarith only[bad,hh3,hh5,hh6,rr0,rr12,rr13,rr19,rr2,rr20,rr21,rr24]
        ·obtain hh7|hh7 := lt_or_ge ((r-e)/2) (2:ℤ)
         ·linarith only[hh2,hh6,hh7,rr13,rr22,rr24,rr4]
         ·obtain hh8|hh8 := lt_or_ge ((g-(2:ℤ)^l*D)/4) (2:ℤ)
          ·linarith only[bad,hh7,hh8,rr0,rr12,rr13,rr19,rr2,rr20,rr21,rr24,rr7]
          ·obtain hh9|hh9 := lt_or_ge ((r-e)/2) (4:ℤ)
           ·linarith only[hh2,hh8,hh9,rr13,rr22,rr24,rr4]
           ·obtain hh10|hh10 := lt_or_ge k (5:ℤ)
            ·linarith only[hh10,hh2,hh4,hh9,rr13,rr20,rr21,rr7]
            ·linarith only[bad,hh10,rr0,rr12,rr19,rr2,rr21,rr22,rr4,rr7]
    ·linarith only[bad,hh2,rr12,rr19,rr2,rr21,rr22,rr23,rr4,rr7]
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
  obtain rr28|rr28 := rr28
  ·linarith only[bad,rr0,rr10,rr12,rr19,rr20,rr21,rr22,rr28,rr4,rr7]
  ·obtain hh1|hh1 := lt_or_ge ((k-r+w)/4) (11:ℤ)
   ·obtain hh2|hh2 := lt_or_ge ((k-r+w-4)/8) (5:ℤ)
    ·obtain hh3|hh3 := lt_or_ge i (1:ℤ)
     ·obtain hh4|hh4 := lt_or_ge e (1:ℤ)
      ·linarith only[bad,hh2,hh4,rr0,rr10,rr11,rr12,rr19,rr20,rr21,rr28,rr7]
      ·obtain hh5|hh5 := lt_or_ge ((r-e)/2) (12:ℤ)
       ·linarith only[hh2,hh3,hh5,rr1,rr10,rr12,rr13,rr19,rr21,rr28,rr4,rr7]
       ·obtain rr24|rr24 := rr24
        ·obtain hh7|hh7 := lt_or_ge (g/32) (2:ℤ)
         ·linarith only[bad,hh4,hh5,hh7,rr0,rr10,rr11,rr12,rr13,rr15,rr21,rr24,rr7]
         ·linarith only[bad,hh2,hh7,rr0,rr10,rr11,rr12,rr15,rr21,rr24,rr28,rr4,rr7]
        ·obtain hh7|hh7 := lt_or_ge v (1:ℤ)
         ·linarith only[bad,hh2,hh5,hh7,rr0,rr11,rr12,rr13,rr21,rr24,rr28,rr4,rr7]
         ·obtain hh8|hh8 := lt_or_ge ((r-e)/2) (13:ℤ)
          ·linarith only[hh2,hh3,hh7,hh8,rr12,rr13,rr19,rr21,rr24,rr28,rr4,rr7]
          ·linarith only[bad,hh2,hh8,rr0,rr11,rr12,rr13,rr20,rr21,rr24,rr28,rr4,rr7]
     ·linarith only[bad,hh2,hh3,rr10,rr11,rr12,rr19,rr2,rr21,rr28,rr4,rr7]
    ·linarith only[hh1,hh2,rr14,rr28]
   ·obtain hh2|hh2 := lt_or_ge i (1:ℤ)
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (11:ℤ)
     ·linarith only[hh2,hh3,rr10,rr12,rr13,rr19,rr21,rr23,rr4]
     ·obtain hh4|hh4 := lt_or_ge k (23:ℤ)
      ·obtain hh5|hh5 := lt_or_ge (g/32) (2:ℤ)
       ·linarith only[hh1,hh2,hh3,hh4,hh5,rr13,rr14,rr15,rr23,rr3]
       ·linarith only[hh1,hh2,hh4,hh5,rr1,rr10,rr14,rr15,rr21,rr7]
      ·obtain rr24|rr24 := rr24
       ·obtain hh6|hh6 := lt_or_ge (g/32) (2:ℤ)
        ·linarith only[bad,hh3,hh4,hh6,rr0,rr11,rr12,rr13,rr15,rr20,rr23,rr24]
        ·obtain hh7|hh7 := lt_or_ge e (1:ℤ)
         ·linarith only[bad,hh6,hh7,rr0,rr10,rr11,rr12,rr15,rr21,rr22,rr24,rr7]
         ·obtain hh8|hh8 := lt_or_ge ((k-r+w)/4) (22:ℤ)
          ·linarith only[bad,hh6,hh8,rr0,rr10,rr11,rr12,rr14,rr15,rr21,rr24,rr4,rr7]
          ·obtain hh9|hh9 := lt_or_ge (g/32) (3:ℤ)
           ·linarith only[bad,hh8,hh9,rr0,rr10,rr11,rr12,rr14,rr15,rr21,rr22,rr23,rr4]
           ·linarith only[bad,hh9,rr0,rr10,rr11,rr12,rr15,rr21,rr22,rr24,rr4,rr7]
       ·obtain hh6|hh6 := lt_or_ge v (1:ℤ)
        ·obtain hh7|hh7 := lt_or_ge (g/32) (2:ℤ)
         ·linarith only[bad,hh3,hh4,hh6,hh7,rr0,rr11,rr12,rr13,rr15,rr20,rr21,rr24]
         ·linarith only[bad,hh6,hh7,rr0,rr11,rr12,rr15,rr21,rr23,rr24,rr4,rr7]
        ·obtain hh7|hh7 := lt_or_ge (g/32) (2:ℤ)
         ·linarith only[bad,hh1,hh6,hh7,rr0,rr11,rr12,rr14,rr15,rr21,rr22,rr24,rr4]
         ·linarith only[bad,hh7,rr0,rr11,rr12,rr15,rr2,rr21,rr22,rr24,rr4,rr7]
    ·obtain hh3|hh3 := lt_or_ge (g/32) (2:ℤ)
     ·linarith only[bad,hh1,hh2,hh3,rr1,rr11,rr12,rr14,rr15,rr22,rr23,rr4]
     ·linarith only[bad,hh2,hh3,rr10,rr11,rr12,rr15,rr2,rr21,rr22,rr4,rr7]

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
  obtain rr30|rr30 := rr30
  ·obtain rr21|rr21 := rr21
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr17|rr17|rr17 := rr17
      ·linarith only[bad,rr12,rr17,rr19,rr21,rr24,rr30,rr4,rr6,rr7]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr24,rr30,rr4,rr5]
      ·obtain hh5|hh5 := lt_or_ge e (1:ℤ)
       ·linarith only[bad,hh5,rr17,rr19,rr21,rr24,rr30,rr5,rr7]
       ·obtain hh6|hh6 := lt_or_ge k (1:ℤ)
        ·linarith only[hh3,hh5,hh6,rr1,rr13,rr17,rr24,rr7]
        ·linarith only[bad,hh3,hh6,rr0,rr13,rr17,rr19,rr24,rr30,rr4]
    ·obtain rr22|rr22 := rr22
     ·linarith only[bad,rr0,rr19,rr21,rr22,rr24,rr30,rr5,rr7]
     ·linarith only[bad,rr0,rr19,rr2,rr21,rr22,rr24,rr30,rr7]
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr17|rr17|rr17 := rr17
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr24,rr30,rr4,rr7]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr24,rr30,rr4,rr5]
      ·obtain hh5|hh5 := lt_or_ge e (1:ℤ)
       ·linarith only[bad,hh5,rr0,rr19,rr21,rr24,rr30,rr5,rr7]
       ·obtain hh6|hh6 := lt_or_ge k (1:ℤ)
        ·linarith only[hh3,hh5,hh6,rr1,rr13,rr17,rr24,rr7]
        ·linarith only[bad,hh3,hh6,rr0,rr13,rr17,rr19,rr24,rr30,rr4]
    ·obtain rr22|rr22 := rr22
     ·linarith only[bad,rr0,rr19,rr21,rr22,rr24,rr30,rr5,rr7]
     ·obtain rr17|rr17|rr17 := rr17
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr21,rr24,rr30,rr7]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr20,rr22,rr24,rr30]
      ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr24,rr30,rr7]
  ·obtain rr21|rr21 := rr21
   ·obtain rr26|rr26 := rr26
    ·obtain rr24|rr24 := rr24
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (0:ℤ)
      ·linarith only[hh4,rr13,rr4,rr5]
      ·obtain rr17|rr17|rr17 := rr17
       ·linarith only[bad,rr12,rr17,rr19,rr21,rr24,rr26,rr4,rr6,rr7]
       ·obtain rr25|rr25|rr25|rr25|rr25 := rr25
        ·linarith only[bad,hh4,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr25,rr26]
        ·obtain hh7|hh7 := lt_or_ge ((r-e)/2) (1:ℤ)
         ·linarith only[hh7,rr13,rr25,rr4]
         ·linarith only[bad,hh7,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr4]
        ·linarith only[bad,hh4,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr25,rr26]
        ·obtain hh7|hh7 := lt_or_ge ((r-e)/2) (1:ℤ)
         ·linarith only[hh7,rr1,rr13,rr20,rr24,rr25,rr4]
         ·linarith only[bad,hh7,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr4]
        ·linarith only[rr1,rr12,rr17,rr20,rr24,rr25]
       ·obtain hh6|hh6 := lt_or_ge e (1:ℤ)
        ·linarith only[bad,hh6,rr17,rr19,rr21,rr24,rr26,rr5,rr7]
        ·obtain hh7|hh7 := lt_or_ge k (1:ℤ)
         ·linarith only[hh4,hh6,hh7,rr1,rr13,rr17,rr24,rr7]
         ·linarith only[bad,hh4,hh7,rr0,rr13,rr17,rr19,rr24,rr26,rr4]
     ·obtain rr17|rr17|rr17 := rr17
      ·linarith only[bad,rr12,rr17,rr19,rr2,rr21,rr24,rr26,rr6,rr7]
      ·obtain rr22|rr22 := rr22
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr22,rr24,rr26,rr5]
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr22,rr24,rr26]
      ·obtain rr22|rr22 := rr22
       ·linarith only[bad,rr0,rr19,rr20,rr22,rr24,rr26,rr5,rr7]
       ·linarith only[bad,rr17,rr19,rr2,rr21,rr22,rr24,rr26,rr7]
    ·obtain rr24|rr24 := rr24
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (0:ℤ)
      ·linarith only[hh4,rr13,rr4,rr5]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain hh6|hh6 := lt_or_ge e (1:ℤ)
        ·linarith only[bad,hh6,rr12,rr17,rr19,rr21,rr24,rr26,rr6,rr7]
        ·obtain hh7|hh7 := lt_or_ge ((r-e)/2) (16:ℤ)
         ·linarith only[hh7,rr1,rr12,rr13,rr17,rr21,rr24,rr4,rr6]
         ·obtain rr18|rr18|rr18|rr18|rr18 := rr18
          ·linarith only[bad,hh7,rr12,rr13,rr17,rr18,rr19,rr21,rr24,rr4,rr7]
          ·linarith only[bad,rr11,rr12,rr18,rr19,rr21,rr24,rr4,rr6,rr7]
          ·linarith only[rr12,rr17,rr18]
          ·linarith only[rr12,rr17,rr18]
          ·obtain hh9|hh9 := lt_or_ge k (1:ℤ)
           ·linarith only[hh6,hh7,hh9,rr1,rr12,rr13,rr18,rr24,rr7]
           ·linarith only[bad,hh7,hh9,rr0,rr13,rr19,rr21,rr24,rr26,rr4]
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr21,rr24,rr26,rr4]
       ·obtain hh6|hh6 := lt_or_ge e (1:ℤ)
        ·linarith only[bad,hh6,rr17,rr19,rr21,rr24,rr26,rr5,rr7]
        ·obtain hh7|hh7 := lt_or_ge k (1:ℤ)
         ·linarith only[hh4,hh6,hh7,rr1,rr13,rr17,rr24,rr7]
         ·linarith only[bad,hh4,hh7,rr0,rr13,rr19,rr21,rr24,rr26,rr4]
     ·obtain rr17|rr17|rr17 := rr17
      ·obtain hh5|hh5 := lt_or_ge i (1:ℤ)
       ·linarith only[bad,hh5,rr12,rr17,rr19,rr21,rr24,rr26,rr6,rr7]
       ·linarith only[bad,hh5,rr12,rr17,rr19,rr2,rr21,rr24,rr26,rr6]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr20,rr24,rr26,rr5]
      ·obtain rr22|rr22 := rr22
       ·linarith only[bad,rr17,rr19,rr21,rr22,rr24,rr26,rr5,rr7]
       ·linarith only[bad,rr17,rr19,rr2,rr21,rr22,rr24,rr26,rr7]
   ·obtain rr26|rr26 := rr26
    ·obtain rr24|rr24 := rr24
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (0:ℤ)
      ·linarith only[hh4,rr13,rr4,rr5]
      ·obtain rr17|rr17|rr17 := rr17
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr24,rr26,rr4,rr7]
       ·obtain rr25|rr25|rr25|rr25|rr25 := rr25
        ·linarith only[bad,hh4,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr25,rr26]
        ·obtain hh7|hh7 := lt_or_ge ((r-e)/2) (1:ℤ)
         ·linarith only[hh7,rr13,rr25,rr4]
         ·linarith only[bad,hh7,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr4]
        ·linarith only[bad,hh4,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr25,rr26]
        ·obtain hh7|hh7 := lt_or_ge ((r-e)/2) (1:ℤ)
         ·linarith only[hh7,rr1,rr13,rr20,rr24,rr25,rr4]
         ·linarith only[bad,hh7,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr4]
        ·linarith only[rr1,rr12,rr17,rr20,rr24,rr25]
       ·obtain hh6|hh6 := lt_or_ge e (1:ℤ)
        ·linarith only[bad,hh6,rr0,rr17,rr19,rr24,rr26,rr5,rr7]
        ·obtain hh7|hh7 := lt_or_ge k (1:ℤ)
         ·linarith only[hh4,hh6,hh7,rr1,rr13,rr17,rr24,rr7]
         ·linarith only[bad,hh4,hh7,rr0,rr13,rr17,rr19,rr24,rr26,rr4]
     ·obtain rr17|rr17|rr17 := rr17
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr21,rr24,rr26,rr7]
      ·obtain rr22|rr22 := rr22
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr22,rr24,rr26,rr5]
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr22,rr24,rr26]
      ·obtain rr22|rr22 := rr22
       ·linarith only[bad,rr0,rr19,rr20,rr22,rr24,rr26,rr5,rr7]
       ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr24,rr26,rr7]
    ·obtain rr24|rr24 := rr24
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (0:ℤ)
      ·linarith only[hh4,rr13,rr4,rr5]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain hh6|hh6 := lt_or_ge e (1:ℤ)
        ·linarith only[bad,hh6,rr0,rr12,rr17,rr19,rr21,rr24,rr26,rr7]
        ·obtain hh7|hh7 := lt_or_ge ((r-e)/2) (16:ℤ)
         ·linarith only[hh7,rr12,rr13,rr17,rr21,rr4]
         ·obtain rr18|rr18|rr18|rr18|rr18 := rr18
          ·linarith only[bad,hh7,rr0,rr13,rr18,rr19,rr21,rr24,rr4,rr7]
          ·linarith only[bad,rr0,rr11,rr12,rr18,rr19,rr21,rr24,rr4,rr7]
          ·linarith only[rr12,rr17,rr18]
          ·linarith only[rr12,rr17,rr18]
          ·obtain hh9|hh9 := lt_or_ge k (1:ℤ)
           ·linarith only[hh6,hh7,hh9,rr1,rr12,rr13,rr18,rr24,rr7]
           ·linarith only[bad,hh7,hh9,rr0,rr11,rr12,rr13,rr19,rr24,rr26,rr4]
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr24,rr26,rr4,rr5]
       ·obtain hh6|hh6 := lt_or_ge e (1:ℤ)
        ·linarith only[bad,hh6,rr0,rr19,rr21,rr24,rr26,rr5,rr7]
        ·obtain hh7|hh7 := lt_or_ge k (1:ℤ)
         ·linarith only[hh4,hh6,hh7,rr1,rr13,rr17,rr24,rr7]
         ·linarith only[bad,hh4,hh7,rr0,rr13,rr17,rr19,rr24,rr26,rr4]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr0,rr19,rr21,rr22,rr24,rr26,rr5,rr7]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain hh6|hh6 := lt_or_ge i (1:ℤ)
        ·obtain rr23|rr23|rr23 := rr23
         ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr23,rr24,rr26,rr7]
         ·linarith only[bad,hh6,rr12,rr17,rr19,rr21,rr23,rr24,rr26,rr7]
         ·obtain hh8|hh8 := lt_or_ge v (1:ℤ)
          ·linarith only[bad,hh8,rr0,rr12,rr17,rr19,rr22,rr23,rr24,rr26]
          ·obtain hh9|hh9 := lt_or_ge ((r-e)/2) (17:ℤ)
           ·linarith only[hh9,rr12,rr13,rr17,rr23,rr24]
           ·obtain rr18|rr18|rr18|rr18|rr18 := rr18
            ·linarith only[bad,hh9,rr0,rr13,rr18,rr19,rr2,rr23,rr24,rr7]
            ·linarith only[bad,rr0,rr11,rr12,rr18,rr19,rr2,rr23,rr24,rr7]
            ·linarith only[rr12,rr17,rr18]
            ·linarith only[rr12,rr17,rr18]
            ·linarith only[bad,hh9,rr0,rr11,rr12,rr13,rr18,rr19,rr2,rr24,rr7]
        ·linarith only[bad,hh6,rr12,rr17,rr19,rr2,rr21,rr22,rr24,rr26]
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr20,rr22,rr24,rr26]
       ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr24,rr26,rr7]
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
  obtain rr23|rr23 := rr23
  ·linarith only[bad,rr0,rr12,rr19,rr20,rr21,rr22,rr23,rr5,rr7]
  ·obtain hh1|hh1 := lt_or_ge i (1:ℤ)
   ·obtain hh2|hh2 := lt_or_ge v (1:ℤ)
    ·linarith only[bad,hh2,rr0,rr12,rr19,rr20,rr21,rr22,rr23,rr7]
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (1:ℤ)
     ·linarith only[hh3,rr13,rr23,rr4]
     ·obtain hh4|hh4 := lt_or_ge k (3:ℤ)
      ·linarith only[hh1,hh2,hh3,hh4,rr13,rr20,rr21,rr7]
      ·obtain hh5|hh5 := lt_or_ge ((g-(2:ℤ)^l*D)/32) (1:ℤ)
       ·linarith only[bad,hh3,hh4,hh5,rr0,rr12,rr13,rr19,rr2,rr20,rr21,rr24]
       ·linarith only[bad,hh5,rr0,rr12,rr19,rr20,rr21,rr22,rr24,rr4,rr7]
   ·linarith only[bad,hh1,rr12,rr19,rr2,rr20,rr21,rr22,rr23,rr7]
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
  obtain rr28|rr28 := rr28
  ·linarith only[bad,rr0,rr10,rr12,rr19,rr2,rr20,rr21,rr22,rr28,rr7]
  ·obtain hh1|hh1 := lt_or_ge ((k-r+w)/32) (11:ℤ)
   ·obtain hh2|hh2 := lt_or_ge ((k-r+w-32)/64) (5:ℤ)
    ·linarith only[bad,hh2,rr0,rr10,rr11,rr12,rr19,rr2,rr20,rr21,rr28,rr7]
    ·linarith only[hh1,hh2,rr14,rr28]
   ·obtain hh2|hh2 := lt_or_ge ((r-e)/2) (86:ℤ)
    ·obtain hh3|hh3 := lt_or_ge i (1:ℤ)
     ·obtain hh4|hh4 := lt_or_ge e (1:ℤ)
      ·linarith only[hh2,hh3,hh4,rr1,rr10,rr12,rr13,rr19,rr21,rr22]
      ·obtain hh5|hh5 := lt_or_ge ((r-e)/2) (85:ℤ)
       ·linarith only[hh3,hh5,rr10,rr12,rr13,rr19,rr21,rr23,rr4]
       ·obtain hh6|hh6 := lt_or_ge k (182:ℤ)
        ·obtain hh7|hh7 := lt_or_ge (g/256) (2:ℤ)
         ·linarith only[hh1,hh3,hh4,hh5,hh6,hh7,rr13,rr14,rr15,rr23]
         ·linarith only[hh2,hh3,hh7,rr10,rr13,rr15,rr21,rr23,rr4]
        ·obtain rr24|rr24 := rr24
         ·obtain hh8|hh8 := lt_or_ge (g/256) (2:ℤ)
          ·linarith only[bad,hh4,hh5,hh6,hh8,rr0,rr11,rr12,rr13,rr15,rr23,rr24]
          ·linarith only[hh2,hh3,hh8,rr10,rr13,rr15,rr21,rr23,rr4]
         ·linarith only[hh2,hh3,rr12,rr13,rr19,rr21,rr23,rr24,rr4]
     ·obtain hh4|hh4 := lt_or_ge e (1:ℤ)
      ·linarith only[hh2,hh4,rr1,rr10,rr12,rr13,rr19,rr2,rr21,rr22]
      ·obtain hh5|hh5 := lt_or_ge (g/256) (2:ℤ)
       ·linarith only[bad,hh1,hh2,hh3,hh4,hh5,rr1,rr11,rr12,rr13,rr14,rr15,rr22]
       ·linarith only[hh2,hh5,rr1,rr10,rr13,rr15,rr2,rr21,rr23,rr4]
    ·obtain rr24|rr24 := rr24
     ·obtain hh4|hh4 := lt_or_ge i (1:ℤ)
      ·obtain hh5|hh5 := lt_or_ge k (182:ℤ)
       ·obtain hh6|hh6 := lt_or_ge (g/256) (2:ℤ)
        ·linarith only[hh1,hh2,hh4,hh5,hh6,rr13,rr14,rr15,rr23,rr3]
        ·linarith only[bad,hh4,hh5,hh6,rr1,rr10,rr11,rr12,rr15,rr21,rr3,rr7]
       ·obtain hh6|hh6 := lt_or_ge (g/256) (2:ℤ)
        ·linarith only[bad,hh2,hh5,hh6,rr0,rr11,rr12,rr13,rr15,rr20,rr23,rr24]
        ·linarith only[bad,hh6,rr0,rr10,rr11,rr12,rr15,rr20,rr21,rr22,rr24,rr7]
      ·obtain hh5|hh5 := lt_or_ge (g/256) (2:ℤ)
       ·linarith only[bad,hh1,hh2,hh4,hh5,rr11,rr12,rr13,rr14,rr15,rr20,rr23,rr24]
       ·linarith only[bad,hh4,hh5,rr10,rr11,rr12,rr15,rr20,rr21,rr22,rr24,rr7]
     ·obtain hh4|hh4 := lt_or_ge (g/256) (2:ℤ)
      ·linarith only[bad,hh1,hh2,hh4,rr0,rr11,rr12,rr13,rr14,rr15,rr20,rr21,rr24,rr3]
      ·linarith only[bad,hh4,rr0,rr11,rr12,rr15,rr2,rr20,rr21,rr22,rr24,rr7]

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
  obtain rr30|rr30 := rr30
  ·obtain rr17|rr17|rr17 := rr17
   ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr30,rr4,rr5,rr6]
   ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr20,rr30,rr4,rr5]
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain hh4|hh4 := lt_or_ge e (1:ℤ)
      ·linarith only[bad,hh4,rr0,rr17,rr19,rr24,rr30,rr5,rr7]
      ·obtain hh5|hh5 := lt_or_ge k (1:ℤ)
       ·linarith only[hh3,hh4,hh5,rr1,rr13,rr17,rr24,rr7]
       ·linarith only[bad,hh3,hh5,rr0,rr13,rr17,rr19,rr24,rr30,rr4]
    ·obtain rr22|rr22 := rr22
     ·linarith only[bad,rr0,rr17,rr19,rr22,rr24,rr30,rr5,rr7]
     ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr24,rr30,rr7]
  ·obtain rr21|rr21 := rr21
   ·obtain rr26|rr26 := rr26
    ·obtain rr24|rr24 := rr24
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (0:ℤ)
      ·linarith only[hh4,rr13,rr4,rr5]
      ·obtain rr17|rr17|rr17 := rr17
       ·linarith only[bad,rr12,rr17,rr19,rr21,rr24,rr26,rr4,rr6,rr7]
       ·obtain rr25|rr25|rr25|rr25|rr25 := rr25
        ·linarith only[bad,hh4,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr25,rr26]
        ·obtain hh7|hh7 := lt_or_ge ((r-e)/2) (1:ℤ)
         ·linarith only[hh7,rr13,rr25,rr4]
         ·linarith only[bad,hh7,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr4]
        ·linarith only[bad,hh4,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr25,rr26]
        ·obtain hh7|hh7 := lt_or_ge ((r-e)/2) (1:ℤ)
         ·linarith only[hh7,rr1,rr13,rr20,rr24,rr25,rr4]
         ·linarith only[bad,hh7,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr4]
        ·linarith only[rr1,rr12,rr17,rr20,rr24,rr25]
       ·obtain hh6|hh6 := lt_or_ge e (1:ℤ)
        ·linarith only[bad,hh6,rr17,rr19,rr21,rr24,rr26,rr5,rr7]
        ·obtain hh7|hh7 := lt_or_ge k (1:ℤ)
         ·linarith only[hh4,hh6,hh7,rr1,rr13,rr17,rr24,rr7]
         ·linarith only[bad,hh4,hh7,rr0,rr13,rr17,rr19,rr24,rr26,rr4]
     ·obtain rr17|rr17|rr17 := rr17
      ·linarith only[bad,rr12,rr17,rr19,rr2,rr21,rr24,rr26,rr6,rr7]
      ·obtain rr22|rr22 := rr22
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr22,rr24,rr26,rr5]
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr22,rr24,rr26]
      ·obtain rr22|rr22 := rr22
       ·linarith only[bad,rr0,rr19,rr20,rr22,rr24,rr26,rr5,rr7]
       ·linarith only[bad,rr17,rr19,rr2,rr21,rr22,rr24,rr26,rr7]
    ·obtain rr24|rr24 := rr24
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (0:ℤ)
      ·linarith only[hh4,rr13,rr4,rr5]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain hh6|hh6 := lt_or_ge e (1:ℤ)
        ·linarith only[bad,hh6,rr12,rr17,rr19,rr21,rr24,rr26,rr6,rr7]
        ·obtain hh7|hh7 := lt_or_ge ((r-e)/2) (16:ℤ)
         ·linarith only[hh7,rr1,rr12,rr13,rr17,rr21,rr24,rr4,rr6]
         ·obtain rr18|rr18|rr18|rr18|rr18 := rr18
          ·linarith only[bad,hh7,rr12,rr13,rr17,rr18,rr19,rr21,rr24,rr4,rr7]
          ·linarith only[bad,rr11,rr12,rr18,rr19,rr21,rr24,rr4,rr6,rr7]
          ·linarith only[rr12,rr17,rr18]
          ·linarith only[rr12,rr17,rr18]
          ·obtain hh9|hh9 := lt_or_ge k (1:ℤ)
           ·linarith only[hh6,hh7,hh9,rr1,rr12,rr13,rr18,rr24,rr7]
           ·linarith only[bad,hh7,hh9,rr0,rr13,rr19,rr21,rr24,rr26,rr4]
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr21,rr24,rr26,rr4]
       ·obtain hh6|hh6 := lt_or_ge e (1:ℤ)
        ·linarith only[bad,hh6,rr17,rr19,rr21,rr24,rr26,rr5,rr7]
        ·obtain hh7|hh7 := lt_or_ge k (1:ℤ)
         ·linarith only[hh4,hh6,hh7,rr1,rr13,rr17,rr24,rr7]
         ·linarith only[bad,hh4,hh7,rr0,rr13,rr19,rr21,rr24,rr26,rr4]
     ·obtain rr17|rr17|rr17 := rr17
      ·obtain hh5|hh5 := lt_or_ge i (1:ℤ)
       ·linarith only[bad,hh5,rr12,rr17,rr19,rr21,rr24,rr26,rr6,rr7]
       ·linarith only[bad,hh5,rr12,rr17,rr19,rr2,rr21,rr24,rr26,rr6]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr20,rr24,rr26,rr5]
      ·obtain rr22|rr22 := rr22
       ·linarith only[bad,rr17,rr19,rr21,rr22,rr24,rr26,rr5,rr7]
       ·linarith only[bad,rr17,rr19,rr2,rr21,rr22,rr24,rr26,rr7]
   ·obtain rr26|rr26 := rr26
    ·obtain rr24|rr24 := rr24
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (0:ℤ)
      ·linarith only[hh4,rr13,rr4,rr5]
      ·obtain rr17|rr17|rr17 := rr17
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr24,rr26,rr4,rr7]
       ·obtain rr25|rr25|rr25|rr25|rr25 := rr25
        ·linarith only[bad,hh4,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr25,rr26]
        ·obtain hh7|hh7 := lt_or_ge ((r-e)/2) (1:ℤ)
         ·linarith only[hh7,rr13,rr25,rr4]
         ·linarith only[bad,hh7,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr4]
        ·linarith only[bad,hh4,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr25,rr26]
        ·obtain hh7|hh7 := lt_or_ge ((r-e)/2) (1:ℤ)
         ·linarith only[hh7,rr1,rr13,rr20,rr24,rr25,rr4]
         ·linarith only[bad,hh7,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr4]
        ·linarith only[rr1,rr12,rr17,rr20,rr24,rr25]
       ·obtain hh6|hh6 := lt_or_ge e (1:ℤ)
        ·linarith only[bad,hh6,rr0,rr17,rr19,rr24,rr26,rr5,rr7]
        ·obtain hh7|hh7 := lt_or_ge k (1:ℤ)
         ·linarith only[hh4,hh6,hh7,rr1,rr13,rr17,rr24,rr7]
         ·linarith only[bad,hh4,hh7,rr0,rr13,rr17,rr19,rr24,rr26,rr4]
     ·obtain rr17|rr17|rr17 := rr17
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr21,rr24,rr26,rr7]
      ·obtain rr22|rr22 := rr22
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr22,rr24,rr26,rr5]
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr22,rr24,rr26]
      ·obtain rr22|rr22 := rr22
       ·linarith only[bad,rr0,rr19,rr20,rr22,rr24,rr26,rr5,rr7]
       ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr24,rr26,rr7]
    ·obtain rr24|rr24 := rr24
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (0:ℤ)
      ·linarith only[hh4,rr13,rr4,rr5]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain hh6|hh6 := lt_or_ge e (1:ℤ)
        ·linarith only[bad,hh6,rr0,rr12,rr17,rr19,rr21,rr24,rr26,rr7]
        ·obtain hh7|hh7 := lt_or_ge ((r-e)/2) (16:ℤ)
         ·linarith only[hh7,rr12,rr13,rr17,rr21,rr4]
         ·obtain rr18|rr18|rr18|rr18|rr18 := rr18
          ·linarith only[bad,hh7,rr0,rr13,rr18,rr19,rr21,rr24,rr4,rr7]
          ·linarith only[bad,rr0,rr11,rr12,rr18,rr19,rr21,rr24,rr4,rr7]
          ·linarith only[rr12,rr17,rr18]
          ·linarith only[rr12,rr17,rr18]
          ·obtain hh9|hh9 := lt_or_ge k (1:ℤ)
           ·linarith only[hh6,hh7,hh9,rr1,rr12,rr13,rr18,rr24,rr7]
           ·linarith only[bad,hh7,hh9,rr0,rr11,rr12,rr13,rr19,rr24,rr26,rr4]
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr24,rr26,rr4,rr5]
       ·obtain hh6|hh6 := lt_or_ge e (1:ℤ)
        ·linarith only[bad,hh6,rr0,rr19,rr21,rr24,rr26,rr5,rr7]
        ·obtain hh7|hh7 := lt_or_ge k (1:ℤ)
         ·linarith only[hh4,hh6,hh7,rr1,rr13,rr17,rr24,rr7]
         ·linarith only[bad,hh4,hh7,rr0,rr13,rr17,rr19,rr24,rr26,rr4]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr0,rr19,rr21,rr22,rr24,rr26,rr5,rr7]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain hh6|hh6 := lt_or_ge i (1:ℤ)
        ·obtain rr23|rr23|rr23 := rr23
         ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr23,rr24,rr26,rr7]
         ·linarith only[bad,hh6,rr12,rr17,rr19,rr21,rr23,rr24,rr26,rr7]
         ·obtain hh8|hh8 := lt_or_ge v (1:ℤ)
          ·linarith only[bad,hh8,rr0,rr12,rr17,rr19,rr22,rr23,rr24,rr26]
          ·obtain hh9|hh9 := lt_or_ge ((r-e)/2) (17:ℤ)
           ·linarith only[hh9,rr12,rr13,rr17,rr23,rr24]
           ·obtain rr18|rr18|rr18|rr18|rr18 := rr18
            ·linarith only[bad,hh9,rr0,rr13,rr18,rr19,rr2,rr23,rr24,rr7]
            ·linarith only[bad,rr0,rr11,rr12,rr18,rr19,rr2,rr23,rr24,rr7]
            ·linarith only[rr12,rr17,rr18]
            ·linarith only[rr12,rr17,rr18]
            ·linarith only[bad,hh9,rr0,rr11,rr12,rr13,rr18,rr19,rr2,rr24,rr7]
        ·linarith only[bad,hh6,rr12,rr17,rr19,rr2,rr21,rr22,rr24,rr26]
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr20,rr22,rr24,rr26]
       ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr24,rr26,rr7]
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
  obtain rr23|rr23 := rr23
  ·linarith only[bad,rr0,rr12,rr19,rr20,rr21,rr22,rr23,rr5,rr7]
  ·obtain hh1|hh1 := lt_or_ge i (1:ℤ)
   ·obtain hh2|hh2 := lt_or_ge v (1:ℤ)
    ·linarith only[bad,hh2,rr0,rr12,rr19,rr20,rr21,rr22,rr23,rr7]
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (1:ℤ)
     ·linarith only[hh3,rr13,rr23,rr4]
     ·obtain hh4|hh4 := lt_or_ge k (3:ℤ)
      ·linarith only[hh1,hh2,hh3,hh4,rr13,rr20,rr21,rr7]
      ·obtain hh5|hh5 := lt_or_ge ((g-(2:ℤ)^l*D)/32) (1:ℤ)
       ·linarith only[bad,hh3,hh4,hh5,rr0,rr12,rr13,rr19,rr2,rr20,rr21,rr24]
       ·linarith only[bad,hh5,rr0,rr12,rr19,rr20,rr21,rr22,rr24,rr4,rr7]
   ·linarith only[bad,hh1,rr12,rr19,rr2,rr20,rr21,rr22,rr23,rr7]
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
  obtain rr28|rr28 := rr28
  ·linarith only[bad,rr0,rr10,rr12,rr19,rr2,rr20,rr21,rr22,rr28,rr7]
  ·obtain hh1|hh1 := lt_or_ge ((k-r+w)/32) (11:ℤ)
   ·obtain hh2|hh2 := lt_or_ge ((k-r+w-32)/64) (5:ℤ)
    ·linarith only[bad,hh2,rr0,rr10,rr11,rr12,rr19,rr2,rr20,rr21,rr28,rr7]
    ·linarith only[hh1,hh2,rr14,rr28]
   ·obtain hh2|hh2 := lt_or_ge ((r-e)/2) (86:ℤ)
    ·obtain hh3|hh3 := lt_or_ge i (1:ℤ)
     ·obtain hh4|hh4 := lt_or_ge e (1:ℤ)
      ·linarith only[hh2,hh3,hh4,rr1,rr10,rr12,rr13,rr19,rr21,rr22]
      ·obtain hh5|hh5 := lt_or_ge ((r-e)/2) (85:ℤ)
       ·linarith only[hh3,hh5,rr10,rr12,rr13,rr19,rr21,rr23,rr4]
       ·obtain hh6|hh6 := lt_or_ge k (182:ℤ)
        ·obtain hh7|hh7 := lt_or_ge (g/256) (2:ℤ)
         ·linarith only[hh1,hh3,hh4,hh5,hh6,hh7,rr13,rr14,rr15,rr23]
         ·linarith only[hh2,hh3,hh7,rr10,rr13,rr15,rr21,rr23,rr4]
        ·obtain rr24|rr24 := rr24
         ·obtain hh8|hh8 := lt_or_ge (g/256) (2:ℤ)
          ·linarith only[bad,hh4,hh5,hh6,hh8,rr0,rr11,rr12,rr13,rr15,rr23,rr24]
          ·linarith only[hh2,hh3,hh8,rr10,rr13,rr15,rr21,rr23,rr4]
         ·linarith only[hh2,hh3,rr12,rr13,rr19,rr21,rr23,rr24,rr4]
     ·obtain hh4|hh4 := lt_or_ge e (1:ℤ)
      ·linarith only[hh2,hh4,rr1,rr10,rr12,rr13,rr19,rr2,rr21,rr22]
      ·obtain hh5|hh5 := lt_or_ge (g/256) (2:ℤ)
       ·linarith only[bad,hh1,hh2,hh3,hh4,hh5,rr1,rr11,rr12,rr13,rr14,rr15,rr22]
       ·linarith only[hh2,hh5,rr1,rr10,rr13,rr15,rr2,rr21,rr23,rr4]
    ·obtain rr24|rr24 := rr24
     ·obtain hh4|hh4 := lt_or_ge i (1:ℤ)
      ·obtain hh5|hh5 := lt_or_ge k (182:ℤ)
       ·obtain hh6|hh6 := lt_or_ge (g/256) (2:ℤ)
        ·linarith only[hh1,hh2,hh4,hh5,hh6,rr13,rr14,rr15,rr23,rr3]
        ·linarith only[bad,hh4,hh5,hh6,rr1,rr10,rr11,rr12,rr15,rr21,rr3,rr7]
       ·obtain hh6|hh6 := lt_or_ge (g/256) (2:ℤ)
        ·linarith only[bad,hh2,hh5,hh6,rr0,rr11,rr12,rr13,rr15,rr20,rr23,rr24]
        ·linarith only[bad,hh6,rr0,rr10,rr11,rr12,rr15,rr20,rr21,rr22,rr24,rr7]
      ·obtain hh5|hh5 := lt_or_ge (g/256) (2:ℤ)
       ·linarith only[bad,hh1,hh2,hh4,hh5,rr11,rr12,rr13,rr14,rr15,rr20,rr23,rr24]
       ·linarith only[bad,hh4,hh5,rr10,rr11,rr12,rr15,rr20,rr21,rr22,rr24,rr7]
     ·obtain hh4|hh4 := lt_or_ge (g/256) (2:ℤ)
      ·linarith only[bad,hh1,hh2,hh4,rr0,rr11,rr12,rr13,rr14,rr15,rr20,rr21,rr24,rr3]
      ·linarith only[bad,hh4,rr0,rr11,rr12,rr15,rr2,rr20,rr21,rr22,rr24,rr7]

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
  obtain rr21|rr21 := rr21
  ·obtain rr26|rr26 := rr26
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr17|rr17|rr17 := rr17
      ·linarith only[bad,rr12,rr17,rr19,rr21,rr24,rr26,rr4,rr6,rr7]
      ·obtain rr25|rr25|rr25|rr25|rr25 := rr25
       ·linarith only[bad,hh3,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr25,rr26]
       ·obtain hh6|hh6 := lt_or_ge ((r-e)/2) (1:ℤ)
        ·linarith only[hh6,rr13,rr25,rr4]
        ·linarith only[bad,hh6,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr4]
       ·linarith only[bad,hh3,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr25,rr26]
       ·obtain hh6|hh6 := lt_or_ge ((r-e)/2) (1:ℤ)
        ·linarith only[hh6,rr1,rr13,rr20,rr24,rr25,rr4]
        ·linarith only[bad,hh6,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr4]
       ·linarith only[rr1,rr12,rr17,rr20,rr24,rr25]
      ·obtain hh5|hh5 := lt_or_ge e (1:ℤ)
       ·linarith only[bad,hh5,rr17,rr19,rr21,rr24,rr26,rr5,rr7]
       ·obtain hh6|hh6 := lt_or_ge k (1:ℤ)
        ·linarith only[hh3,hh5,hh6,rr1,rr13,rr17,rr24,rr7]
        ·linarith only[bad,hh3,hh6,rr0,rr13,rr17,rr19,rr24,rr26,rr4]
    ·obtain rr17|rr17|rr17 := rr17
     ·linarith only[bad,rr12,rr17,rr19,rr2,rr21,rr24,rr26,rr6,rr7]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr22,rr24,rr26,rr5]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr22,rr24,rr26]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr17,rr19,rr21,rr22,rr24,rr26,rr5,rr7]
      ·linarith only[bad,rr17,rr19,rr2,rr21,rr22,rr24,rr26,rr7]
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr17|rr17|rr17 := rr17
      ·obtain hh5|hh5 := lt_or_ge ((r-e)/2) (8:ℤ)
       ·linarith only[hh5,rr1,rr12,rr13,rr17,rr21,rr24,rr4,rr6]
       ·obtain hh6|hh6 := lt_or_ge e (1:ℤ)
        ·linarith only[bad,hh5,hh6,rr13,rr19,rr21,rr24,rr26,rr6,rr7]
        ·obtain rr18|rr18|rr18|rr18|rr18 := rr18
         ·linarith only[bad,hh5,rr12,rr13,rr17,rr18,rr19,rr21,rr24,rr4,rr7]
         ·linarith only[bad,rr11,rr12,rr18,rr19,rr21,rr24,rr4,rr6,rr7]
         ·linarith only[rr12,rr17,rr18]
         ·linarith only[rr12,rr17,rr18]
         ·obtain hh8|hh8 := lt_or_ge k (1:ℤ)
          ·obtain hh9|hh9 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (1:ℤ)
           ·linarith only[bad,hh5,hh8,hh9,rr13,rr19,rr21,rr24,rr27,rr4,rr7]
           ·obtain hh10|hh10 := lt_or_ge ((r-(2:ℤ)^l-e)/2) (0:ℤ)
            ·linarith only[hh10,rr1,rr17,rr21,rr24,rr28,rr4,rr6]
            ·linarith only[hh10,hh6,hh8,rr1,rr18,rr24,rr28,rr7]
          ·linarith only[bad,hh5,hh8,rr0,rr13,rr19,rr21,rr24,rr26,rr4]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr24,rr26,rr4,rr5]
      ·obtain hh5|hh5 := lt_or_ge e (1:ℤ)
       ·linarith only[bad,hh5,rr17,rr19,rr21,rr24,rr26,rr5,rr7]
       ·obtain hh6|hh6 := lt_or_ge k (1:ℤ)
        ·linarith only[hh3,hh5,hh6,rr1,rr13,rr17,rr24,rr7]
        ·linarith only[bad,hh3,hh6,rr0,rr13,rr19,rr21,rr24,rr26,rr4]
    ·obtain rr17|rr17|rr17 := rr17
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (8:ℤ)
      ·linarith only[hh4,rr1,rr12,rr13,rr17,rr2,rr21,rr24,rr6]
      ·obtain rr18|rr18|rr18|rr18|rr18 := rr18
       ·linarith only[bad,hh4,rr12,rr13,rr17,rr18,rr19,rr2,rr21,rr24,rr7]
       ·linarith only[bad,rr11,rr12,rr18,rr19,rr2,rr21,rr24,rr6,rr7]
       ·linarith only[rr12,rr17,rr18]
       ·linarith only[rr12,rr17,rr18]
       ·obtain rr22|rr22 := rr22
        ·obtain hh7|hh7 := lt_or_ge w (1:ℤ)
         ·obtain hh8|hh8 := lt_or_ge i (1:ℤ)
          ·linarith only[bad,hh4,hh8,rr13,rr19,rr21,rr22,rr24,rr26,rr6]
          ·obtain hh9|hh9 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (2:ℤ)
           ·linarith only[bad,hh4,hh7,hh8,hh9,rr13,rr19,rr22,rr24,rr27,rr6]
           ·obtain hh10|hh10 := lt_or_ge ((r-e)/2) (16:ℤ)
            ·linarith only[hh10,hh9,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
            ·obtain hh11|hh11 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (3:ℤ)
             ·linarith only[bad,hh10,hh11,hh7,hh8,rr13,rr19,rr22,rr24,rr27,rr6]
             ·obtain hh12|hh12 := lt_or_ge ((r-e)/2) (24:ℤ)
              ·linarith only[hh11,hh12,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
              ·obtain hh13|hh13 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (4:ℤ)
               ·linarith only[bad,hh12,hh13,hh7,hh8,rr13,rr19,rr22,rr24,rr27,rr6]
               ·obtain hh14|hh14 := lt_or_ge ((r-e)/2) (32:ℤ)
                ·linarith only[hh13,hh14,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                ·obtain hh15|hh15 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (5:ℤ)
                 ·linarith only[bad,hh14,hh15,hh7,hh8,rr13,rr19,rr22,rr24,rr27,rr6]
                 ·obtain hh16|hh16 := lt_or_ge ((r-e)/2) (40:ℤ)
                  ·linarith only[hh15,hh16,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                  ·obtain hh17|hh17 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (6:ℤ)
                   ·linarith only[bad,hh16,hh17,hh7,hh8,rr13,rr19,rr22,rr24,rr27,rr6]
                   ·obtain hh18|hh18 := lt_or_ge ((r-e)/2) (48:ℤ)
                    ·linarith only[hh17,hh18,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                    ·obtain hh19|hh19 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (7:ℤ)
                     ·linarith only[bad,hh18,hh19,hh7,hh8,rr13,rr19,rr22,rr24,rr27,rr6]
                     ·obtain hh20|hh20 := lt_or_ge ((r-e)/2) (56:ℤ)
                      ·linarith only[hh19,hh20,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                      ·obtain hh21|hh21 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (8:ℤ)
                       ·linarith only[bad,hh20,hh21,hh7,hh8,rr13,rr19,rr22,rr24,rr27,rr6]
                       ·obtain hh22|hh22 := lt_or_ge ((r-e)/2) (64:ℤ)
                        ·linarith only[hh21,hh22,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                        ·obtain hh23|hh23 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (9:ℤ)
                         ·linarith only[bad,hh22,hh23,hh7,hh8,rr13,rr19,rr22,rr24,rr27,rr6]
                         ·obtain hh24|hh24 := lt_or_ge ((r-e)/2) (72:ℤ)
                          ·linarith only[hh23,hh24,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                          ·obtain hh25|hh25 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (10:ℤ)
                           ·linarith only[bad,hh24,hh25,hh7,hh8,rr13,rr19,rr22,rr24,rr27,rr6]
                           ·obtain hh26|hh26 := lt_or_ge ((r-e)/2) (80:ℤ)
                            ·linarith only[hh25,hh26,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                            ·obtain hh27|hh27 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (11:ℤ)
                             ·linarith only[bad,hh26,hh27,hh7,hh8,rr13,rr19,rr22,rr24,rr27,rr6]
                             ·obtain hh28|hh28 := lt_or_ge ((r-e)/2) (88:ℤ)
                              ·linarith only[hh27,hh28,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                              ·obtain hh29|hh29 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (12:ℤ)
                               ·linarith only[bad,hh28,hh29,hh7,hh8,rr13,rr19,rr22,rr24,rr27,rr6]
                               ·obtain hh30|hh30 := lt_or_ge ((r-e)/2) (96:ℤ)
                                ·linarith only[hh29,hh30,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                ·obtain hh31|hh31 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (13:ℤ)
                                 ·linarith only[bad,hh30,hh31,hh7,hh8,rr13,rr19,rr22,rr24,rr27,rr6]
                                 ·obtain hh32|hh32 := lt_or_ge ((r-e)/2) (104:ℤ)
                                  ·linarith only[hh31,hh32,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                  ·obtain hh33|hh33 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (14:ℤ)
                                   ·linarith only[bad,hh32,hh33,hh7,hh8,rr13,rr19,rr22,rr24,rr27,rr6]
                                   ·obtain hh34|hh34 := lt_or_ge ((r-e)/2) (112:ℤ)
                                    ·linarith only[hh33,hh34,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                    ·obtain hh35|hh35 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (15:ℤ)
                                     ·linarith only[bad,hh34,hh35,hh7,hh8,rr13,rr19,rr22,rr24,rr27,rr6]
                                     ·obtain hh36|hh36 := lt_or_ge ((r-e)/2) (120:ℤ)
                                      ·linarith only[hh35,hh36,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                      ·obtain hh37|hh37 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (16:ℤ)
                                       ·linarith only[bad,hh36,hh37,hh7,hh8,rr13,rr19,rr22,rr24,rr27,rr6]
                                       ·obtain hh38|hh38 := lt_or_ge ((r-e)/2) (128:ℤ)
                                        ·linarith only[hh37,hh38,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                        ·obtain hh39|hh39 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (17:ℤ)
                                         ·linarith only[bad,hh38,hh39,hh7,hh8,rr13,rr19,rr22,rr24,rr27,rr6]
                                         ·obtain hh40|hh40 := lt_or_ge ((r-e)/2) (136:ℤ)
                                          ·linarith only[hh39,hh40,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                          ·obtain hh41|hh41 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (18:ℤ)
                                           ·linarith only[bad,hh40,hh41,hh7,hh8,rr13,rr19,rr22,rr24,rr27,rr6]
                                           ·obtain hh42|hh42 := lt_or_ge ((r-e)/2) (144:ℤ)
                                            ·linarith only[hh41,hh42,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                            ·obtain hh43|hh43 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (19:ℤ)
                                             ·linarith only[bad,hh42,hh43,hh7,hh8,rr13,rr19,rr22,rr24,rr27,rr6]
                                             ·obtain hh44|hh44 := lt_or_ge ((r-e)/2) (152:ℤ)
                                              ·linarith only[hh43,hh44,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                              ·obtain hh45|hh45 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (20:ℤ)
                                               ·linarith only[bad,hh44,hh45,hh7,hh8,rr13,rr19,rr22,rr24,rr27,rr6]
                                               ·obtain hh46|hh46 := lt_or_ge ((r-e)/2) (160:ℤ)
                                                ·linarith only[hh45,hh46,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                                ·obtain hh47|hh47 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (21:ℤ)
                                                 ·linarith only[bad,hh46,hh47,hh7,hh8,rr13,rr19,rr22,rr24,rr27,rr6]
                                                 ·obtain hh48|hh48 := lt_or_ge ((r-e)/2) (168:ℤ)
                                                  ·linarith only[hh47,hh48,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                                  ·obtain hh49|hh49 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (22:ℤ)
                                                   ·linarith only[bad,hh48,hh49,hh7,hh8,rr13,rr19,rr22,rr24,rr27,rr6]
                                                   ·obtain hh50|hh50 := lt_or_ge ((r-e)/2) (176:ℤ)
                                                    ·linarith only[hh49,hh50,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                                    ·obtain hh51|hh51 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (23:ℤ)
                                                     ·linarith only[bad,hh50,hh51,hh7,hh8,rr13,rr19,rr22,rr24,rr27,rr6]
                                                     ·obtain hh52|hh52 := lt_or_ge ((r-e)/2) (184:ℤ)
                                                      ·linarith only[hh51,hh52,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                                      ·obtain hh53|hh53 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (24:ℤ)
                                                       ·linarith only[bad,hh52,hh53,hh7,hh8,rr13,rr19,rr22,rr24,rr27,rr6]
                                                       ·obtain hh54|hh54 := lt_or_ge ((r-e)/2) (192:ℤ)
                                                        ·linarith only[hh53,hh54,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                                        ·obtain hh55|hh55 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (25:ℤ)
                                                         ·linarith only[bad,hh54,hh55,hh7,hh8,rr13,rr19,rr22,rr24,rr27,rr6]
                                                         ·obtain hh56|hh56 := lt_or_ge ((r-e)/2) (200:ℤ)
                                                          ·linarith only[hh55,hh56,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                                          ·obtain hh57|hh57 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (26:ℤ)
                                                           ·linarith only[bad,hh56,hh57,hh7,hh8,rr13,rr19,rr22,rr24,rr27,rr6]
                                                           ·linarith only[bad,hh57,rr19,rr2,rr21,rr22,rr24,rr26,rr27,rr6]
         ·linarith only[bad,hh4,hh7,rr13,rr19,rr2,rr24,rr26,rr6,rr7]
        ·obtain hh7|hh7 := lt_or_ge i (1:ℤ)
         ·linarith only[bad,hh4,hh7,rr13,rr19,rr21,rr24,rr26,rr6,rr7]
         ·obtain hh8|hh8 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (2:ℤ)
          ·linarith only[bad,hh4,hh7,hh8,rr13,rr19,rr2,rr22,rr24,rr27,rr6]
          ·obtain hh9|hh9 := lt_or_ge ((r-e)/2) (16:ℤ)
           ·linarith only[hh8,hh9,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
           ·obtain hh10|hh10 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (3:ℤ)
            ·linarith only[bad,hh10,hh7,hh9,rr13,rr19,rr2,rr22,rr24,rr27,rr6]
            ·obtain hh11|hh11 := lt_or_ge ((r-e)/2) (24:ℤ)
             ·linarith only[hh10,hh11,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
             ·obtain hh12|hh12 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (4:ℤ)
              ·linarith only[bad,hh11,hh12,hh7,rr13,rr19,rr2,rr22,rr24,rr27,rr6]
              ·obtain hh13|hh13 := lt_or_ge ((r-e)/2) (32:ℤ)
               ·linarith only[hh12,hh13,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
               ·obtain hh14|hh14 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (5:ℤ)
                ·linarith only[bad,hh13,hh14,hh7,rr13,rr19,rr2,rr22,rr24,rr27,rr6]
                ·obtain hh15|hh15 := lt_or_ge ((r-e)/2) (40:ℤ)
                 ·linarith only[hh14,hh15,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                 ·obtain hh16|hh16 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (6:ℤ)
                  ·linarith only[bad,hh15,hh16,hh7,rr13,rr19,rr2,rr22,rr24,rr27,rr6]
                  ·obtain hh17|hh17 := lt_or_ge ((r-e)/2) (48:ℤ)
                   ·linarith only[hh16,hh17,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                   ·obtain hh18|hh18 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (7:ℤ)
                    ·linarith only[bad,hh17,hh18,hh7,rr13,rr19,rr2,rr22,rr24,rr27,rr6]
                    ·obtain hh19|hh19 := lt_or_ge ((r-e)/2) (56:ℤ)
                     ·linarith only[hh18,hh19,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                     ·obtain hh20|hh20 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (8:ℤ)
                      ·linarith only[bad,hh19,hh20,hh7,rr13,rr19,rr2,rr22,rr24,rr27,rr6]
                      ·obtain hh21|hh21 := lt_or_ge ((r-e)/2) (64:ℤ)
                       ·linarith only[hh20,hh21,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                       ·obtain hh22|hh22 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (9:ℤ)
                        ·linarith only[bad,hh21,hh22,hh7,rr13,rr19,rr2,rr22,rr24,rr27,rr6]
                        ·obtain hh23|hh23 := lt_or_ge ((r-e)/2) (72:ℤ)
                         ·linarith only[hh22,hh23,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                         ·obtain hh24|hh24 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (10:ℤ)
                          ·linarith only[bad,hh23,hh24,hh7,rr13,rr19,rr2,rr22,rr24,rr27,rr6]
                          ·obtain hh25|hh25 := lt_or_ge ((r-e)/2) (80:ℤ)
                           ·linarith only[hh24,hh25,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                           ·obtain hh26|hh26 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (11:ℤ)
                            ·linarith only[bad,hh25,hh26,hh7,rr13,rr19,rr2,rr22,rr24,rr27,rr6]
                            ·obtain hh27|hh27 := lt_or_ge ((r-e)/2) (88:ℤ)
                             ·linarith only[hh26,hh27,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                             ·obtain hh28|hh28 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (12:ℤ)
                              ·linarith only[bad,hh27,hh28,hh7,rr13,rr19,rr2,rr22,rr24,rr27,rr6]
                              ·obtain hh29|hh29 := lt_or_ge ((r-e)/2) (96:ℤ)
                               ·linarith only[hh28,hh29,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                               ·obtain hh30|hh30 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (13:ℤ)
                                ·linarith only[bad,hh29,hh30,hh7,rr13,rr19,rr2,rr22,rr24,rr27,rr6]
                                ·obtain hh31|hh31 := lt_or_ge ((r-e)/2) (104:ℤ)
                                 ·linarith only[hh30,hh31,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                 ·obtain hh32|hh32 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (14:ℤ)
                                  ·linarith only[bad,hh31,hh32,hh7,rr13,rr19,rr2,rr22,rr24,rr27,rr6]
                                  ·obtain hh33|hh33 := lt_or_ge ((r-e)/2) (112:ℤ)
                                   ·linarith only[hh32,hh33,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                   ·obtain hh34|hh34 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (15:ℤ)
                                    ·linarith only[bad,hh33,hh34,hh7,rr13,rr19,rr2,rr22,rr24,rr27,rr6]
                                    ·obtain hh35|hh35 := lt_or_ge ((r-e)/2) (120:ℤ)
                                     ·linarith only[hh34,hh35,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                     ·obtain hh36|hh36 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (16:ℤ)
                                      ·linarith only[bad,hh35,hh36,hh7,rr13,rr19,rr2,rr22,rr24,rr27,rr6]
                                      ·obtain hh37|hh37 := lt_or_ge ((r-e)/2) (128:ℤ)
                                       ·linarith only[hh36,hh37,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                       ·obtain hh38|hh38 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (17:ℤ)
                                        ·linarith only[bad,hh37,hh38,hh7,rr13,rr19,rr2,rr22,rr24,rr27,rr6]
                                        ·obtain hh39|hh39 := lt_or_ge ((r-e)/2) (136:ℤ)
                                         ·linarith only[hh38,hh39,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                         ·obtain hh40|hh40 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (18:ℤ)
                                          ·linarith only[bad,hh39,hh40,hh7,rr13,rr19,rr2,rr22,rr24,rr27,rr6]
                                          ·obtain hh41|hh41 := lt_or_ge ((r-e)/2) (144:ℤ)
                                           ·linarith only[hh40,hh41,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                           ·obtain hh42|hh42 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (19:ℤ)
                                            ·linarith only[bad,hh41,hh42,hh7,rr13,rr19,rr2,rr22,rr24,rr27,rr6]
                                            ·obtain hh43|hh43 := lt_or_ge ((r-e)/2) (152:ℤ)
                                             ·linarith only[hh42,hh43,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                             ·obtain hh44|hh44 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (20:ℤ)
                                              ·linarith only[bad,hh43,hh44,hh7,rr13,rr19,rr2,rr22,rr24,rr27,rr6]
                                              ·obtain hh45|hh45 := lt_or_ge ((r-e)/2) (160:ℤ)
                                               ·linarith only[hh44,hh45,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                               ·obtain hh46|hh46 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (21:ℤ)
                                                ·linarith only[bad,hh45,hh46,hh7,rr13,rr19,rr2,rr22,rr24,rr27,rr6]
                                                ·obtain hh47|hh47 := lt_or_ge ((r-e)/2) (168:ℤ)
                                                 ·linarith only[hh46,hh47,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                                 ·obtain hh48|hh48 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (22:ℤ)
                                                  ·linarith only[bad,hh47,hh48,hh7,rr13,rr19,rr2,rr22,rr24,rr27,rr6]
                                                  ·obtain hh49|hh49 := lt_or_ge ((r-e)/2) (176:ℤ)
                                                   ·linarith only[hh48,hh49,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                                   ·obtain hh50|hh50 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (23:ℤ)
                                                    ·linarith only[bad,hh49,hh50,hh7,rr13,rr19,rr2,rr22,rr24,rr27,rr6]
                                                    ·obtain hh51|hh51 := lt_or_ge ((r-e)/2) (184:ℤ)
                                                     ·linarith only[hh50,hh51,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                                     ·obtain hh52|hh52 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (24:ℤ)
                                                      ·linarith only[bad,hh51,hh52,hh7,rr13,rr19,rr2,rr22,rr24,rr27,rr6]
                                                      ·obtain hh53|hh53 := lt_or_ge ((r-e)/2) (192:ℤ)
                                                       ·linarith only[hh52,hh53,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                                       ·obtain hh54|hh54 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (25:ℤ)
                                                        ·linarith only[bad,hh53,hh54,hh7,rr13,rr19,rr2,rr22,rr24,rr27,rr6]
                                                        ·obtain hh55|hh55 := lt_or_ge ((r-e)/2) (200:ℤ)
                                                         ·linarith only[hh54,hh55,rr1,rr13,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
                                                         ·obtain hh56|hh56 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (26:ℤ)
                                                          ·linarith only[bad,hh55,hh56,hh7,rr13,rr19,rr2,rr22,rr24,rr27,rr6]
                                                          ·linarith only[bad,hh56,hh7,rr19,rr2,rr21,rr24,rr26,rr27,rr6]
     ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr20,rr21,rr24,rr26]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr17,rr19,rr21,rr22,rr24,rr26,rr5,rr7]
      ·linarith only[bad,rr17,rr19,rr2,rr21,rr22,rr24,rr26,rr7]
  ·obtain rr26|rr26 := rr26
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr17|rr17|rr17 := rr17
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr24,rr26,rr4,rr7]
      ·obtain rr25|rr25|rr25|rr25|rr25 := rr25
       ·linarith only[bad,hh3,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr25,rr26]
       ·obtain hh6|hh6 := lt_or_ge ((r-e)/2) (1:ℤ)
        ·linarith only[hh6,rr13,rr25,rr4]
        ·linarith only[bad,hh6,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr4]
       ·linarith only[bad,hh3,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr25,rr26]
       ·obtain hh6|hh6 := lt_or_ge ((r-e)/2) (1:ℤ)
        ·linarith only[hh6,rr1,rr13,rr20,rr24,rr25,rr4]
        ·linarith only[bad,hh6,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr4]
       ·linarith only[rr1,rr12,rr17,rr20,rr24,rr25]
      ·obtain hh5|hh5 := lt_or_ge e (1:ℤ)
       ·linarith only[bad,hh5,rr0,rr17,rr19,rr24,rr26,rr5,rr7]
       ·obtain hh6|hh6 := lt_or_ge k (1:ℤ)
        ·linarith only[hh3,hh5,hh6,rr1,rr13,rr17,rr24,rr7]
        ·linarith only[bad,hh3,hh6,rr0,rr13,rr17,rr19,rr24,rr26,rr4]
    ·obtain rr17|rr17|rr17 := rr17
     ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr21,rr24,rr26,rr7]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr22,rr24,rr26,rr5]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr22,rr24,rr26]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr0,rr17,rr19,rr22,rr24,rr26,rr5,rr7]
      ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr24,rr26,rr7]
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr17|rr17|rr17 := rr17
      ·obtain hh5|hh5 := lt_or_ge e (1:ℤ)
       ·linarith only[bad,hh5,rr0,rr12,rr17,rr19,rr21,rr24,rr26,rr7]
       ·obtain hh6|hh6 := lt_or_ge ((r-e)/2) (8:ℤ)
        ·linarith only[hh6,rr12,rr13,rr17,rr21,rr4]
        ·obtain rr18|rr18|rr18|rr18|rr18 := rr18
         ·linarith only[bad,hh6,rr0,rr13,rr18,rr19,rr21,rr24,rr4,rr7]
         ·linarith only[bad,rr0,rr11,rr12,rr18,rr19,rr21,rr24,rr4,rr7]
         ·linarith only[rr12,rr17,rr18]
         ·linarith only[rr12,rr17,rr18]
         ·obtain hh8|hh8 := lt_or_ge k (1:ℤ)
          ·obtain hh9|hh9 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (1:ℤ)
           ·linarith only[bad,hh6,hh8,hh9,rr13,rr19,rr21,rr24,rr27,rr4,rr7]
           ·obtain hh10|hh10 := lt_or_ge ((r-(2:ℤ)^l-e)/2) (0:ℤ)
            ·linarith only[hh10,rr17,rr21,rr28,rr4]
            ·linarith only[hh10,hh5,hh8,rr1,rr18,rr24,rr28,rr7]
          ·obtain hh9|hh9 := lt_or_ge w (0:ℤ)
           ·obtain hh10|hh10 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (2:ℤ)
            ·linarith only[bad,hh10,hh6,hh8,hh9,rr0,rr13,rr19,rr24,rr27,rr4]
            ·obtain hh11|hh11 := lt_or_ge ((r-e)/2) (16:ℤ)
             ·linarith only[hh10,hh11,rr13,rr19,rr21,rr26,rr27,rr4]
             ·obtain hh12|hh12 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (3:ℤ)
              ·linarith only[bad,hh11,hh12,hh8,hh9,rr0,rr13,rr19,rr24,rr27,rr4]
              ·obtain hh13|hh13 := lt_or_ge ((r-e)/2) (24:ℤ)
               ·linarith only[hh12,hh13,rr13,rr19,rr21,rr26,rr27,rr4]
               ·obtain hh14|hh14 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (4:ℤ)
                ·linarith only[bad,hh13,hh14,hh8,hh9,rr0,rr13,rr19,rr24,rr27,rr4]
                ·obtain hh15|hh15 := lt_or_ge ((r-e)/2) (32:ℤ)
                 ·linarith only[hh14,hh15,rr13,rr19,rr21,rr26,rr27,rr4]
                 ·obtain hh16|hh16 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (5:ℤ)
                  ·linarith only[bad,hh15,hh16,hh8,hh9,rr0,rr13,rr19,rr24,rr27,rr4]
                  ·obtain hh17|hh17 := lt_or_ge ((r-e)/2) (40:ℤ)
                   ·linarith only[hh16,hh17,rr13,rr19,rr21,rr26,rr27,rr4]
                   ·obtain hh18|hh18 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (6:ℤ)
                    ·linarith only[bad,hh17,hh18,hh8,hh9,rr0,rr13,rr19,rr24,rr27,rr4]
                    ·obtain hh19|hh19 := lt_or_ge ((r-e)/2) (48:ℤ)
                     ·linarith only[hh18,hh19,rr13,rr19,rr21,rr26,rr27,rr4]
                     ·obtain hh20|hh20 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (7:ℤ)
                      ·linarith only[bad,hh19,hh20,hh8,hh9,rr0,rr13,rr19,rr24,rr27,rr4]
                      ·obtain hh21|hh21 := lt_or_ge ((r-e)/2) (56:ℤ)
                       ·linarith only[hh20,hh21,rr13,rr19,rr21,rr26,rr27,rr4]
                       ·obtain hh22|hh22 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (8:ℤ)
                        ·linarith only[bad,hh21,hh22,hh8,hh9,rr0,rr13,rr19,rr24,rr27,rr4]
                        ·obtain hh23|hh23 := lt_or_ge ((r-e)/2) (64:ℤ)
                         ·linarith only[hh22,hh23,rr13,rr19,rr21,rr26,rr27,rr4]
                         ·obtain hh24|hh24 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (9:ℤ)
                          ·linarith only[bad,hh23,hh24,hh8,hh9,rr0,rr13,rr19,rr24,rr27,rr4]
                          ·obtain hh25|hh25 := lt_or_ge ((r-e)/2) (72:ℤ)
                           ·linarith only[hh24,hh25,rr13,rr19,rr21,rr26,rr27,rr4]
                           ·obtain hh26|hh26 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (10:ℤ)
                            ·linarith only[bad,hh25,hh26,hh8,hh9,rr0,rr13,rr19,rr24,rr27,rr4]
                            ·obtain hh27|hh27 := lt_or_ge ((r-e)/2) (80:ℤ)
                             ·linarith only[hh26,hh27,rr13,rr19,rr21,rr26,rr27,rr4]
                             ·obtain hh28|hh28 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (11:ℤ)
                              ·linarith only[bad,hh27,hh28,hh8,hh9,rr0,rr13,rr19,rr24,rr27,rr4]
                              ·obtain hh29|hh29 := lt_or_ge ((r-e)/2) (88:ℤ)
                               ·linarith only[hh28,hh29,rr13,rr19,rr21,rr26,rr27,rr4]
                               ·obtain hh30|hh30 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (12:ℤ)
                                ·linarith only[bad,hh29,hh30,hh8,hh9,rr0,rr13,rr19,rr24,rr27,rr4]
                                ·obtain hh31|hh31 := lt_or_ge ((r-e)/2) (96:ℤ)
                                 ·linarith only[hh30,hh31,rr13,rr19,rr21,rr26,rr27,rr4]
                                 ·obtain hh32|hh32 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (13:ℤ)
                                  ·linarith only[bad,hh31,hh32,hh8,hh9,rr0,rr13,rr19,rr24,rr27,rr4]
                                  ·obtain hh33|hh33 := lt_or_ge ((r-e)/2) (104:ℤ)
                                   ·linarith only[hh32,hh33,rr13,rr19,rr21,rr26,rr27,rr4]
                                   ·obtain hh34|hh34 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (14:ℤ)
                                    ·linarith only[bad,hh33,hh34,hh8,hh9,rr0,rr13,rr19,rr24,rr27,rr4]
                                    ·obtain hh35|hh35 := lt_or_ge ((r-e)/2) (112:ℤ)
                                     ·linarith only[hh34,hh35,rr13,rr19,rr21,rr26,rr27,rr4]
                                     ·obtain hh36|hh36 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (15:ℤ)
                                      ·linarith only[bad,hh35,hh36,hh8,hh9,rr0,rr13,rr19,rr24,rr27,rr4]
                                      ·obtain hh37|hh37 := lt_or_ge ((r-e)/2) (120:ℤ)
                                       ·linarith only[hh36,hh37,rr13,rr19,rr21,rr26,rr27,rr4]
                                       ·obtain hh38|hh38 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (16:ℤ)
                                        ·linarith only[bad,hh37,hh38,hh8,hh9,rr0,rr13,rr19,rr24,rr27,rr4]
                                        ·obtain hh39|hh39 := lt_or_ge ((r-e)/2) (128:ℤ)
                                         ·linarith only[hh38,hh39,rr13,rr19,rr21,rr26,rr27,rr4]
                                         ·obtain hh40|hh40 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (17:ℤ)
                                          ·linarith only[bad,hh39,hh40,hh8,hh9,rr0,rr13,rr19,rr24,rr27,rr4]
                                          ·obtain hh41|hh41 := lt_or_ge ((r-e)/2) (136:ℤ)
                                           ·linarith only[hh40,hh41,rr13,rr19,rr21,rr26,rr27,rr4]
                                           ·obtain hh42|hh42 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (18:ℤ)
                                            ·linarith only[bad,hh41,hh42,hh8,hh9,rr0,rr13,rr19,rr24,rr27,rr4]
                                            ·obtain hh43|hh43 := lt_or_ge ((r-e)/2) (144:ℤ)
                                             ·linarith only[hh42,hh43,rr13,rr19,rr21,rr26,rr27,rr4]
                                             ·obtain hh44|hh44 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (19:ℤ)
                                              ·linarith only[bad,hh43,hh44,hh8,hh9,rr0,rr13,rr19,rr24,rr27,rr4]
                                              ·obtain hh45|hh45 := lt_or_ge ((r-e)/2) (152:ℤ)
                                               ·linarith only[hh44,hh45,rr13,rr19,rr21,rr26,rr27,rr4]
                                               ·obtain hh46|hh46 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (20:ℤ)
                                                ·linarith only[bad,hh45,hh46,hh8,hh9,rr0,rr13,rr19,rr24,rr27,rr4]
                                                ·obtain hh47|hh47 := lt_or_ge ((r-e)/2) (160:ℤ)
                                                 ·linarith only[hh46,hh47,rr13,rr19,rr21,rr26,rr27,rr4]
                                                 ·obtain hh48|hh48 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (21:ℤ)
                                                  ·linarith only[bad,hh47,hh48,hh8,hh9,rr0,rr13,rr19,rr24,rr27,rr4]
                                                  ·obtain hh49|hh49 := lt_or_ge ((r-e)/2) (168:ℤ)
                                                   ·linarith only[hh48,hh49,rr13,rr19,rr21,rr26,rr27,rr4]
                                                   ·obtain hh50|hh50 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (22:ℤ)
                                                    ·linarith only[bad,hh49,hh50,hh8,hh9,rr0,rr13,rr19,rr24,rr27,rr4]
                                                    ·obtain hh51|hh51 := lt_or_ge ((r-e)/2) (176:ℤ)
                                                     ·linarith only[hh50,hh51,rr13,rr19,rr21,rr26,rr27,rr4]
                                                     ·obtain hh52|hh52 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (23:ℤ)
                                                      ·linarith only[bad,hh51,hh52,hh8,hh9,rr0,rr13,rr19,rr24,rr27,rr4]
                                                      ·obtain hh53|hh53 := lt_or_ge ((r-e)/2) (184:ℤ)
                                                       ·linarith only[hh52,hh53,rr13,rr19,rr21,rr26,rr27,rr4]
                                                       ·obtain hh54|hh54 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (24:ℤ)
                                                        ·linarith only[bad,hh53,hh54,hh8,hh9,rr0,rr13,rr19,rr24,rr27,rr4]
                                                        ·obtain hh55|hh55 := lt_or_ge ((r-e)/2) (192:ℤ)
                                                         ·linarith only[hh54,hh55,rr13,rr19,rr21,rr26,rr27,rr4]
                                                         ·obtain hh56|hh56 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (25:ℤ)
                                                          ·linarith only[bad,hh55,hh56,hh8,hh9,rr0,rr13,rr19,rr24,rr27,rr4]
                                                          ·obtain hh57|hh57 := lt_or_ge ((r-e)/2) (200:ℤ)
                                                           ·linarith only[hh56,hh57,rr13,rr19,rr21,rr26,rr27,rr4]
                                                           ·obtain hh58|hh58 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (26:ℤ)
                                                            ·linarith only[bad,hh57,hh58,hh8,hh9,rr0,rr13,rr19,rr24,rr27,rr4]
                                                            ·linarith only[bad,hh58,hh8,rr0,rr19,rr21,rr24,rr26,rr27,rr4]
           ·linarith only[bad,hh6,hh8,hh9,rr0,rr13,rr19,rr24,rr26,rr4]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr24,rr26,rr4,rr5]
      ·obtain hh5|hh5 := lt_or_ge e (1:ℤ)
       ·linarith only[bad,hh5,rr0,rr19,rr21,rr24,rr26,rr5,rr7]
       ·obtain hh6|hh6 := lt_or_ge k (1:ℤ)
        ·linarith only[hh3,hh5,hh6,rr1,rr13,rr17,rr24,rr7]
        ·linarith only[bad,hh3,hh6,rr0,rr13,rr17,rr19,rr24,rr26,rr4]
    ·obtain rr22|rr22 := rr22
     ·linarith only[bad,rr0,rr19,rr21,rr22,rr24,rr26,rr5,rr7]
     ·obtain rr17|rr17|rr17 := rr17
      ·obtain hh5|hh5 := lt_or_ge i (1:ℤ)
       ·obtain rr23|rr23|rr23 := rr23
        ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr23,rr24,rr26,rr7]
        ·linarith only[bad,hh5,rr12,rr17,rr19,rr21,rr23,rr24,rr26,rr7]
        ·obtain hh7|hh7 := lt_or_ge v (1:ℤ)
         ·linarith only[bad,hh7,rr0,rr12,rr17,rr19,rr22,rr23,rr24,rr26]
         ·obtain hh8|hh8 := lt_or_ge ((r-e)/2) (9:ℤ)
          ·linarith only[hh8,rr12,rr13,rr17,rr23,rr24]
          ·obtain rr18|rr18|rr18|rr18|rr18 := rr18
           ·linarith only[bad,hh8,rr0,rr13,rr18,rr19,rr2,rr23,rr24,rr7]
           ·linarith only[bad,rr0,rr11,rr12,rr18,rr19,rr2,rr23,rr24,rr7]
           ·linarith only[rr12,rr17,rr18]
           ·linarith only[rr12,rr17,rr18]
           ·obtain hh10|hh10 := lt_or_ge k (2:ℤ)
            ·linarith only[hh10,hh5,hh7,rr23,rr7]
            ·obtain hh11|hh11 := lt_or_ge w (0:ℤ)
             ·obtain hh12|hh12 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (2:ℤ)
              ·linarith only[bad,hh10,hh11,hh12,hh8,rr0,rr13,rr19,rr2,rr24,rr27]
              ·obtain hh13|hh13 := lt_or_ge ((r-e)/2) (17:ℤ)
               ·linarith only[hh12,hh13,rr13,rr19,rr23,rr24,rr26,rr27]
               ·obtain hh14|hh14 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (3:ℤ)
                ·linarith only[bad,hh10,hh11,hh13,hh14,rr0,rr13,rr19,rr2,rr24,rr27]
                ·obtain hh15|hh15 := lt_or_ge ((r-e)/2) (25:ℤ)
                 ·linarith only[hh14,hh15,rr13,rr19,rr23,rr24,rr26,rr27]
                 ·obtain hh16|hh16 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (4:ℤ)
                  ·linarith only[bad,hh10,hh11,hh15,hh16,rr0,rr13,rr19,rr2,rr24,rr27]
                  ·obtain hh17|hh17 := lt_or_ge ((r-e)/2) (33:ℤ)
                   ·linarith only[hh16,hh17,rr13,rr19,rr23,rr24,rr26,rr27]
                   ·obtain hh18|hh18 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (5:ℤ)
                    ·linarith only[bad,hh10,hh11,hh17,hh18,rr0,rr13,rr19,rr2,rr24,rr27]
                    ·obtain hh19|hh19 := lt_or_ge ((r-e)/2) (41:ℤ)
                     ·linarith only[hh18,hh19,rr13,rr19,rr23,rr24,rr26,rr27]
                     ·obtain hh20|hh20 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (6:ℤ)
                      ·linarith only[bad,hh10,hh11,hh19,hh20,rr0,rr13,rr19,rr2,rr24,rr27]
                      ·obtain hh21|hh21 := lt_or_ge ((r-e)/2) (49:ℤ)
                       ·linarith only[hh20,hh21,rr13,rr19,rr23,rr24,rr26,rr27]
                       ·obtain hh22|hh22 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (7:ℤ)
                        ·linarith only[bad,hh10,hh11,hh21,hh22,rr0,rr13,rr19,rr2,rr24,rr27]
                        ·obtain hh23|hh23 := lt_or_ge ((r-e)/2) (57:ℤ)
                         ·linarith only[hh22,hh23,rr13,rr19,rr23,rr24,rr26,rr27]
                         ·obtain hh24|hh24 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (8:ℤ)
                          ·linarith only[bad,hh10,hh11,hh23,hh24,rr0,rr13,rr19,rr2,rr24,rr27]
                          ·obtain hh25|hh25 := lt_or_ge ((r-e)/2) (65:ℤ)
                           ·linarith only[hh24,hh25,rr13,rr19,rr23,rr24,rr26,rr27]
                           ·obtain hh26|hh26 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (9:ℤ)
                            ·linarith only[bad,hh10,hh11,hh25,hh26,rr0,rr13,rr19,rr2,rr24,rr27]
                            ·obtain hh27|hh27 := lt_or_ge ((r-e)/2) (73:ℤ)
                             ·linarith only[hh26,hh27,rr13,rr19,rr23,rr24,rr26,rr27]
                             ·obtain hh28|hh28 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (10:ℤ)
                              ·linarith only[bad,hh10,hh11,hh27,hh28,rr0,rr13,rr19,rr2,rr24,rr27]
                              ·obtain hh29|hh29 := lt_or_ge ((r-e)/2) (81:ℤ)
                               ·linarith only[hh28,hh29,rr13,rr19,rr23,rr24,rr26,rr27]
                               ·obtain hh30|hh30 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (11:ℤ)
                                ·linarith only[bad,hh10,hh11,hh29,hh30,rr0,rr13,rr19,rr2,rr24,rr27]
                                ·obtain hh31|hh31 := lt_or_ge ((r-e)/2) (89:ℤ)
                                 ·linarith only[hh30,hh31,rr13,rr19,rr23,rr24,rr26,rr27]
                                 ·obtain hh32|hh32 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (12:ℤ)
                                  ·linarith only[bad,hh10,hh11,hh31,hh32,rr0,rr13,rr19,rr2,rr24,rr27]
                                  ·obtain hh33|hh33 := lt_or_ge ((r-e)/2) (97:ℤ)
                                   ·linarith only[hh32,hh33,rr13,rr19,rr23,rr24,rr26,rr27]
                                   ·obtain hh34|hh34 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (13:ℤ)
                                    ·linarith only[bad,hh10,hh11,hh33,hh34,rr0,rr13,rr19,rr2,rr24,rr27]
                                    ·obtain hh35|hh35 := lt_or_ge ((r-e)/2) (105:ℤ)
                                     ·linarith only[hh34,hh35,rr13,rr19,rr23,rr24,rr26,rr27]
                                     ·obtain hh36|hh36 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (14:ℤ)
                                      ·linarith only[bad,hh10,hh11,hh35,hh36,rr0,rr13,rr19,rr2,rr24,rr27]
                                      ·obtain hh37|hh37 := lt_or_ge ((r-e)/2) (113:ℤ)
                                       ·linarith only[hh36,hh37,rr13,rr19,rr23,rr24,rr26,rr27]
                                       ·obtain hh38|hh38 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (15:ℤ)
                                        ·linarith only[bad,hh10,hh11,hh37,hh38,rr0,rr13,rr19,rr2,rr24,rr27]
                                        ·obtain hh39|hh39 := lt_or_ge ((r-e)/2) (121:ℤ)
                                         ·linarith only[hh38,hh39,rr13,rr19,rr23,rr24,rr26,rr27]
                                         ·obtain hh40|hh40 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (16:ℤ)
                                          ·linarith only[bad,hh10,hh11,hh39,hh40,rr0,rr13,rr19,rr2,rr24,rr27]
                                          ·obtain hh41|hh41 := lt_or_ge ((r-e)/2) (129:ℤ)
                                           ·linarith only[hh40,hh41,rr13,rr19,rr23,rr24,rr26,rr27]
                                           ·obtain hh42|hh42 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (17:ℤ)
                                            ·linarith only[bad,hh10,hh11,hh41,hh42,rr0,rr13,rr19,rr2,rr24,rr27]
                                            ·obtain hh43|hh43 := lt_or_ge ((r-e)/2) (137:ℤ)
                                             ·linarith only[hh42,hh43,rr13,rr19,rr23,rr24,rr26,rr27]
                                             ·obtain hh44|hh44 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (18:ℤ)
                                              ·linarith only[bad,hh10,hh11,hh43,hh44,rr0,rr13,rr19,rr2,rr24,rr27]
                                              ·obtain hh45|hh45 := lt_or_ge ((r-e)/2) (145:ℤ)
                                               ·linarith only[hh44,hh45,rr13,rr19,rr23,rr24,rr26,rr27]
                                               ·obtain hh46|hh46 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (19:ℤ)
                                                ·linarith only[bad,hh10,hh11,hh45,hh46,rr0,rr13,rr19,rr2,rr24,rr27]
                                                ·obtain hh47|hh47 := lt_or_ge ((r-e)/2) (153:ℤ)
                                                 ·linarith only[hh46,hh47,rr13,rr19,rr23,rr24,rr26,rr27]
                                                 ·obtain hh48|hh48 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (20:ℤ)
                                                  ·linarith only[bad,hh10,hh11,hh47,hh48,rr0,rr13,rr19,rr2,rr24,rr27]
                                                  ·obtain hh49|hh49 := lt_or_ge ((r-e)/2) (161:ℤ)
                                                   ·linarith only[hh48,hh49,rr13,rr19,rr23,rr24,rr26,rr27]
                                                   ·obtain hh50|hh50 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (21:ℤ)
                                                    ·linarith only[bad,hh10,hh11,hh49,hh50,rr0,rr13,rr19,rr2,rr24,rr27]
                                                    ·obtain hh51|hh51 := lt_or_ge ((r-e)/2) (169:ℤ)
                                                     ·linarith only[hh50,hh51,rr13,rr19,rr23,rr24,rr26,rr27]
                                                     ·obtain hh52|hh52 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (22:ℤ)
                                                      ·linarith only[bad,hh10,hh11,hh51,hh52,rr0,rr13,rr19,rr2,rr24,rr27]
                                                      ·obtain hh53|hh53 := lt_or_ge ((r-e)/2) (177:ℤ)
                                                       ·linarith only[hh52,hh53,rr13,rr19,rr23,rr24,rr26,rr27]
                                                       ·obtain hh54|hh54 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (23:ℤ)
                                                        ·linarith only[bad,hh10,hh11,hh53,hh54,rr0,rr13,rr19,rr2,rr24,rr27]
                                                        ·obtain hh55|hh55 := lt_or_ge ((r-e)/2) (185:ℤ)
                                                         ·linarith only[hh54,hh55,rr13,rr19,rr23,rr24,rr26,rr27]
                                                         ·obtain hh56|hh56 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (24:ℤ)
                                                          ·linarith only[bad,hh10,hh11,hh55,hh56,rr0,rr13,rr19,rr2,rr24,rr27]
                                                          ·obtain hh57|hh57 := lt_or_ge ((r-e)/2) (193:ℤ)
                                                           ·linarith only[hh56,hh57,rr13,rr19,rr23,rr24,rr26,rr27]
                                                           ·obtain hh58|hh58 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (25:ℤ)
                                                            ·linarith only[bad,hh10,hh11,hh57,hh58,rr0,rr13,rr19,rr2,rr24,rr27]
                                                            ·obtain hh59|hh59 := lt_or_ge ((r-e)/2) (201:ℤ)
                                                             ·linarith only[hh58,hh59,rr13,rr19,rr23,rr24,rr26,rr27]
                                                             ·obtain hh60|hh60 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (26:ℤ)
                                                              ·linarith only[bad,hh10,hh11,hh59,hh60,rr0,rr13,rr19,rr2,rr24,rr27]
                                                              ·linarith only[bad,hh10,hh60,rr0,rr19,rr2,rr23,rr24,rr26,rr27]
             ·linarith only[bad,hh10,hh11,hh8,rr13,rr19,rr2,rr24,rr26,rr7]
       ·linarith only[bad,hh5,rr12,rr17,rr19,rr2,rr21,rr22,rr24,rr26]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr20,rr22,rr24,rr26]
      ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr24,rr26,rr7]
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
  obtain hh0|hh0 := lt_or_ge ((r-e)/2) (0:ℤ)
  ·linarith only[hh0,rr13,rr4,rr5]
  ·obtain hh1|hh1 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (1:ℤ)
   ·obtain rr23|rr23 := rr23
    ·obtain hh3|hh3 := lt_or_ge e (1:ℤ)
     ·linarith only[bad,hh1,hh3,rr12,rr19,rr21,rr22,rr23,rr24,rr5,rr7]
     ·obtain hh4|hh4 := lt_or_ge k (0:ℤ)
      ·linarith only[hh0,hh3,hh4,rr1,rr13,rr2,rr21,rr7]
      ·obtain hh5|hh5 := lt_or_ge i (1:ℤ)
       ·obtain hh6|hh6 := lt_or_ge k (1:ℤ)
        ·linarith only[hh0,hh3,hh5,hh6,rr1,rr13,rr21,rr7]
        ·linarith only[bad,hh0,hh1,hh6,rr0,rr12,rr13,rr19,rr21,rr23,rr24,rr4]
       ·linarith only[bad,hh0,hh1,hh4,hh5,rr12,rr13,rr19,rr21,rr23,rr24,rr4]
    ·obtain hh3|hh3 := lt_or_ge i (1:ℤ)
     ·obtain hh4|hh4 := lt_or_ge v (1:ℤ)
      ·linarith only[bad,hh1,hh4,rr0,rr12,rr19,rr21,rr23,rr24,rr4,rr7]
      ·obtain hh5|hh5 := lt_or_ge ((r-e)/2) (1:ℤ)
       ·linarith only[hh5,rr13,rr23,rr4]
       ·obtain hh6|hh6 := lt_or_ge k (3:ℤ)
        ·linarith only[hh3,hh4,hh5,hh6,rr13,rr20,rr21,rr7]
        ·linarith only[bad,hh1,hh5,hh6,rr0,rr12,rr13,rr19,rr20,rr21,rr24,rr4]
     ·linarith only[bad,hh1,hh3,rr12,rr19,rr2,rr21,rr23,rr24,rr4,rr7]
   ·obtain hh2|hh2 := lt_or_ge i (1:ℤ)
    ·obtain hh3|hh3 := lt_or_ge v (1:ℤ)
     ·linarith only[bad,hh1,hh2,hh3,rr12,rr19,rr21,rr22,rr24,rr4,rr7]
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (8:ℤ)
      ·linarith only[hh1,hh2,hh4,rr13,rr22,rr24,rr4]
      ·obtain hh5|hh5 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (2:ℤ)
       ·linarith only[bad,hh4,hh5,rr0,rr12,rr13,rr19,rr2,rr21,rr24,rr4,rr7]
       ·linarith only[bad,hh5,rr0,rr12,rr19,rr2,rr21,rr22,rr24,rr4,rr7]
    ·linarith only[bad,hh1,hh2,rr12,rr19,rr2,rr21,rr22,rr24,rr4,rr7]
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
  obtain rr32|rr32|rr32 := rr32
  ·linarith only[bad,rr0,rr10,rr12,rr19,rr2,rr21,rr22,rr32,rr4,rr7]
  ·linarith only[bad,rr0,rr10,rr11,rr12,rr19,rr2,rr21,rr32,rr4,rr7]
  ·obtain rr36|rr36 := rr36
   ·obtain rr24|rr24 := rr24
    ·linarith only[bad,rr0,rr11,rr12,rr22,rr23,rr24,rr32,rr36,rr4]
    ·linarith only[bad,rr0,rr11,rr12,rr21,rr22,rr23,rr24,rr32,rr36,rr4]
   ·linarith only[bad,rr0,rr10,rr11,rr12,rr2,rr21,rr22,rr36,rr4,rr7]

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
  obtain rr21|rr21 := rr21
  ·obtain rr26|rr26 := rr26
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr17|rr17|rr17 := rr17
      ·linarith only[bad,rr12,rr17,rr19,rr21,rr24,rr26,rr4,rr6,rr7]
      ·obtain rr25|rr25|rr25|rr25|rr25 := rr25
       ·linarith only[bad,hh3,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr25,rr26]
       ·obtain hh6|hh6 := lt_or_ge ((r-e)/2) (1:ℤ)
        ·linarith only[hh6,rr13,rr25,rr4]
        ·linarith only[bad,hh6,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr4]
       ·linarith only[bad,hh3,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr25,rr26]
       ·obtain hh6|hh6 := lt_or_ge ((r-e)/2) (1:ℤ)
        ·linarith only[hh6,rr1,rr13,rr20,rr24,rr25,rr4]
        ·linarith only[bad,hh6,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr4]
       ·linarith only[rr1,rr12,rr17,rr20,rr24,rr25]
      ·obtain hh5|hh5 := lt_or_ge e (1:ℤ)
       ·linarith only[bad,hh5,rr17,rr19,rr21,rr24,rr26,rr5,rr7]
       ·obtain hh6|hh6 := lt_or_ge k (1:ℤ)
        ·linarith only[hh3,hh5,hh6,rr1,rr13,rr17,rr24,rr7]
        ·linarith only[bad,hh3,hh6,rr0,rr13,rr17,rr19,rr24,rr26,rr4]
    ·obtain rr17|rr17|rr17 := rr17
     ·linarith only[bad,rr12,rr17,rr19,rr2,rr21,rr24,rr26,rr6,rr7]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr22,rr24,rr26,rr5]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr22,rr24,rr26]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr17,rr19,rr21,rr22,rr24,rr26,rr5,rr7]
      ·linarith only[bad,rr17,rr19,rr2,rr21,rr22,rr24,rr26,rr7]
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr17|rr17|rr17 := rr17
      ·obtain hh5|hh5 := lt_or_ge ((r-e)/2) (8:ℤ)
       ·linarith only[hh5,rr1,rr12,rr13,rr17,rr21,rr24,rr4,rr6]
       ·obtain hh6|hh6 := lt_or_ge e (1:ℤ)
        ·linarith only[bad,hh5,hh6,rr13,rr19,rr21,rr24,rr26,rr6,rr7]
        ·obtain rr18|rr18|rr18|rr18|rr18 := rr18
         ·linarith only[bad,hh5,rr12,rr13,rr17,rr18,rr19,rr21,rr24,rr4,rr7]
         ·linarith only[bad,rr11,rr12,rr18,rr19,rr21,rr24,rr4,rr6,rr7]
         ·linarith only[rr12,rr17,rr18]
         ·linarith only[rr12,rr17,rr18]
         ·obtain hh8|hh8 := lt_or_ge k (1:ℤ)
          ·obtain hh9|hh9 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (1:ℤ)
           ·linarith only[bad,hh5,hh8,hh9,rr13,rr21,rr24,rr27,rr4,rr7]
           ·obtain hh10|hh10 := lt_or_ge ((r-(2:ℤ)^l-e)/2) (0:ℤ)
            ·linarith only[hh10,rr1,rr17,rr21,rr24,rr28,rr4,rr6]
            ·linarith only[hh10,hh6,hh8,rr1,rr18,rr24,rr28,rr7]
          ·linarith only[bad,hh5,hh8,rr0,rr13,rr19,rr21,rr24,rr26,rr4]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr24,rr26,rr4,rr5]
      ·obtain hh5|hh5 := lt_or_ge e (1:ℤ)
       ·linarith only[bad,hh5,rr17,rr19,rr21,rr24,rr26,rr5,rr7]
       ·obtain hh6|hh6 := lt_or_ge k (1:ℤ)
        ·linarith only[hh3,hh5,hh6,rr1,rr13,rr17,rr24,rr7]
        ·linarith only[bad,hh3,hh6,rr0,rr13,rr19,rr21,rr24,rr26,rr4]
    ·obtain rr17|rr17|rr17 := rr17
     ·obtain hh4|hh4 := lt_or_ge i (1:ℤ)
      ·linarith only[bad,hh4,rr12,rr17,rr19,rr21,rr24,rr26,rr6,rr7]
      ·linarith only[bad,hh4,rr12,rr17,rr19,rr2,rr21,rr24,rr26,rr6]
     ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr20,rr21,rr24,rr26]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr17,rr19,rr21,rr22,rr24,rr26,rr5,rr7]
      ·linarith only[bad,rr17,rr19,rr2,rr21,rr22,rr24,rr26,rr7]
  ·obtain rr26|rr26 := rr26
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr17|rr17|rr17 := rr17
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr24,rr26,rr4,rr7]
      ·obtain rr25|rr25|rr25|rr25|rr25 := rr25
       ·linarith only[bad,hh3,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr25,rr26]
       ·obtain hh6|hh6 := lt_or_ge ((r-e)/2) (1:ℤ)
        ·linarith only[hh6,rr13,rr25,rr4]
        ·linarith only[bad,hh6,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr4]
       ·linarith only[bad,hh3,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr25,rr26]
       ·obtain hh6|hh6 := lt_or_ge ((r-e)/2) (1:ℤ)
        ·linarith only[hh6,rr1,rr13,rr20,rr24,rr25,rr4]
        ·linarith only[bad,hh6,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr4]
       ·linarith only[rr1,rr12,rr17,rr20,rr24,rr25]
      ·obtain hh5|hh5 := lt_or_ge e (1:ℤ)
       ·linarith only[bad,hh5,rr0,rr17,rr19,rr24,rr26,rr5,rr7]
       ·obtain hh6|hh6 := lt_or_ge k (1:ℤ)
        ·linarith only[hh3,hh5,hh6,rr1,rr13,rr17,rr24,rr7]
        ·linarith only[bad,hh3,hh6,rr0,rr13,rr17,rr19,rr24,rr26,rr4]
    ·obtain rr17|rr17|rr17 := rr17
     ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr21,rr24,rr26,rr7]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr22,rr24,rr26,rr5]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr22,rr24,rr26]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr0,rr17,rr19,rr22,rr24,rr26,rr5,rr7]
      ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr24,rr26,rr7]
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr17|rr17|rr17 := rr17
      ·obtain hh5|hh5 := lt_or_ge e (1:ℤ)
       ·linarith only[bad,hh5,rr0,rr12,rr17,rr19,rr21,rr24,rr26,rr7]
       ·obtain hh6|hh6 := lt_or_ge ((r-e)/2) (8:ℤ)
        ·linarith only[hh6,rr12,rr13,rr17,rr21,rr4]
        ·obtain rr18|rr18|rr18|rr18|rr18 := rr18
         ·linarith only[bad,hh6,rr0,rr13,rr18,rr19,rr21,rr24,rr4,rr7]
         ·linarith only[bad,rr0,rr11,rr12,rr18,rr19,rr21,rr24,rr4,rr7]
         ·linarith only[rr12,rr17,rr18]
         ·linarith only[rr12,rr17,rr18]
         ·obtain hh8|hh8 := lt_or_ge k (1:ℤ)
          ·obtain hh9|hh9 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (1:ℤ)
           ·linarith only[bad,hh6,hh8,hh9,rr13,rr21,rr24,rr27,rr4,rr7]
           ·obtain hh10|hh10 := lt_or_ge ((r-(2:ℤ)^l-e)/2) (0:ℤ)
            ·linarith only[hh10,rr17,rr21,rr28,rr4]
            ·linarith only[hh10,hh5,hh8,rr1,rr18,rr24,rr28,rr7]
          ·obtain hh9|hh9 := lt_or_ge w (0:ℤ)
           ·obtain hh10|hh10 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (2:ℤ)
            ·linarith only[bad,hh10,hh6,hh8,hh9,rr0,rr13,rr24,rr27,rr4]
            ·obtain hh11|hh11 := lt_or_ge ((r-e)/2) (16:ℤ)
             ·linarith only[hh10,hh11,rr13,rr19,rr21,rr26,rr27,rr4]
             ·obtain hh12|hh12 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (3:ℤ)
              ·linarith only[bad,hh11,hh12,hh8,hh9,rr0,rr13,rr24,rr27,rr4]
              ·obtain hh13|hh13 := lt_or_ge ((r-e)/2) (24:ℤ)
               ·linarith only[hh12,hh13,rr13,rr19,rr21,rr26,rr27,rr4]
               ·obtain hh14|hh14 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (4:ℤ)
                ·linarith only[bad,hh13,hh14,hh8,hh9,rr0,rr13,rr24,rr27,rr4]
                ·obtain hh15|hh15 := lt_or_ge ((r-e)/2) (32:ℤ)
                 ·linarith only[hh14,hh15,rr13,rr19,rr21,rr26,rr27,rr4]
                 ·obtain hh16|hh16 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (5:ℤ)
                  ·linarith only[bad,hh15,hh16,hh8,hh9,rr0,rr13,rr24,rr27,rr4]
                  ·obtain hh17|hh17 := lt_or_ge ((r-e)/2) (40:ℤ)
                   ·linarith only[hh16,hh17,rr13,rr19,rr21,rr26,rr27,rr4]
                   ·obtain hh18|hh18 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (6:ℤ)
                    ·linarith only[bad,hh17,hh18,hh8,hh9,rr0,rr13,rr24,rr27,rr4]
                    ·obtain hh19|hh19 := lt_or_ge ((r-e)/2) (48:ℤ)
                     ·linarith only[hh18,hh19,rr13,rr19,rr21,rr26,rr27,rr4]
                     ·obtain hh20|hh20 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (7:ℤ)
                      ·linarith only[bad,hh19,hh20,hh8,hh9,rr0,rr13,rr24,rr27,rr4]
                      ·obtain hh21|hh21 := lt_or_ge ((r-e)/2) (56:ℤ)
                       ·linarith only[hh20,hh21,rr13,rr19,rr21,rr26,rr27,rr4]
                       ·obtain hh22|hh22 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (8:ℤ)
                        ·linarith only[bad,hh21,hh22,hh8,hh9,rr0,rr13,rr24,rr27,rr4]
                        ·obtain hh23|hh23 := lt_or_ge ((r-e)/2) (64:ℤ)
                         ·linarith only[hh22,hh23,rr13,rr19,rr21,rr26,rr27,rr4]
                         ·obtain hh24|hh24 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (9:ℤ)
                          ·linarith only[bad,hh23,hh24,hh8,hh9,rr0,rr13,rr24,rr27,rr4]
                          ·obtain hh25|hh25 := lt_or_ge ((r-e)/2) (72:ℤ)
                           ·linarith only[hh24,hh25,rr13,rr19,rr21,rr26,rr27,rr4]
                           ·obtain hh26|hh26 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (10:ℤ)
                            ·linarith only[bad,hh25,hh26,hh8,hh9,rr0,rr13,rr24,rr27,rr4]
                            ·obtain hh27|hh27 := lt_or_ge ((r-e)/2) (80:ℤ)
                             ·linarith only[hh26,hh27,rr13,rr19,rr21,rr26,rr27,rr4]
                             ·obtain hh28|hh28 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (11:ℤ)
                              ·linarith only[bad,hh27,hh28,hh8,hh9,rr0,rr13,rr24,rr27,rr4]
                              ·obtain hh29|hh29 := lt_or_ge ((r-e)/2) (88:ℤ)
                               ·linarith only[hh28,hh29,rr13,rr19,rr21,rr26,rr27,rr4]
                               ·obtain hh30|hh30 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (12:ℤ)
                                ·linarith only[bad,hh29,hh30,hh8,hh9,rr0,rr13,rr24,rr27,rr4]
                                ·obtain hh31|hh31 := lt_or_ge ((r-e)/2) (96:ℤ)
                                 ·linarith only[hh30,hh31,rr13,rr19,rr21,rr26,rr27,rr4]
                                 ·obtain hh32|hh32 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (13:ℤ)
                                  ·linarith only[bad,hh31,hh32,hh8,hh9,rr0,rr13,rr24,rr27,rr4]
                                  ·obtain hh33|hh33 := lt_or_ge ((r-e)/2) (104:ℤ)
                                   ·linarith only[hh32,hh33,rr13,rr19,rr21,rr26,rr27,rr4]
                                   ·obtain hh34|hh34 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (14:ℤ)
                                    ·linarith only[bad,hh33,hh34,hh8,hh9,rr0,rr13,rr24,rr27,rr4]
                                    ·obtain hh35|hh35 := lt_or_ge ((r-e)/2) (112:ℤ)
                                     ·linarith only[hh34,hh35,rr13,rr19,rr21,rr26,rr27,rr4]
                                     ·obtain hh36|hh36 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (15:ℤ)
                                      ·linarith only[bad,hh35,hh36,hh8,hh9,rr0,rr13,rr24,rr27,rr4]
                                      ·obtain hh37|hh37 := lt_or_ge ((r-e)/2) (120:ℤ)
                                       ·linarith only[hh36,hh37,rr13,rr19,rr21,rr26,rr27,rr4]
                                       ·obtain hh38|hh38 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (16:ℤ)
                                        ·linarith only[bad,hh37,hh38,hh8,hh9,rr0,rr13,rr24,rr27,rr4]
                                        ·obtain hh39|hh39 := lt_or_ge ((r-e)/2) (128:ℤ)
                                         ·linarith only[hh38,hh39,rr13,rr19,rr21,rr26,rr27,rr4]
                                         ·obtain hh40|hh40 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (17:ℤ)
                                          ·linarith only[bad,hh39,hh40,hh8,hh9,rr0,rr13,rr24,rr27,rr4]
                                          ·obtain hh41|hh41 := lt_or_ge ((r-e)/2) (136:ℤ)
                                           ·linarith only[hh40,hh41,rr13,rr19,rr21,rr26,rr27,rr4]
                                           ·obtain hh42|hh42 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (18:ℤ)
                                            ·linarith only[bad,hh41,hh42,hh8,hh9,rr0,rr13,rr24,rr27,rr4]
                                            ·obtain hh43|hh43 := lt_or_ge ((r-e)/2) (144:ℤ)
                                             ·linarith only[hh42,hh43,rr13,rr19,rr21,rr26,rr27,rr4]
                                             ·obtain hh44|hh44 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (19:ℤ)
                                              ·linarith only[bad,hh43,hh44,hh8,hh9,rr0,rr13,rr24,rr27,rr4]
                                              ·obtain hh45|hh45 := lt_or_ge ((r-e)/2) (152:ℤ)
                                               ·linarith only[hh44,hh45,rr13,rr19,rr21,rr26,rr27,rr4]
                                               ·obtain hh46|hh46 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (20:ℤ)
                                                ·linarith only[bad,hh45,hh46,hh8,hh9,rr0,rr13,rr24,rr27,rr4]
                                                ·obtain hh47|hh47 := lt_or_ge ((r-e)/2) (160:ℤ)
                                                 ·linarith only[hh46,hh47,rr13,rr19,rr21,rr26,rr27,rr4]
                                                 ·obtain hh48|hh48 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (21:ℤ)
                                                  ·linarith only[bad,hh47,hh48,hh8,hh9,rr0,rr13,rr24,rr27,rr4]
                                                  ·obtain hh49|hh49 := lt_or_ge ((r-e)/2) (168:ℤ)
                                                   ·linarith only[hh48,hh49,rr13,rr19,rr21,rr26,rr27,rr4]
                                                   ·obtain hh50|hh50 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (22:ℤ)
                                                    ·linarith only[bad,hh49,hh50,hh8,hh9,rr0,rr13,rr24,rr27,rr4]
                                                    ·obtain hh51|hh51 := lt_or_ge ((r-e)/2) (176:ℤ)
                                                     ·linarith only[hh50,hh51,rr13,rr19,rr21,rr26,rr27,rr4]
                                                     ·obtain hh52|hh52 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (23:ℤ)
                                                      ·linarith only[bad,hh51,hh52,hh8,hh9,rr0,rr13,rr24,rr27,rr4]
                                                      ·obtain hh53|hh53 := lt_or_ge ((r-e)/2) (184:ℤ)
                                                       ·linarith only[hh52,hh53,rr13,rr19,rr21,rr26,rr27,rr4]
                                                       ·obtain hh54|hh54 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (24:ℤ)
                                                        ·linarith only[bad,hh53,hh54,hh8,hh9,rr0,rr13,rr24,rr27,rr4]
                                                        ·obtain hh55|hh55 := lt_or_ge ((r-e)/2) (192:ℤ)
                                                         ·linarith only[hh54,hh55,rr13,rr19,rr21,rr26,rr27,rr4]
                                                         ·obtain hh56|hh56 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (25:ℤ)
                                                          ·linarith only[bad,hh55,hh56,hh8,hh9,rr0,rr13,rr24,rr27,rr4]
                                                          ·obtain hh57|hh57 := lt_or_ge ((r-e)/2) (200:ℤ)
                                                           ·linarith only[hh56,hh57,rr13,rr19,rr21,rr26,rr27,rr4]
                                                           ·obtain hh58|hh58 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (26:ℤ)
                                                            ·linarith only[bad,hh57,hh58,hh8,hh9,rr0,rr13,rr24,rr27,rr4]
                                                            ·linarith only[bad,hh58,hh8,rr0,rr19,rr21,rr24,rr26,rr27,rr4]
           ·linarith only[bad,hh6,hh8,hh9,rr0,rr13,rr19,rr24,rr26,rr4]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr24,rr26,rr4,rr5]
      ·obtain hh5|hh5 := lt_or_ge e (1:ℤ)
       ·linarith only[bad,hh5,rr0,rr19,rr21,rr24,rr26,rr5,rr7]
       ·obtain hh6|hh6 := lt_or_ge k (1:ℤ)
        ·linarith only[hh3,hh5,hh6,rr1,rr13,rr17,rr24,rr7]
        ·linarith only[bad,hh3,hh6,rr0,rr13,rr17,rr19,rr24,rr26,rr4]
    ·obtain rr22|rr22 := rr22
     ·linarith only[bad,rr0,rr19,rr21,rr22,rr24,rr26,rr5,rr7]
     ·obtain rr17|rr17|rr17 := rr17
      ·obtain hh5|hh5 := lt_or_ge i (1:ℤ)
       ·obtain rr23|rr23|rr23 := rr23
        ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr23,rr24,rr26,rr7]
        ·linarith only[bad,hh5,rr12,rr17,rr19,rr21,rr23,rr24,rr26,rr7]
        ·obtain hh7|hh7 := lt_or_ge v (1:ℤ)
         ·linarith only[bad,hh7,rr0,rr12,rr17,rr19,rr22,rr23,rr24,rr26]
         ·obtain hh8|hh8 := lt_or_ge ((r-e)/2) (9:ℤ)
          ·linarith only[hh8,rr12,rr13,rr17,rr23,rr24]
          ·obtain rr18|rr18|rr18|rr18|rr18 := rr18
           ·linarith only[bad,hh8,rr0,rr13,rr18,rr19,rr2,rr23,rr24,rr7]
           ·linarith only[bad,rr0,rr11,rr12,rr18,rr19,rr2,rr23,rr24,rr7]
           ·linarith only[rr12,rr17,rr18]
           ·linarith only[rr12,rr17,rr18]
           ·obtain hh10|hh10 := lt_or_ge k (2:ℤ)
            ·linarith only[hh10,hh5,hh7,rr23,rr7]
            ·obtain hh11|hh11 := lt_or_ge w (0:ℤ)
             ·obtain hh12|hh12 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (2:ℤ)
              ·linarith only[bad,hh10,hh11,hh12,hh8,rr0,rr13,rr2,rr24,rr27]
              ·obtain hh13|hh13 := lt_or_ge ((r-e)/2) (17:ℤ)
               ·linarith only[hh12,hh13,rr13,rr19,rr23,rr24,rr26,rr27]
               ·obtain hh14|hh14 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (3:ℤ)
                ·linarith only[bad,hh10,hh11,hh13,hh14,rr0,rr13,rr2,rr24,rr27]
                ·obtain hh15|hh15 := lt_or_ge ((r-e)/2) (25:ℤ)
                 ·linarith only[hh14,hh15,rr13,rr19,rr23,rr24,rr26,rr27]
                 ·obtain hh16|hh16 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (4:ℤ)
                  ·linarith only[bad,hh10,hh11,hh15,hh16,rr0,rr13,rr2,rr24,rr27]
                  ·obtain hh17|hh17 := lt_or_ge ((r-e)/2) (33:ℤ)
                   ·linarith only[hh16,hh17,rr13,rr19,rr23,rr24,rr26,rr27]
                   ·obtain hh18|hh18 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (5:ℤ)
                    ·linarith only[bad,hh10,hh11,hh17,hh18,rr0,rr13,rr2,rr24,rr27]
                    ·obtain hh19|hh19 := lt_or_ge ((r-e)/2) (41:ℤ)
                     ·linarith only[hh18,hh19,rr13,rr19,rr23,rr24,rr26,rr27]
                     ·obtain hh20|hh20 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (6:ℤ)
                      ·linarith only[bad,hh10,hh11,hh19,hh20,rr0,rr13,rr2,rr24,rr27]
                      ·obtain hh21|hh21 := lt_or_ge ((r-e)/2) (49:ℤ)
                       ·linarith only[hh20,hh21,rr13,rr19,rr23,rr24,rr26,rr27]
                       ·obtain hh22|hh22 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (7:ℤ)
                        ·linarith only[bad,hh10,hh11,hh21,hh22,rr0,rr13,rr2,rr24,rr27]
                        ·obtain hh23|hh23 := lt_or_ge ((r-e)/2) (57:ℤ)
                         ·linarith only[hh22,hh23,rr13,rr19,rr23,rr24,rr26,rr27]
                         ·obtain hh24|hh24 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (8:ℤ)
                          ·linarith only[bad,hh10,hh11,hh23,hh24,rr0,rr13,rr2,rr24,rr27]
                          ·obtain hh25|hh25 := lt_or_ge ((r-e)/2) (65:ℤ)
                           ·linarith only[hh24,hh25,rr13,rr19,rr23,rr24,rr26,rr27]
                           ·obtain hh26|hh26 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (9:ℤ)
                            ·linarith only[bad,hh10,hh11,hh25,hh26,rr0,rr13,rr2,rr24,rr27]
                            ·obtain hh27|hh27 := lt_or_ge ((r-e)/2) (73:ℤ)
                             ·linarith only[hh26,hh27,rr13,rr19,rr23,rr24,rr26,rr27]
                             ·obtain hh28|hh28 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (10:ℤ)
                              ·linarith only[bad,hh10,hh11,hh27,hh28,rr0,rr13,rr2,rr24,rr27]
                              ·obtain hh29|hh29 := lt_or_ge ((r-e)/2) (81:ℤ)
                               ·linarith only[hh28,hh29,rr13,rr19,rr23,rr24,rr26,rr27]
                               ·obtain hh30|hh30 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (11:ℤ)
                                ·linarith only[bad,hh10,hh11,hh29,hh30,rr0,rr13,rr2,rr24,rr27]
                                ·obtain hh31|hh31 := lt_or_ge ((r-e)/2) (89:ℤ)
                                 ·linarith only[hh30,hh31,rr13,rr19,rr23,rr24,rr26,rr27]
                                 ·obtain hh32|hh32 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (12:ℤ)
                                  ·linarith only[bad,hh10,hh11,hh31,hh32,rr0,rr13,rr2,rr24,rr27]
                                  ·obtain hh33|hh33 := lt_or_ge ((r-e)/2) (97:ℤ)
                                   ·linarith only[hh32,hh33,rr13,rr19,rr23,rr24,rr26,rr27]
                                   ·obtain hh34|hh34 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (13:ℤ)
                                    ·linarith only[bad,hh10,hh11,hh33,hh34,rr0,rr13,rr2,rr24,rr27]
                                    ·obtain hh35|hh35 := lt_or_ge ((r-e)/2) (105:ℤ)
                                     ·linarith only[hh34,hh35,rr13,rr19,rr23,rr24,rr26,rr27]
                                     ·obtain hh36|hh36 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (14:ℤ)
                                      ·linarith only[bad,hh10,hh11,hh35,hh36,rr0,rr13,rr2,rr24,rr27]
                                      ·obtain hh37|hh37 := lt_or_ge ((r-e)/2) (113:ℤ)
                                       ·linarith only[hh36,hh37,rr13,rr19,rr23,rr24,rr26,rr27]
                                       ·obtain hh38|hh38 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (15:ℤ)
                                        ·linarith only[bad,hh10,hh11,hh37,hh38,rr0,rr13,rr2,rr24,rr27]
                                        ·obtain hh39|hh39 := lt_or_ge ((r-e)/2) (121:ℤ)
                                         ·linarith only[hh38,hh39,rr13,rr19,rr23,rr24,rr26,rr27]
                                         ·obtain hh40|hh40 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (16:ℤ)
                                          ·linarith only[bad,hh10,hh11,hh39,hh40,rr0,rr13,rr2,rr24,rr27]
                                          ·obtain hh41|hh41 := lt_or_ge ((r-e)/2) (129:ℤ)
                                           ·linarith only[hh40,hh41,rr13,rr19,rr23,rr24,rr26,rr27]
                                           ·obtain hh42|hh42 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (17:ℤ)
                                            ·linarith only[bad,hh10,hh11,hh41,hh42,rr0,rr13,rr2,rr24,rr27]
                                            ·obtain hh43|hh43 := lt_or_ge ((r-e)/2) (137:ℤ)
                                             ·linarith only[hh42,hh43,rr13,rr19,rr23,rr24,rr26,rr27]
                                             ·obtain hh44|hh44 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (18:ℤ)
                                              ·linarith only[bad,hh10,hh11,hh43,hh44,rr0,rr13,rr2,rr24,rr27]
                                              ·obtain hh45|hh45 := lt_or_ge ((r-e)/2) (145:ℤ)
                                               ·linarith only[hh44,hh45,rr13,rr19,rr23,rr24,rr26,rr27]
                                               ·obtain hh46|hh46 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (19:ℤ)
                                                ·linarith only[bad,hh10,hh11,hh45,hh46,rr0,rr13,rr2,rr24,rr27]
                                                ·obtain hh47|hh47 := lt_or_ge ((r-e)/2) (153:ℤ)
                                                 ·linarith only[hh46,hh47,rr13,rr19,rr23,rr24,rr26,rr27]
                                                 ·obtain hh48|hh48 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (20:ℤ)
                                                  ·linarith only[bad,hh10,hh11,hh47,hh48,rr0,rr13,rr2,rr24,rr27]
                                                  ·obtain hh49|hh49 := lt_or_ge ((r-e)/2) (161:ℤ)
                                                   ·linarith only[hh48,hh49,rr13,rr19,rr23,rr24,rr26,rr27]
                                                   ·obtain hh50|hh50 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (21:ℤ)
                                                    ·linarith only[bad,hh10,hh11,hh49,hh50,rr0,rr13,rr2,rr24,rr27]
                                                    ·obtain hh51|hh51 := lt_or_ge ((r-e)/2) (169:ℤ)
                                                     ·linarith only[hh50,hh51,rr13,rr19,rr23,rr24,rr26,rr27]
                                                     ·obtain hh52|hh52 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (22:ℤ)
                                                      ·linarith only[bad,hh10,hh11,hh51,hh52,rr0,rr13,rr2,rr24,rr27]
                                                      ·obtain hh53|hh53 := lt_or_ge ((r-e)/2) (177:ℤ)
                                                       ·linarith only[hh52,hh53,rr13,rr19,rr23,rr24,rr26,rr27]
                                                       ·obtain hh54|hh54 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (23:ℤ)
                                                        ·linarith only[bad,hh10,hh11,hh53,hh54,rr0,rr13,rr2,rr24,rr27]
                                                        ·obtain hh55|hh55 := lt_or_ge ((r-e)/2) (185:ℤ)
                                                         ·linarith only[hh54,hh55,rr13,rr19,rr23,rr24,rr26,rr27]
                                                         ·obtain hh56|hh56 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (24:ℤ)
                                                          ·linarith only[bad,hh10,hh11,hh55,hh56,rr0,rr13,rr2,rr24,rr27]
                                                          ·obtain hh57|hh57 := lt_or_ge ((r-e)/2) (193:ℤ)
                                                           ·linarith only[hh56,hh57,rr13,rr19,rr23,rr24,rr26,rr27]
                                                           ·obtain hh58|hh58 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (25:ℤ)
                                                            ·linarith only[bad,hh10,hh11,hh57,hh58,rr0,rr13,rr2,rr24,rr27]
                                                            ·obtain hh59|hh59 := lt_or_ge ((r-e)/2) (201:ℤ)
                                                             ·linarith only[hh58,hh59,rr13,rr19,rr23,rr24,rr26,rr27]
                                                             ·obtain hh60|hh60 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (26:ℤ)
                                                              ·linarith only[bad,hh10,hh11,hh59,hh60,rr0,rr13,rr2,rr24,rr27]
                                                              ·linarith only[bad,hh10,hh60,rr0,rr19,rr2,rr23,rr24,rr26,rr27]
             ·linarith only[bad,hh10,hh11,hh8,rr13,rr19,rr2,rr24,rr26,rr7]
       ·linarith only[bad,hh5,rr12,rr17,rr19,rr2,rr21,rr22,rr24,rr26]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr20,rr22,rr24,rr26]
      ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr24,rr26,rr7]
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
  obtain hh0|hh0 := lt_or_ge ((r-e)/2) (0:ℤ)
  ·linarith only[hh0,rr13,rr4,rr5]
  ·obtain hh1|hh1 := lt_or_ge e (1:ℤ)
   ·linarith only[bad,hh1,rr0,rr20,rr21,rr22,rr5,rr7]
   ·obtain hh2|hh2 := lt_or_ge k (0:ℤ)
    ·linarith only[hh0,hh1,hh2,rr1,rr13,rr2,rr21,rr7]
    ·obtain rr23|rr23 := rr23
     ·obtain hh4|hh4 := lt_or_ge i (1:ℤ)
      ·obtain hh5|hh5 := lt_or_ge k (1:ℤ)
       ·linarith only[hh0,hh1,hh4,hh5,rr1,rr13,rr21,rr7]
       ·obtain hh6|hh6 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (1:ℤ)
        ·linarith only[bad,hh0,hh5,hh6,rr0,rr13,rr21,rr23,rr24,rr4]
        ·linarith only[bad,hh6,rr0,rr21,rr22,rr23,rr24,rr4,rr7]
      ·obtain hh5|hh5 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (1:ℤ)
       ·linarith only[bad,hh0,hh2,hh4,hh5,rr13,rr21,rr23,rr24,rr4]
       ·linarith only[bad,hh4,hh5,rr21,rr22,rr23,rr24,rr4,rr7]
     ·obtain hh4|hh4 := lt_or_ge i (1:ℤ)
      ·obtain hh5|hh5 := lt_or_ge ((r-e)/2) (1:ℤ)
       ·linarith only[hh5,rr13,rr23,rr4]
       ·obtain hh6|hh6 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (1:ℤ)
        ·obtain hh7|hh7 := lt_or_ge v (1:ℤ)
         ·linarith only[bad,hh5,hh6,hh7,rr0,rr13,rr21,rr24,rr4,rr7]
         ·obtain hh8|hh8 := lt_or_ge k (3:ℤ)
          ·linarith only[hh1,hh4,hh5,hh7,hh8,rr13,rr21,rr7]
          ·linarith only[bad,hh5,hh6,hh8,rr0,rr13,rr2,rr21,rr24,rr4]
        ·obtain hh7|hh7 := lt_or_ge v (1:ℤ)
         ·linarith only[bad,hh6,hh7,rr0,rr21,rr22,rr24,rr4,rr7]
         ·obtain hh8|hh8 := lt_or_ge ((r-e)/2) (8:ℤ)
          ·linarith only[hh4,hh6,hh8,rr13,rr22,rr24,rr4]
          ·obtain hh9|hh9 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (2:ℤ)
           ·linarith only[bad,hh8,hh9,rr0,rr13,rr2,rr21,rr24,rr4,rr7]
           ·linarith only[bad,hh9,rr0,rr20,rr21,rr22,rr24,rr4,rr7]
      ·obtain hh5|hh5 := lt_or_ge ((r-e)/2) (1:ℤ)
       ·linarith only[hh5,rr13,rr23,rr4]
       ·obtain hh6|hh6 := lt_or_ge ((g-(2:ℤ)^l*D)/16) (1:ℤ)
        ·linarith only[bad,hh4,hh5,hh6,rr13,rr2,rr21,rr24,rr4,rr7]
        ·linarith only[bad,hh4,hh6,rr2,rr21,rr22,rr24,rr4,rr7]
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
  obtain rr32|rr32|rr32 := rr32
  ·linarith only[bad,rr0,rr10,rr12,rr19,rr2,rr21,rr22,rr32,rr4,rr7]
  ·linarith only[bad,rr0,rr10,rr11,rr12,rr19,rr2,rr21,rr32,rr4,rr7]
  ·obtain rr36|rr36 := rr36
   ·obtain rr24|rr24 := rr24
    ·linarith only[bad,rr0,rr11,rr12,rr22,rr23,rr24,rr32,rr36,rr4]
    ·linarith only[bad,rr0,rr11,rr12,rr21,rr22,rr23,rr24,rr32,rr36,rr4]
   ·linarith only[bad,rr0,rr10,rr11,rr12,rr2,rr21,rr22,rr36,rr4,rr7]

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
  obtain rr21|rr21 := rr21
  ·obtain rr30|rr30 := rr30
   ·obtain rr17|rr17|rr17 := rr17
    ·linarith only[bad,rr12,rr17,rr19,rr2,rr21,rr3,rr30,rr6,rr7]
    ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr20,rr21,rr3,rr30]
    ·obtain rr22|rr22 := rr22
     ·linarith only[bad,rr17,rr19,rr21,rr22,rr3,rr30,rr5,rr7]
     ·linarith only[bad,rr17,rr19,rr2,rr21,rr22,rr3,rr30,rr7]
   ·obtain rr26|rr26 := rr26
    ·obtain rr17|rr17|rr17 := rr17
     ·linarith only[bad,rr12,rr17,rr19,rr2,rr21,rr26,rr3,rr6,rr7]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr12,rr17,rr19,rr20,rr21,rr22,rr26,rr3,rr5]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr22,rr26,rr3]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr0,rr19,rr20,rr22,rr26,rr3,rr5,rr7]
      ·linarith only[bad,rr17,rr19,rr2,rr21,rr22,rr26,rr3,rr7]
    ·obtain rr17|rr17|rr17 := rr17
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (4:ℤ)
      ·obtain rr24|rr24 := rr24
       ·linarith only[hh4,rr1,rr12,rr13,rr17,rr21,rr24,rr4,rr6]
       ·linarith only[hh4,rr1,rr12,rr13,rr17,rr2,rr21,rr24,rr6]
      ·obtain rr18|rr18|rr18|rr18|rr18 := rr18
       ·linarith only[bad,hh4,rr12,rr13,rr17,rr18,rr19,rr2,rr21,rr3,rr7]
       ·linarith only[bad,rr11,rr12,rr18,rr19,rr2,rr21,rr3,rr6,rr7]
       ·linarith only[rr12,rr17,rr18]
       ·linarith only[rr12,rr17,rr18]
       ·obtain rr22|rr22 := rr22
        ·linarith only[bad,hh4,rr11,rr12,rr13,rr19,rr21,rr22,rr26,rr3,rr6]
        ·obtain hh7|hh7 := lt_or_ge i (1:ℤ)
         ·linarith only[bad,hh4,hh7,rr13,rr19,rr21,rr26,rr3,rr6,rr7]
         ·linarith only[bad,hh4,hh7,rr11,rr12,rr13,rr18,rr19,rr2,rr22,rr3]
     ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr20,rr21,rr26,rr3]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr17,rr19,rr21,rr22,rr26,rr3,rr5,rr7]
      ·linarith only[bad,rr17,rr19,rr2,rr21,rr22,rr26,rr3,rr7]
  ·obtain rr26|rr26 := rr26
   ·obtain rr30|rr30 := rr30
    ·obtain rr22|rr22 := rr22
     ·linarith only[bad,rr0,rr19,rr21,rr22,rr3,rr30,rr5,rr7]
     ·linarith only[bad,rr0,rr19,rr2,rr22,rr26,rr3,rr30,rr7]
    ·obtain rr17|rr17|rr17 := rr17
     ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr21,rr26,rr3,rr7]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr22,rr26,rr3,rr5]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr22,rr26,rr3]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr0,rr19,rr20,rr22,rr26,rr3,rr5,rr7]
      ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr26,rr3,rr7]
   ·obtain rr22|rr22 := rr22
    ·linarith only[bad,rr0,rr19,rr21,rr22,rr26,rr3,rr5,rr7]
    ·obtain rr30|rr30 := rr30
     ·obtain rr17|rr17|rr17 := rr17
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr21,rr3,rr30,rr7]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr22,rr26,rr3]
      ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr3,rr30,rr7]
     ·obtain rr17|rr17|rr17 := rr17
      ·obtain hh5|hh5 := lt_or_ge i (1:ℤ)
       ·obtain rr23|rr23|rr23 := rr23
        ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr23,rr26,rr3,rr7]
        ·linarith only[bad,hh5,rr12,rr17,rr19,rr21,rr23,rr26,rr3,rr7]
        ·obtain hh7|hh7 := lt_or_ge v (1:ℤ)
         ·linarith only[bad,hh7,rr0,rr12,rr17,rr19,rr22,rr23,rr26,rr3]
         ·obtain hh8|hh8 := lt_or_ge ((r-e)/2) (5:ℤ)
          ·obtain rr24|rr24 := rr24
           ·linarith only[hh7,rr0,rr24]
           ·linarith only[hh8,rr12,rr13,rr17,rr23,rr24]
          ·obtain rr18|rr18|rr18|rr18|rr18 := rr18
           ·linarith only[bad,hh8,rr0,rr13,rr18,rr19,rr2,rr23,rr3,rr7]
           ·linarith only[bad,rr0,rr11,rr12,rr18,rr19,rr2,rr23,rr3,rr7]
           ·linarith only[rr12,rr17,rr18]
           ·linarith only[rr12,rr17,rr18]
           ·linarith only[bad,hh8,rr0,rr11,rr12,rr13,rr18,rr19,rr2,rr3,rr7]
       ·linarith only[bad,hh5,rr12,rr17,rr19,rr2,rr21,rr22,rr26,rr3]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr22,rr26,rr3]
      ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr26,rr3,rr7]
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
  obtain hh0|hh0 := lt_or_ge ((g-(2:ℤ)^l*D)/8) (1:ℤ)
  ·obtain rr23|rr23 := rr23
   ·linarith only[bad,hh0,rr12,rr19,rr20,rr21,rr22,rr23,rr24,rr5,rr7]
   ·linarith only[bad,hh0,rr0,rr12,rr19,rr2,rr20,rr21,rr23,rr24,rr7]
  ·obtain hh1|hh1 := lt_or_ge i (1:ℤ)
   ·obtain hh2|hh2 := lt_or_ge v (1:ℤ)
    ·linarith only[bad,hh0,hh1,hh2,rr12,rr19,rr20,rr21,rr22,rr24,rr7]
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (4:ℤ)
     ·linarith only[hh0,hh1,hh3,rr13,rr22,rr24,rr4]
     ·obtain hh4|hh4 := lt_or_ge k (5:ℤ)
      ·linarith only[hh1,hh2,hh3,hh4,rr13,rr20,rr21,rr7]
      ·obtain hh5|hh5 := lt_or_ge ((r-e)/2) (5:ℤ)
       ·linarith only[bad,hh4,hh5,rr0,rr12,rr13,rr19,rr2,rr21,rr22,rr4]
       ·obtain hh6|hh6 := lt_or_ge ((g-(2:ℤ)^l*D)/8) (2:ℤ)
        ·linarith only[bad,hh5,hh6,rr0,rr12,rr13,rr19,rr2,rr20,rr21,rr24,rr7]
        ·linarith only[bad,hh6,rr0,rr12,rr19,rr2,rr20,rr21,rr22,rr24,rr7]
   ·linarith only[bad,hh0,hh1,rr12,rr19,rr2,rr20,rr21,rr22,rr24,rr7]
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
  obtain rr28|rr28 := rr28
  ·linarith only[bad,rr0,rr10,rr12,rr19,rr2,rr20,rr21,rr22,rr28,rr7]
  ·obtain hh1|hh1 := lt_or_ge ((k-r+w)/8) (11:ℤ)
   ·obtain hh2|hh2 := lt_or_ge ((k-r+w-8)/16) (5:ℤ)
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (24:ℤ)
     ·linarith only[hh2,hh3,rr1,rr10,rr12,rr13,rr19,rr2,rr21,rr28,rr4,rr7]
     ·obtain hh4|hh4 := lt_or_ge ((k-r+w)/8) (9:ℤ)
      ·linarith only[bad,hh4,rr0,rr10,rr11,rr12,rr14,rr19,rr2,rr20,rr21,rr7]
      ·obtain hh5|hh5 := lt_or_ge (g/64) (2:ℤ)
       ·obtain rr24|rr24 := rr24
        ·linarith only[bad,hh3,hh4,hh5,rr10,rr11,rr12,rr13,rr14,rr15,rr20,rr21,rr24,rr7]
        ·obtain hh7|hh7 := lt_or_ge i (1:ℤ)
         ·obtain hh8|hh8 := lt_or_ge v (1:ℤ)
          ·linarith only[bad,hh2,hh3,hh7,hh8,rr11,rr13,rr19,rr20,rr21,rr24,rr28,rr7]
          ·obtain hh9|hh9 := lt_or_ge ((r-e)/2) (25:ℤ)
           ·linarith only[hh2,hh7,hh8,hh9,rr12,rr13,rr19,rr21,rr24,rr28,rr4,rr7]
           ·linarith only[bad,hh4,hh5,hh9,rr0,rr11,rr12,rr13,rr14,rr15,rr2,rr20,rr21,rr24]
         ·linarith only[bad,hh2,hh3,hh7,rr11,rr12,rr13,rr2,rr20,rr21,rr24,rr28,rr7]
       ·linarith only[bad,hh2,hh5,rr0,rr10,rr11,rr12,rr15,rr2,rr20,rr21,rr28,rr7]
    ·linarith only[hh1,hh2,rr14,rr28]
   ·obtain hh2|hh2 := lt_or_ge ((r-e)/2) (22:ℤ)
    ·obtain hh3|hh3 := lt_or_ge e (1:ℤ)
     ·linarith only[hh2,hh3,rr1,rr10,rr12,rr13,rr19,rr2,rr21,rr22]
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (21:ℤ)
      ·linarith only[hh4,rr1,rr10,rr12,rr13,rr19,rr2,rr21,rr22,rr4]
      ·obtain hh5|hh5 := lt_or_ge k (45:ℤ)
       ·obtain hh6|hh6 := lt_or_ge (g/64) (2:ℤ)
        ·linarith only[hh1,hh3,hh4,hh5,hh6,rr1,rr13,rr14,rr15,rr2,rr23]
        ·linarith only[hh2,hh6,rr1,rr10,rr13,rr15,rr2,rr21,rr23,rr4]
       ·obtain hh6|hh6 := lt_or_ge i (1:ℤ)
        ·obtain hh7|hh7 := lt_or_ge k (46:ℤ)
         ·obtain hh8|hh8 := lt_or_ge (g/64) (2:ℤ)
          ·linarith only[hh1,hh3,hh4,hh6,hh7,hh8,rr13,rr14,rr15,rr23]
          ·linarith only[hh2,hh6,hh8,rr10,rr13,rr15,rr21,rr23,rr4]
         ·obtain rr24|rr24 := rr24
          ·obtain hh9|hh9 := lt_or_ge (g/64) (2:ℤ)
           ·linarith only[bad,hh3,hh4,hh7,hh9,rr0,rr11,rr12,rr13,rr15,rr23,rr24]
           ·linarith only[hh2,hh6,hh9,rr10,rr13,rr15,rr21,rr23,rr4]
          ·linarith only[hh2,hh6,rr12,rr13,rr19,rr21,rr23,rr24,rr4]
        ·obtain hh7|hh7 := lt_or_ge (g/64) (2:ℤ)
         ·linarith only[bad,hh3,hh4,hh5,hh6,hh7,rr11,rr12,rr13,rr15,rr2,rr23]
         ·linarith only[hh2,hh7,rr1,rr10,rr13,rr15,rr2,rr21,rr23,rr4]
    ·obtain hh3|hh3 := lt_or_ge k (45:ℤ)
     ·obtain hh4|hh4 := lt_or_ge (g/64) (2:ℤ)
      ·linarith only[hh1,hh2,hh3,hh4,rr1,rr13,rr14,rr15,rr2,rr23,rr3]
      ·linarith only[hh1,hh3,hh4,rr1,rr10,rr14,rr15,rr2,rr21,rr7]
     ·obtain hh4|hh4 := lt_or_ge i (1:ℤ)
      ·obtain hh5|hh5 := lt_or_ge k (46:ℤ)
       ·obtain hh6|hh6 := lt_or_ge (g/64) (2:ℤ)
        ·linarith only[hh1,hh2,hh4,hh5,hh6,rr13,rr14,rr15,rr23,rr3]
        ·linarith only[hh1,hh4,hh5,hh6,rr1,rr10,rr14,rr15,rr21,rr7]
       ·obtain rr24|rr24 := rr24
        ·obtain hh7|hh7 := lt_or_ge (g/64) (2:ℤ)
         ·linarith only[bad,hh2,hh5,hh7,rr0,rr11,rr12,rr13,rr15,rr20,rr23,rr24]
         ·linarith only[bad,hh4,hh7,rr10,rr11,rr12,rr15,rr20,rr21,rr22,rr24,rr7]
        ·obtain hh7|hh7 := lt_or_ge v (1:ℤ)
         ·obtain hh8|hh8 := lt_or_ge (g/64) (2:ℤ)
          ·linarith only[bad,hh2,hh5,hh7,hh8,rr0,rr11,rr12,rr13,rr15,rr20,rr21,rr24]
          ·linarith only[bad,hh4,hh7,hh8,rr11,rr12,rr15,rr20,rr21,rr22,rr24,rr7]
         ·obtain hh8|hh8 := lt_or_ge (g/64) (2:ℤ)
          ·linarith only[bad,hh1,hh2,hh8,rr0,rr11,rr12,rr13,rr14,rr15,rr2,rr20,rr21,rr24]
          ·linarith only[bad,hh8,rr0,rr11,rr12,rr15,rr2,rr20,rr21,rr22,rr24,rr7]
      ·obtain hh5|hh5 := lt_or_ge (g/64) (2:ℤ)
       ·linarith only[bad,hh2,hh3,hh4,hh5,rr11,rr12,rr13,rr15,rr2,rr20,rr23]
       ·linarith only[bad,hh4,hh5,rr10,rr11,rr12,rr15,rr2,rr20,rr21,rr22,rr7]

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
  obtain rr21|rr21 := rr21
  ·obtain rr30|rr30 := rr30
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr17|rr17|rr17 := rr17
      ·linarith only[bad,rr12,rr17,rr19,rr21,rr24,rr30,rr4,rr6,rr7]
      ·linarith only[bad,hh3,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr30,rr4]
      ·linarith only[bad,hh3,rr0,rr13,rr17,rr19,rr21,rr24,rr30,rr7]
    ·obtain rr22|rr22 := rr22
     ·linarith only[bad,rr0,rr19,rr20,rr21,rr22,rr24,rr30,rr7]
     ·linarith only[bad,rr0,rr19,rr2,rr21,rr22,rr24,rr30,rr7]
   ·obtain rr26|rr26 := rr26
    ·obtain rr24|rr24 := rr24
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (0:ℤ)
      ·linarith only[hh4,rr13,rr4,rr5]
      ·obtain rr17|rr17|rr17 := rr17
       ·linarith only[bad,rr12,rr17,rr19,rr21,rr24,rr26,rr4,rr6,rr7]
       ·obtain rr25|rr25|rr25|rr25|rr25 := rr25
        ·linarith only[bad,hh4,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr25,rr26]
        ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr24,rr25,rr26,rr4]
        ·linarith only[bad,hh4,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr25,rr26]
        ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr24,rr25,rr26,rr4]
        ·linarith only[rr1,rr12,rr17,rr20,rr24,rr25]
       ·linarith only[bad,hh4,rr0,rr13,rr17,rr19,rr21,rr24,rr26,rr7]
     ·obtain rr17|rr17|rr17 := rr17
      ·linarith only[bad,rr12,rr17,rr19,rr2,rr21,rr24,rr26,rr6,rr7]
      ·obtain rr22|rr22 := rr22
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr22,rr24,rr26,rr5]
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr22,rr24,rr26]
      ·obtain rr22|rr22 := rr22
       ·linarith only[bad,rr0,rr19,rr20,rr22,rr24,rr26,rr5,rr7]
       ·linarith only[bad,rr17,rr19,rr2,rr21,rr22,rr24,rr26,rr7]
    ·obtain rr24|rr24 := rr24
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (0:ℤ)
      ·linarith only[hh4,rr13,rr4,rr5]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain hh6|hh6 := lt_or_ge e (1:ℤ)
        ·linarith only[bad,hh6,rr12,rr17,rr19,rr21,rr24,rr26,rr6,rr7]
        ·obtain hh7|hh7 := lt_or_ge ((r-e)/2) (4:ℤ)
         ·linarith only[hh7,rr1,rr12,rr13,rr17,rr21,rr24,rr4,rr6]
         ·obtain rr18|rr18|rr18|rr18|rr18 := rr18
          ·linarith only[bad,hh7,rr12,rr13,rr17,rr18,rr19,rr21,rr24,rr4,rr7]
          ·linarith only[bad,rr11,rr12,rr18,rr19,rr21,rr24,rr4,rr6,rr7]
          ·linarith only[rr12,rr17,rr18]
          ·linarith only[rr12,rr17,rr18]
          ·linarith only[bad,hh6,hh7,rr0,rr11,rr12,rr13,rr18,rr19,rr24,rr7]
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr21,rr24,rr26,rr4]
       ·linarith only[bad,hh4,rr0,rr13,rr17,rr19,rr21,rr24,rr26,rr7]
     ·obtain rr17|rr17|rr17 := rr17
      ·obtain hh5|hh5 := lt_or_ge i (1:ℤ)
       ·linarith only[bad,hh5,rr12,rr17,rr19,rr21,rr24,rr26,rr6,rr7]
       ·linarith only[bad,hh5,rr12,rr17,rr19,rr2,rr21,rr24,rr26,rr6]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr20,rr24,rr26,rr5]
      ·obtain rr22|rr22 := rr22
       ·linarith only[bad,rr17,rr19,rr21,rr22,rr24,rr26,rr5,rr7]
       ·linarith only[bad,rr17,rr19,rr2,rr21,rr22,rr24,rr26,rr7]
  ·obtain rr26|rr26 := rr26
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr30|rr30 := rr30
      ·linarith only[bad,hh3,rr0,rr13,rr19,rr24,rr26,rr30,rr5,rr7]
      ·obtain rr17|rr17|rr17 := rr17
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr24,rr26,rr4,rr7]
       ·obtain rr25|rr25|rr25|rr25|rr25 := rr25
        ·linarith only[bad,hh3,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr25,rr26]
        ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr24,rr25,rr26,rr4]
        ·linarith only[bad,hh3,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr25,rr26]
        ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr24,rr25,rr26,rr4]
        ·linarith only[rr1,rr12,rr17,rr20,rr24,rr25]
       ·linarith only[bad,hh3,rr0,rr13,rr17,rr19,rr24,rr26,rr5,rr7]
    ·obtain rr30|rr30 := rr30
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr0,rr19,rr21,rr22,rr24,rr30,rr5,rr7]
      ·linarith only[bad,rr0,rr19,rr2,rr22,rr24,rr26,rr30,rr7]
     ·obtain rr17|rr17|rr17 := rr17
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr21,rr24,rr26,rr7]
      ·obtain rr22|rr22 := rr22
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr22,rr24,rr26,rr5]
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr22,rr24,rr26]
      ·obtain rr22|rr22 := rr22
       ·linarith only[bad,rr0,rr19,rr20,rr22,rr24,rr26,rr5,rr7]
       ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr24,rr26,rr7]
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr30|rr30 := rr30
      ·obtain rr17|rr17|rr17 := rr17
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr24,rr30,rr4,rr7]
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr24,rr26,rr4,rr5]
       ·linarith only[bad,hh3,rr0,rr13,rr17,rr19,rr21,rr24,rr30,rr7]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain hh6|hh6 := lt_or_ge ((r-e)/2) (4:ℤ)
        ·linarith only[hh6,rr12,rr13,rr17,rr21,rr4]
        ·obtain rr18|rr18|rr18|rr18|rr18 := rr18
         ·linarith only[bad,hh6,rr0,rr13,rr18,rr19,rr21,rr24,rr4,rr7]
         ·linarith only[bad,rr0,rr11,rr12,rr18,rr19,rr21,rr24,rr4,rr7]
         ·linarith only[rr12,rr17,rr18]
         ·linarith only[rr12,rr17,rr18]
         ·linarith only[bad,hh6,rr0,rr11,rr12,rr13,rr18,rr19,rr21,rr24,rr7]
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr24,rr26,rr4,rr5]
       ·linarith only[bad,hh3,rr0,rr13,rr17,rr19,rr21,rr24,rr26,rr7]
    ·obtain rr22|rr22 := rr22
     ·linarith only[bad,rr0,rr19,rr21,rr22,rr24,rr26,rr5,rr7]
     ·obtain rr30|rr30 := rr30
      ·obtain rr17|rr17|rr17 := rr17
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr21,rr24,rr30,rr7]
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr22,rr24,rr26]
       ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr24,rr30,rr7]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain hh6|hh6 := lt_or_ge i (1:ℤ)
        ·obtain rr23|rr23|rr23 := rr23
         ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr23,rr24,rr26,rr7]
         ·linarith only[bad,hh6,rr12,rr17,rr19,rr21,rr23,rr24,rr26,rr7]
         ·obtain hh8|hh8 := lt_or_ge v (1:ℤ)
          ·linarith only[bad,hh8,rr0,rr12,rr17,rr19,rr22,rr23,rr24,rr26]
          ·obtain hh9|hh9 := lt_or_ge ((r-e)/2) (5:ℤ)
           ·linarith only[hh9,rr12,rr13,rr17,rr23,rr24]
           ·obtain rr18|rr18|rr18|rr18|rr18 := rr18
            ·linarith only[bad,hh9,rr0,rr13,rr18,rr19,rr2,rr23,rr24,rr7]
            ·linarith only[bad,rr0,rr11,rr12,rr18,rr19,rr2,rr23,rr24,rr7]
            ·linarith only[rr12,rr17,rr18]
            ·linarith only[rr12,rr17,rr18]
            ·linarith only[bad,hh9,rr0,rr11,rr12,rr13,rr18,rr19,rr2,rr3,rr7]
        ·linarith only[bad,hh6,rr12,rr17,rr19,rr2,rr21,rr22,rr24,rr26]
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr22,rr24,rr26]
       ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr24,rr26,rr7]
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
  obtain hh0|hh0 := lt_or_ge ((r-e)/2) (0:ℤ)
  ·linarith only[hh0,rr13,rr4,rr5]
  ·obtain rr23|rr23 := rr23
   ·obtain hh2|hh2 := lt_or_ge e (1:ℤ)
    ·linarith only[bad,hh2,rr0,rr12,rr19,rr21,rr22,rr23,rr5,rr7]
    ·obtain hh3|hh3 := lt_or_ge k (0:ℤ)
     ·linarith only[hh0,hh2,hh3,rr1,rr13,rr2,rr21,rr7]
     ·obtain hh4|hh4 := lt_or_ge i (1:ℤ)
      ·obtain hh5|hh5 := lt_or_ge k (1:ℤ)
       ·linarith only[hh0,hh2,hh4,hh5,rr1,rr13,rr21,rr7]
       ·obtain hh6|hh6 := lt_or_ge ((g-(2:ℤ)^l*D)/8) (1:ℤ)
        ·linarith only[bad,hh0,hh5,hh6,rr0,rr12,rr13,rr19,rr21,rr23,rr24,rr4]
        ·linarith only[bad,hh6,rr0,rr12,rr19,rr21,rr22,rr23,rr24,rr4,rr7]
      ·linarith only[bad,hh3,hh4,rr12,rr19,rr21,rr22,rr23,rr4,rr7]
   ·obtain hh2|hh2 := lt_or_ge ((r-e)/2) (1:ℤ)
    ·linarith only[hh2,rr13,rr23,rr4]
    ·obtain hh3|hh3 := lt_or_ge i (1:ℤ)
     ·obtain hh4|hh4 := lt_or_ge v (1:ℤ)
      ·obtain hh5|hh5 := lt_or_ge e (1:ℤ)
       ·linarith only[bad,hh4,hh5,rr0,rr12,rr19,rr21,rr22,rr23,rr7]
       ·obtain hh6|hh6 := lt_or_ge ((g-(2:ℤ)^l*D)/8) (1:ℤ)
        ·linarith only[bad,hh2,hh4,hh5,hh6,rr0,rr12,rr13,rr19,rr21,rr24,rr7]
        ·linarith only[bad,hh4,hh6,rr0,rr12,rr19,rr21,rr22,rr24,rr4,rr7]
      ·obtain hh5|hh5 := lt_or_ge k (3:ℤ)
       ·linarith only[hh2,hh3,hh4,hh5,rr13,rr20,rr21,rr7]
       ·obtain hh6|hh6 := lt_or_ge ((g-(2:ℤ)^l*D)/8) (1:ℤ)
        ·linarith only[bad,hh2,hh5,hh6,rr0,rr12,rr13,rr19,rr2,rr21,rr24,rr4]
        ·obtain hh7|hh7 := lt_or_ge ((r-e)/2) (4:ℤ)
         ·linarith only[hh3,hh6,hh7,rr13,rr22,rr24,rr4]
         ·obtain hh8|hh8 := lt_or_ge k (5:ℤ)
          ·linarith only[hh3,hh4,hh7,hh8,rr13,rr20,rr21,rr7]
          ·obtain hh9|hh9 := lt_or_ge ((g-(2:ℤ)^l*D)/8) (2:ℤ)
           ·linarith only[bad,hh7,hh8,hh9,rr0,rr12,rr13,rr19,rr2,rr21,rr24,rr4]
           ·obtain hh10|hh10 := lt_or_ge ((r-e)/2) (8:ℤ)
            ·linarith only[hh10,hh3,hh9,rr13,rr22,rr24,rr4]
            ·linarith only[bad,hh10,rr0,rr12,rr13,rr19,rr20,rr21,rr22,rr4,rr7]
     ·linarith only[bad,hh2,hh3,rr12,rr13,rr19,rr2,rr21,rr22,rr4,rr7]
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
  obtain rr28|rr28 := rr28
  ·linarith only[bad,rr0,rr10,rr12,rr19,rr20,rr21,rr22,rr28,rr4,rr7]
  ·obtain hh1|hh1 := lt_or_ge ((k-r+w)/8) (11:ℤ)
   ·obtain hh2|hh2 := lt_or_ge ((k-r+w-8)/16) (5:ℤ)
    ·obtain rr24|rr24 := rr24
     ·linarith only[bad,hh2,rr0,rr10,rr11,rr12,rr19,rr21,rr24,rr28,rr4,rr7]
     ·obtain hh4|hh4 := lt_or_ge i (1:ℤ)
      ·obtain hh5|hh5 := lt_or_ge v (1:ℤ)
       ·linarith only[bad,hh2,hh5,rr0,rr11,rr12,rr19,rr21,rr24,rr28,rr4,rr7]
       ·obtain hh6|hh6 := lt_or_ge ((r-e)/2) (25:ℤ)
        ·linarith only[hh2,hh4,hh5,hh6,rr12,rr13,rr19,rr21,rr24,rr28,rr4,rr7]
        ·obtain hh7|hh7 := lt_or_ge (g/64) (2:ℤ)
         ·linarith only[bad,hh6,hh7,rr0,rr11,rr12,rr13,rr15,rr2,rr21,rr24,rr4,rr7]
         ·linarith only[bad,hh2,hh7,rr0,rr11,rr12,rr15,rr2,rr21,rr24,rr28,rr4,rr7]
      ·linarith only[bad,hh2,hh4,rr11,rr12,rr19,rr2,rr21,rr24,rr28,rr4,rr7]
    ·linarith only[hh1,hh2,rr14,rr28]
   ·obtain hh2|hh2 := lt_or_ge i (1:ℤ)
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (22:ℤ)
     ·obtain hh4|hh4 := lt_or_ge e (1:ℤ)
      ·linarith only[hh2,hh3,hh4,rr1,rr10,rr12,rr13,rr19,rr21,rr22]
      ·obtain hh5|hh5 := lt_or_ge ((r-e)/2) (21:ℤ)
       ·linarith only[hh2,hh5,rr10,rr12,rr13,rr19,rr21,rr23,rr4]
       ·obtain hh6|hh6 := lt_or_ge k (46:ℤ)
        ·obtain hh7|hh7 := lt_or_ge (g/64) (2:ℤ)
         ·linarith only[hh1,hh2,hh4,hh5,hh6,hh7,rr13,rr14,rr15,rr23]
         ·linarith only[hh2,hh3,hh7,rr10,rr13,rr15,rr21,rr23,rr4]
        ·obtain rr24|rr24 := rr24
         ·obtain hh8|hh8 := lt_or_ge (g/64) (2:ℤ)
          ·linarith only[bad,hh5,hh6,hh8,rr0,rr11,rr12,rr13,rr15,rr23,rr24,rr4]
          ·linarith only[hh2,hh3,hh8,rr10,rr13,rr15,rr21,rr23,rr4]
         ·linarith only[hh2,hh3,rr12,rr13,rr19,rr21,rr23,rr24,rr4]
     ·obtain rr24|rr24 := rr24
      ·obtain hh5|hh5 := lt_or_ge (g/64) (2:ℤ)
       ·linarith only[bad,hh1,hh3,hh5,rr0,rr11,rr12,rr13,rr14,rr15,rr20,rr23,rr24]
       ·linarith only[bad,hh5,rr0,rr10,rr11,rr12,rr15,rr21,rr22,rr24,rr4,rr7]
      ·obtain hh5|hh5 := lt_or_ge (g/64) (2:ℤ)
       ·linarith only[bad,hh1,hh3,hh5,rr0,rr11,rr12,rr13,rr14,rr15,rr2,rr20,rr21,rr24]
       ·linarith only[bad,hh5,rr0,rr11,rr12,rr15,rr2,rr21,rr22,rr24,rr4,rr7]
    ·obtain hh3|hh3 := lt_or_ge (g/64) (2:ℤ)
     ·linarith only[bad,hh1,hh2,hh3,rr11,rr12,rr14,rr15,rr2,rr22,rr23,rr4]
     ·linarith only[bad,hh2,hh3,rr10,rr11,rr12,rr15,rr2,rr21,rr22,rr4,rr7]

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
  obtain rr30|rr30 := rr30
  ·obtain rr21|rr21 := rr21
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr17|rr17|rr17 := rr17
      ·linarith only[bad,rr12,rr17,rr19,rr21,rr24,rr30,rr4,rr6,rr7]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr24,rr30,rr4,rr5]
      ·obtain hh5|hh5 := lt_or_ge e (1:ℤ)
       ·linarith only[bad,hh5,rr17,rr19,rr21,rr24,rr30,rr5,rr7]
       ·obtain hh6|hh6 := lt_or_ge k (1:ℤ)
        ·linarith only[hh3,hh5,hh6,rr1,rr13,rr17,rr24,rr7]
        ·linarith only[bad,hh3,hh6,rr0,rr13,rr17,rr19,rr24,rr30,rr4]
    ·obtain rr22|rr22 := rr22
     ·linarith only[bad,rr0,rr19,rr21,rr22,rr24,rr30,rr5,rr7]
     ·linarith only[bad,rr0,rr19,rr2,rr21,rr22,rr24,rr30,rr7]
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr17|rr17|rr17 := rr17
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr24,rr30,rr4,rr7]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr24,rr30,rr4,rr5]
      ·obtain hh5|hh5 := lt_or_ge e (1:ℤ)
       ·linarith only[bad,hh5,rr0,rr19,rr21,rr24,rr30,rr5,rr7]
       ·obtain hh6|hh6 := lt_or_ge k (1:ℤ)
        ·linarith only[hh3,hh5,hh6,rr1,rr13,rr17,rr24,rr7]
        ·linarith only[bad,hh3,hh6,rr0,rr13,rr17,rr19,rr24,rr30,rr4]
    ·obtain rr22|rr22 := rr22
     ·linarith only[bad,rr0,rr19,rr21,rr22,rr24,rr30,rr5,rr7]
     ·obtain rr17|rr17|rr17 := rr17
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr21,rr24,rr30,rr7]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr20,rr22,rr24,rr30]
      ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr24,rr30,rr7]
  ·obtain rr26|rr26 := rr26
   ·obtain rr24|rr24 := rr24
    ·obtain rr21|rr21 := rr21
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (0:ℤ)
      ·linarith only[hh4,rr13,rr4,rr5]
      ·obtain rr17|rr17|rr17 := rr17
       ·linarith only[bad,rr12,rr17,rr19,rr21,rr24,rr26,rr4,rr6,rr7]
       ·obtain rr25|rr25|rr25|rr25|rr25 := rr25
        ·linarith only[bad,hh4,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr25,rr26]
        ·obtain hh7|hh7 := lt_or_ge ((r-e)/2) (1:ℤ)
         ·linarith only[hh7,rr13,rr25,rr4]
         ·linarith only[bad,hh7,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr4]
        ·linarith only[bad,hh4,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr25,rr26]
        ·obtain hh7|hh7 := lt_or_ge ((r-e)/2) (1:ℤ)
         ·linarith only[hh7,rr1,rr13,rr20,rr24,rr25,rr4]
         ·linarith only[bad,hh7,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr4]
        ·linarith only[rr1,rr12,rr17,rr20,rr24,rr25]
       ·obtain hh6|hh6 := lt_or_ge e (1:ℤ)
        ·linarith only[bad,hh6,rr17,rr19,rr21,rr24,rr26,rr5,rr7]
        ·obtain hh7|hh7 := lt_or_ge k (1:ℤ)
         ·linarith only[hh4,hh6,hh7,rr1,rr13,rr17,rr24,rr7]
         ·linarith only[bad,hh4,hh7,rr0,rr13,rr17,rr19,rr24,rr26,rr4]
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (0:ℤ)
      ·linarith only[hh4,rr13,rr4,rr5]
      ·obtain rr17|rr17|rr17 := rr17
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr24,rr26,rr4,rr7]
       ·obtain rr25|rr25|rr25|rr25|rr25 := rr25
        ·linarith only[bad,hh4,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr25,rr26]
        ·obtain hh7|hh7 := lt_or_ge ((r-e)/2) (1:ℤ)
         ·linarith only[hh7,rr13,rr25,rr4]
         ·linarith only[bad,hh7,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr4]
        ·linarith only[bad,hh4,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr25,rr26]
        ·obtain hh7|hh7 := lt_or_ge ((r-e)/2) (1:ℤ)
         ·linarith only[hh7,rr1,rr13,rr20,rr24,rr25,rr4]
         ·linarith only[bad,hh7,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr4]
        ·linarith only[rr1,rr12,rr17,rr20,rr24,rr25]
       ·obtain hh6|hh6 := lt_or_ge e (1:ℤ)
        ·linarith only[bad,hh6,rr0,rr17,rr19,rr24,rr26,rr5,rr7]
        ·obtain hh7|hh7 := lt_or_ge k (1:ℤ)
         ·linarith only[hh4,hh6,hh7,rr1,rr13,rr17,rr24,rr7]
         ·linarith only[bad,hh4,hh7,rr0,rr13,rr17,rr19,rr24,rr26,rr4]
    ·obtain rr17|rr17|rr17 := rr17
     ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr24,rr26,rr5,rr6]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr22,rr24,rr26,rr5]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr22,rr24,rr26]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr0,rr19,rr20,rr22,rr24,rr26,rr5,rr7]
      ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr24,rr26,rr7]
   ·obtain rr21|rr21 := rr21
    ·obtain rr24|rr24 := rr24
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (0:ℤ)
      ·linarith only[hh4,rr13,rr4,rr5]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain hh6|hh6 := lt_or_ge e (1:ℤ)
        ·linarith only[bad,hh6,rr12,rr17,rr19,rr21,rr24,rr26,rr6,rr7]
        ·obtain hh7|hh7 := lt_or_ge ((r-e)/2) (32:ℤ)
         ·linarith only[hh7,rr1,rr12,rr13,rr17,rr21,rr24,rr4,rr6]
         ·obtain rr18|rr18|rr18|rr18|rr18 := rr18
          ·linarith only[bad,hh7,rr12,rr13,rr17,rr18,rr19,rr21,rr24,rr4,rr7]
          ·linarith only[bad,rr11,rr12,rr18,rr19,rr21,rr24,rr4,rr6,rr7]
          ·linarith only[rr12,rr17,rr18]
          ·linarith only[rr12,rr17,rr18]
          ·obtain hh9|hh9 := lt_or_ge k (1:ℤ)
           ·linarith only[hh6,hh7,hh9,rr1,rr12,rr13,rr18,rr24,rr7]
           ·linarith only[bad,hh7,hh9,rr0,rr13,rr19,rr21,rr24,rr26,rr4]
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr24,rr26,rr4,rr5]
       ·obtain hh6|hh6 := lt_or_ge e (1:ℤ)
        ·linarith only[bad,hh6,rr17,rr19,rr21,rr24,rr26,rr5,rr7]
        ·obtain hh7|hh7 := lt_or_ge k (1:ℤ)
         ·linarith only[hh4,hh6,hh7,rr1,rr13,rr17,rr24,rr7]
         ·linarith only[bad,hh4,hh7,rr0,rr13,rr19,rr21,rr24,rr26,rr4]
     ·obtain rr17|rr17|rr17 := rr17
      ·obtain hh5|hh5 := lt_or_ge i (1:ℤ)
       ·linarith only[bad,hh5,rr12,rr17,rr19,rr21,rr24,rr26,rr6,rr7]
       ·linarith only[bad,hh5,rr12,rr17,rr19,rr2,rr21,rr24,rr26,rr6]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr20,rr24,rr26,rr5]
      ·obtain rr22|rr22 := rr22
       ·linarith only[bad,rr17,rr19,rr21,rr22,rr24,rr26,rr5,rr7]
       ·linarith only[bad,rr17,rr19,rr2,rr21,rr22,rr24,rr26,rr7]
    ·obtain rr24|rr24 := rr24
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (0:ℤ)
      ·linarith only[hh4,rr13,rr4,rr5]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain hh6|hh6 := lt_or_ge e (1:ℤ)
        ·linarith only[bad,hh6,rr0,rr12,rr17,rr19,rr21,rr24,rr26,rr7]
        ·obtain hh7|hh7 := lt_or_ge ((r-e)/2) (32:ℤ)
         ·linarith only[hh7,rr12,rr13,rr17,rr21,rr4]
         ·obtain rr18|rr18|rr18|rr18|rr18 := rr18
          ·linarith only[bad,hh7,rr0,rr13,rr18,rr19,rr21,rr24,rr4,rr7]
          ·linarith only[bad,rr0,rr11,rr12,rr18,rr19,rr21,rr24,rr4,rr7]
          ·linarith only[rr12,rr17,rr18]
          ·linarith only[rr12,rr17,rr18]
          ·obtain hh9|hh9 := lt_or_ge k (1:ℤ)
           ·linarith only[hh6,hh7,hh9,rr1,rr12,rr13,rr18,rr24,rr7]
           ·linarith only[bad,hh7,hh9,rr0,rr11,rr12,rr13,rr19,rr24,rr26,rr4]
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr20,rr24,rr26,rr4,rr5]
       ·obtain hh6|hh6 := lt_or_ge e (1:ℤ)
        ·linarith only[bad,hh6,rr0,rr19,rr21,rr24,rr26,rr5,rr7]
        ·obtain hh7|hh7 := lt_or_ge k (1:ℤ)
         ·linarith only[hh4,hh6,hh7,rr1,rr13,rr17,rr24,rr7]
         ·linarith only[bad,hh4,hh7,rr0,rr13,rr17,rr19,rr24,rr26,rr4]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr0,rr19,rr21,rr22,rr24,rr26,rr5,rr7]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain hh6|hh6 := lt_or_ge i (1:ℤ)
        ·obtain rr23|rr23|rr23 := rr23
         ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr23,rr24,rr26,rr7]
         ·linarith only[bad,hh6,rr12,rr17,rr19,rr21,rr23,rr24,rr26,rr7]
         ·obtain hh8|hh8 := lt_or_ge v (1:ℤ)
          ·linarith only[bad,hh8,rr0,rr12,rr17,rr19,rr22,rr23,rr24,rr26]
          ·obtain hh9|hh9 := lt_or_ge ((r-e)/2) (33:ℤ)
           ·linarith only[hh9,rr12,rr13,rr17,rr23,rr24]
           ·obtain rr18|rr18|rr18|rr18|rr18 := rr18
            ·linarith only[bad,hh9,rr0,rr13,rr18,rr19,rr2,rr23,rr24,rr7]
            ·linarith only[bad,rr0,rr11,rr12,rr18,rr19,rr2,rr23,rr24,rr7]
            ·linarith only[rr12,rr17,rr18]
            ·linarith only[rr12,rr17,rr18]
            ·linarith only[bad,hh9,rr0,rr11,rr12,rr13,rr18,rr19,rr2,rr24,rr7]
        ·linarith only[bad,hh6,rr12,rr17,rr19,rr2,rr21,rr22,rr24,rr26]
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr20,rr22,rr24,rr26]
       ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr24,rr26,rr7]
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
  obtain rr23|rr23 := rr23
  ·linarith only[bad,rr0,rr12,rr19,rr20,rr21,rr22,rr23,rr5,rr7]
  ·obtain hh1|hh1 := lt_or_ge i (1:ℤ)
   ·obtain hh2|hh2 := lt_or_ge v (1:ℤ)
    ·linarith only[bad,hh2,rr0,rr12,rr19,rr20,rr21,rr22,rr23,rr7]
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (1:ℤ)
     ·linarith only[hh3,rr13,rr23,rr4]
     ·obtain hh4|hh4 := lt_or_ge k (3:ℤ)
      ·linarith only[hh1,hh2,hh3,hh4,rr13,rr20,rr21,rr7]
      ·obtain hh5|hh5 := lt_or_ge ((r-e)/2) (2:ℤ)
       ·linarith only[bad,hh4,hh5,rr0,rr12,rr13,rr19,rr2,rr20,rr21,rr22]
       ·obtain hh6|hh6 := lt_or_ge ((g-(2:ℤ)^l*D)/64) (1:ℤ)
        ·linarith only[bad,hh5,hh6,rr0,rr12,rr13,rr19,rr2,rr20,rr21,rr24,rr7]
        ·linarith only[bad,hh6,rr0,rr12,rr19,rr2,rr20,rr21,rr22,rr24,rr7]
   ·linarith only[bad,hh1,rr12,rr19,rr2,rr20,rr21,rr22,rr23,rr7]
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
  obtain rr28|rr28 := rr28
  ·linarith only[bad,rr0,rr10,rr12,rr19,rr20,rr21,rr22,rr28,rr4,rr7]
  ·obtain hh1|hh1 := lt_or_ge ((k-r+w)/64) (11:ℤ)
   ·obtain hh2|hh2 := lt_or_ge ((k-r+w-64)/128) (5:ℤ)
    ·linarith only[bad,hh2,rr0,rr10,rr11,rr12,rr19,rr2,rr20,rr21,rr28,rr7]
    ·linarith only[hh1,hh2,rr14,rr28]
   ·obtain hh2|hh2 := lt_or_ge i (1:ℤ)
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (171:ℤ)
     ·linarith only[hh2,hh3,rr10,rr12,rr13,rr19,rr21,rr23,rr4]
     ·obtain rr24|rr24 := rr24
      ·obtain hh5|hh5 := lt_or_ge (g/512) (2:ℤ)
       ·linarith only[bad,hh1,hh3,hh5,rr0,rr11,rr12,rr13,rr14,rr15,rr20,rr23,rr24]
       ·linarith only[bad,hh5,rr0,rr10,rr11,rr12,rr15,rr20,rr21,rr22,rr24,rr7]
      ·obtain hh5|hh5 := lt_or_ge (g/512) (2:ℤ)
       ·linarith only[bad,hh1,hh3,hh5,rr0,rr11,rr12,rr13,rr14,rr15,rr20,rr21,rr24,rr3]
       ·linarith only[bad,hh5,rr0,rr11,rr12,rr15,rr2,rr20,rr21,rr22,rr24,rr7]
    ·obtain hh3|hh3 := lt_or_ge (g/512) (2:ℤ)
     ·linarith only[bad,hh1,hh2,hh3,rr11,rr12,rr14,rr15,rr20,rr22,rr23,rr3]
     ·linarith only[bad,hh2,hh3,rr10,rr11,rr12,rr15,rr2,rr20,rr21,rr22,rr7]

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
  obtain rr30|rr30 := rr30
  ·obtain rr21|rr21 := rr21
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·linarith only[bad,hh3,rr0,rr13,rr19,rr20,rr21,rr24,rr30,rr7,rr9]
    ·obtain rr17|rr17|rr17 := rr17
     ·linarith only[bad,rr12,rr17,rr19,rr2,rr21,rr24,rr30,rr6,rr7,rr9]
     ·linarith only[bad,rr12,rr17,rr19,rr2,rr20,rr24,rr30,rr5,rr8,rr9]
     ·linarith only[bad,rr0,rr17,rr19,rr21,rr24,rr30,rr5,rr7,rr9]
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·linarith only[bad,hh3,rr0,rr13,rr19,rr21,rr24,rr30,rr5,rr7,rr9]
    ·obtain rr22|rr22 := rr22
     ·linarith only[bad,rr0,rr19,rr21,rr22,rr24,rr30,rr5,rr7,rr9]
     ·linarith only[bad,rr0,rr19,rr2,rr21,rr22,rr24,rr30,rr7,rr9]
  ·obtain rr26|rr26 := rr26
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr17|rr17|rr17 := rr17
      ·linarith only[bad,rr12,rr17,rr19,rr24,rr26,rr4,rr5,rr6,rr8,rr9]
      ·linarith only[bad,hh3,rr1,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr4,rr8]
      ·linarith only[bad,hh3,rr0,rr13,rr17,rr19,rr24,rr26,rr5,rr7,rr9]
    ·obtain rr17|rr17|rr17 := rr17
     ·linarith only[bad,rr12,rr17,rr19,rr2,rr24,rr26,rr5,rr6,rr8,rr9]
     ·linarith only[bad,rr1,rr12,rr17,rr19,rr2,rr20,rr24,rr26,rr5,rr8]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr0,rr17,rr19,rr20,rr22,rr24,rr26,rr5,rr9]
      ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr24,rr26,rr7,rr9]
   ·obtain rr21|rr21 := rr21
    ·obtain rr24|rr24 := rr24
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (0:ℤ)
      ·linarith only[hh4,rr13,rr4,rr5]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain hh6|hh6 := lt_or_ge ((r-e)/2) (32:ℤ)
        ·linarith only[hh6,rr1,rr12,rr13,rr17,rr21,rr24,rr4,rr6]
        ·linarith only[bad,hh6,rr0,rr11,rr12,rr13,rr19,rr21,rr24,rr26,rr7,rr9]
       ·linarith only[bad,rr12,rr17,rr19,rr20,rr24,rr26,rr4,rr5,rr8,rr9]
       ·linarith only[bad,hh4,rr0,rr13,rr17,rr19,rr21,rr24,rr26,rr7,rr9]
     ·obtain rr17|rr17|rr17 := rr17
      ·obtain hh5|hh5 := lt_or_ge ((r-e)/2) (32:ℤ)
       ·linarith only[hh5,rr1,rr12,rr13,rr17,rr2,rr21,rr24,rr6]
       ·linarith only[bad,hh5,rr11,rr12,rr13,rr19,rr21,rr24,rr26,rr6,rr7,rr9]
      ·linarith only[bad,rr12,rr17,rr19,rr2,rr20,rr24,rr26,rr5,rr8,rr9]
      ·linarith only[bad,rr17,rr19,rr21,rr24,rr26,rr5,rr6,rr7,rr9]
    ·obtain rr24|rr24 := rr24
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (0:ℤ)
      ·linarith only[hh4,rr13,rr4,rr5]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain hh6|hh6 := lt_or_ge ((r-e)/2) (32:ℤ)
        ·linarith only[hh6,rr12,rr13,rr17,rr21,rr4]
        ·linarith only[bad,hh6,rr0,rr11,rr12,rr13,rr19,rr21,rr24,rr26,rr7,rr9]
       ·linarith only[bad,rr12,rr17,rr19,rr20,rr24,rr26,rr4,rr5,rr8,rr9]
       ·linarith only[bad,hh4,rr0,rr13,rr17,rr19,rr21,rr24,rr26,rr7,rr9]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr0,rr19,rr21,rr22,rr24,rr26,rr5,rr7,rr9]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain rr23|rr23|rr23 := rr23
        ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr23,rr24,rr26,rr7,rr9]
        ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr23,rr24,rr26,rr7,rr9]
        ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr23,rr24,rr26,rr7,rr9]
       ·linarith only[bad,rr12,rr17,rr19,rr2,rr20,rr22,rr24,rr26,rr8,rr9]
       ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr24,rr26,rr7,rr9]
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
  obtain rr23|rr23 := rr23
  ·linarith only[bad,rr0,rr12,rr19,rr20,rr21,rr22,rr23,rr5,rr7,rr9]
  ·obtain hh1|hh1 := lt_or_ge i (1:ℤ)
   ·obtain hh2|hh2 := lt_or_ge v (1:ℤ)
    ·linarith only[bad,hh2,rr0,rr12,rr19,rr20,rr21,rr22,rr23,rr7,rr9]
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (1:ℤ)
     ·linarith only[hh3,rr13,rr23,rr4]
     ·obtain hh4|hh4 := lt_or_ge k (3:ℤ)
      ·linarith only[hh1,hh2,hh3,hh4,rr13,rr20,rr21,rr7]
      ·obtain hh5|hh5 := lt_or_ge ((g-(2:ℤ)^l*D)/64) (1:ℤ)
       ·linarith only[bad,hh2,hh3,hh4,hh5,rr0,rr12,rr13,rr19,rr20,rr21,rr24,rr9]
       ·linarith only[bad,hh5,rr0,rr12,rr19,rr2,rr20,rr21,rr22,rr24,rr7,rr9]
   ·linarith only[bad,hh1,rr12,rr19,rr2,rr20,rr21,rr22,rr23,rr7,rr9]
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
  obtain rr28|rr28 := rr28
  ·linarith only[bad,rr0,rr10,rr12,rr19,rr20,rr21,rr22,rr23,rr28,rr7,rr9]
  ·obtain hh1|hh1 := lt_or_ge ((k-r+w)/64) (11:ℤ)
   ·obtain hh2|hh2 := lt_or_ge ((k-r+w-64)/128) (5:ℤ)
    ·linarith only[bad,hh2,rr0,rr10,rr11,rr12,rr19,rr2,rr20,rr21,rr28,rr7,rr9]
    ·linarith only[hh1,hh2,rr14,rr28]
   ·obtain hh2|hh2 := lt_or_ge ((r-e)/2) (171:ℤ)
    ·linarith only[bad,hh1,hh2,rr1,rr10,rr11,rr12,rr13,rr14,rr2,rr21,rr22,rr4,rr8]
    ·obtain hh3|hh3 := lt_or_ge (g/512) (2:ℤ)
     ·linarith only[bad,hh1,hh2,hh3,rr1,rr11,rr12,rr13,rr14,rr15,rr2,rr23,rr3,rr8]
     ·linarith only[bad,hh3,rr0,rr10,rr11,rr12,rr15,rr21,rr22,rr23,rr3,rr7,rr9]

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
  obtain rr30|rr30 := rr30
  ·obtain rr21|rr21 := rr21
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·linarith only[bad,hh3,rr0,rr1,rr13,rr19,rr21,rr30,rr5,rr6,rr9]
    ·linarith only[bad,rr1,rr19,rr20,rr21,rr24,rr30,rr5,rr6,rr9]
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·linarith only[bad,hh3,rr0,rr1,rr13,rr19,rr21,rr30,rr5,rr6,rr9]
    ·linarith only[bad,rr0,rr1,rr19,rr20,rr21,rr24,rr30,rr5,rr9]
  ·obtain rr26|rr26 := rr26
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr17|rr17|rr17 := rr17
      ·linarith only[bad,rr1,rr12,rr17,rr19,rr26,rr4,rr5,rr6,rr8,rr9]
      ·linarith only[bad,hh3,rr1,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr4,rr8]
      ·linarith only[bad,hh3,rr0,rr1,rr13,rr17,rr19,rr20,rr26,rr5,rr9]
    ·obtain rr17|rr17|rr17 := rr17
     ·linarith only[bad,rr1,rr12,rr17,rr19,rr24,rr26,rr5,rr6,rr8,rr9]
     ·linarith only[bad,rr1,rr12,rr17,rr19,rr2,rr20,rr24,rr26,rr5,rr8]
     ·linarith only[bad,rr0,rr1,rr17,rr19,rr20,rr24,rr26,rr5,rr9]
   ·obtain rr21|rr21 := rr21
    ·obtain rr24|rr24 := rr24
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (0:ℤ)
      ·linarith only[hh4,rr13,rr4,rr5]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain hh6|hh6 := lt_or_ge ((r-e)/2) (32:ℤ)
        ·linarith only[hh6,rr1,rr12,rr13,rr17,rr21,rr24,rr4,rr6]
        ·linarith only[bad,hh6,rr0,rr1,rr11,rr12,rr13,rr19,rr21,rr26,rr6,rr9]
       ·linarith only[bad,rr1,rr12,rr17,rr19,rr20,rr26,rr4,rr5,rr8,rr9]
       ·linarith only[bad,hh4,rr0,rr1,rr13,rr17,rr19,rr21,rr26,rr6,rr9]
     ·obtain rr17|rr17|rr17 := rr17
      ·obtain hh5|hh5 := lt_or_ge ((r-e)/2) (32:ℤ)
       ·linarith only[hh5,rr1,rr12,rr13,rr17,rr2,rr21,rr24,rr6]
       ·linarith only[bad,hh5,rr1,rr11,rr12,rr13,rr19,rr21,rr24,rr26,rr6,rr9]
      ·linarith only[bad,rr1,rr12,rr17,rr19,rr20,rr24,rr26,rr5,rr8,rr9]
      ·linarith only[bad,rr1,rr17,rr19,rr21,rr24,rr26,rr5,rr6,rr9]
    ·obtain rr24|rr24 := rr24
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (0:ℤ)
      ·linarith only[hh4,rr13,rr4,rr5]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain hh6|hh6 := lt_or_ge ((r-e)/2) (32:ℤ)
        ·linarith only[hh6,rr12,rr13,rr17,rr21,rr4]
        ·linarith only[bad,hh6,rr0,rr1,rr11,rr12,rr13,rr19,rr21,rr26,rr6,rr9]
       ·linarith only[bad,rr1,rr12,rr17,rr19,rr20,rr26,rr4,rr5,rr8,rr9]
       ·linarith only[bad,hh4,rr0,rr1,rr13,rr17,rr19,rr21,rr26,rr6,rr9]
     ·linarith only[bad,rr0,rr1,rr19,rr20,rr21,rr24,rr26,rr5,rr9]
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
  obtain rr28|rr28 := rr28
  ·linarith only[bad,rr0,rr1,rr10,rr12,rr19,rr21,rr23,rr28,rr3,rr7,rr9]
  ·obtain hh1|hh1 := lt_or_ge ((k-r+w)/64) (11:ℤ)
   ·obtain hh2|hh2 := lt_or_ge ((k-r+w-64)/128) (5:ℤ)
    ·linarith only[bad,hh2,rr0,rr1,rr10,rr11,rr12,rr19,rr21,rr28,rr3,rr7,rr9]
    ·linarith only[hh1,hh2,rr14,rr28]
   ·obtain hh2|hh2 := lt_or_ge (g/512) (2:ℤ)
    ·linarith only[bad,hh1,hh2,rr1,rr11,rr12,rr14,rr15,rr2,rr22,rr23,rr3,rr8]
    ·linarith only[bad,hh2,rr0,rr1,rr10,rr11,rr12,rr15,rr21,rr23,rr3,rr7,rr9]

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
  obtain rr21|rr21 := rr21
  ·obtain rr30|rr30 := rr30
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr17|rr17|rr17 := rr17
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr30,rr4,rr6,rr7,rr9]
      ·linarith only[bad,rr12,rr17,rr19,rr20,rr24,rr30,rr4,rr5,rr8,rr9]
      ·linarith only[bad,hh3,rr0,rr13,rr17,rr19,rr21,rr24,rr30,rr7,rr9]
    ·obtain rr17|rr17|rr17 := rr17
     ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr24,rr30,rr6,rr7,rr9]
     ·linarith only[bad,rr12,rr17,rr19,rr2,rr20,rr24,rr30,rr5,rr8,rr9]
     ·linarith only[bad,rr0,rr17,rr19,rr21,rr24,rr30,rr5,rr7,rr9]
   ·obtain rr26|rr26 := rr26
    ·obtain rr24|rr24 := rr24
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (0:ℤ)
      ·linarith only[hh4,rr13,rr4,rr5]
      ·obtain rr17|rr17|rr17 := rr17
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr26,rr4,rr6,rr7,rr9]
       ·linarith only[bad,hh4,rr1,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr4,rr8]
       ·linarith only[bad,hh4,rr0,rr13,rr17,rr19,rr21,rr24,rr26,rr7,rr9]
     ·obtain rr17|rr17|rr17 := rr17
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr24,rr26,rr6,rr7,rr9]
      ·linarith only[bad,rr1,rr12,rr17,rr19,rr2,rr20,rr24,rr26,rr5,rr8]
      ·linarith only[bad,rr0,rr17,rr19,rr20,rr21,rr24,rr26,rr7,rr9]
    ·obtain rr24|rr24 := rr24
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (0:ℤ)
      ·linarith only[hh4,rr13,rr4,rr5]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain hh6|hh6 := lt_or_ge ((r-e)/2) (8:ℤ)
        ·linarith only[hh6,rr1,rr12,rr13,rr17,rr21,rr24,rr4,rr6]
        ·linarith only[bad,hh6,rr0,rr11,rr12,rr13,rr19,rr21,rr24,rr4,rr7,rr9]
       ·linarith only[bad,rr12,rr17,rr19,rr20,rr24,rr26,rr4,rr5,rr8,rr9]
       ·linarith only[bad,hh4,rr0,rr13,rr17,rr19,rr21,rr24,rr26,rr7,rr9]
     ·linarith only[bad,rr0,rr19,rr20,rr21,rr24,rr26,rr6,rr7,rr9]
  ·obtain rr26|rr26 := rr26
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr30|rr30 := rr30
      ·linarith only[bad,hh3,rr0,rr13,rr19,rr24,rr26,rr30,rr5,rr7,rr9]
      ·obtain rr17|rr17|rr17 := rr17
       ·linarith only[bad,rr12,rr17,rr19,rr21,rr24,rr26,rr4,rr7,rr8,rr9]
       ·linarith only[bad,hh3,rr1,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr4,rr8]
       ·linarith only[bad,hh3,rr0,rr13,rr17,rr19,rr24,rr26,rr5,rr7,rr9]
    ·obtain rr30|rr30 := rr30
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr0,rr19,rr22,rr24,rr26,rr30,rr5,rr7,rr9]
      ·linarith only[bad,rr0,rr19,rr2,rr22,rr24,rr26,rr30,rr7,rr9]
     ·obtain rr17|rr17|rr17 := rr17
      ·linarith only[bad,rr12,rr17,rr19,rr2,rr21,rr24,rr26,rr7,rr8,rr9]
      ·linarith only[bad,rr1,rr12,rr17,rr19,rr2,rr20,rr24,rr26,rr5,rr8]
      ·obtain rr22|rr22 := rr22
       ·linarith only[bad,rr0,rr17,rr19,rr20,rr22,rr24,rr26,rr5,rr9]
       ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr24,rr26,rr7,rr9]
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr30|rr30 := rr30
      ·obtain rr17|rr17|rr17 := rr17
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr24,rr30,rr4,rr7,rr9]
       ·linarith only[bad,rr12,rr17,rr19,rr20,rr24,rr26,rr4,rr5,rr8,rr9]
       ·linarith only[bad,hh3,rr0,rr13,rr17,rr19,rr21,rr24,rr30,rr7,rr9]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain hh6|hh6 := lt_or_ge ((r-e)/2) (8:ℤ)
        ·linarith only[hh6,rr12,rr13,rr17,rr21,rr4]
        ·linarith only[bad,hh6,rr0,rr11,rr12,rr13,rr19,rr21,rr24,rr4,rr7,rr9]
       ·linarith only[bad,rr12,rr17,rr19,rr20,rr24,rr26,rr4,rr5,rr8,rr9]
       ·linarith only[bad,hh3,rr0,rr13,rr17,rr19,rr21,rr24,rr26,rr7,rr9]
    ·obtain rr22|rr22 := rr22
     ·linarith only[bad,rr0,rr19,rr21,rr22,rr24,rr26,rr5,rr7,rr9]
     ·obtain rr30|rr30 := rr30
      ·linarith only[bad,rr0,rr19,rr2,rr21,rr22,rr24,rr30,rr7,rr9]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain rr23|rr23|rr23 := rr23
        ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr23,rr24,rr26,rr7,rr9]
        ·linarith only[bad,rr0,rr12,rr17,rr19,rr23,rr24,rr26,rr6,rr7,rr9]
        ·obtain hh7|hh7 := lt_or_ge v (1:ℤ)
         ·linarith only[bad,hh7,rr0,rr12,rr17,rr19,rr22,rr23,rr24,rr26,rr9]
         ·obtain hh8|hh8 := lt_or_ge ((r-e)/2) (9:ℤ)
          ·linarith only[hh8,rr12,rr13,rr17,rr23,rr24]
          ·linarith only[bad,hh8,rr0,rr11,rr12,rr13,rr19,rr2,rr23,rr24,rr7,rr9]
       ·linarith only[bad,rr12,rr17,rr19,rr2,rr20,rr22,rr24,rr26,rr8,rr9]
       ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr24,rr26,rr7,rr9]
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
  obtain rr28|rr28 := rr28
  ·linarith only[bad,rr0,rr10,rr12,rr19,rr20,rr21,rr22,rr28,rr3,rr7,rr9]
  ·obtain hh1|hh1 := lt_or_ge ((k-r+w)/16) (11:ℤ)
   ·obtain hh2|hh2 := lt_or_ge i (1:ℤ)
    ·obtain hh3|hh3 := lt_or_ge ((k-r+w-16)/32) (5:ℤ)
     ·linarith only[bad,hh3,rr0,rr10,rr11,rr12,rr19,rr20,rr21,rr28,rr3,rr7,rr9]
     ·linarith only[hh1,hh3,rr14,rr28]
    ·linarith only[bad,hh1,hh2,rr10,rr11,rr12,rr14,rr19,rr20,rr21,rr3,rr7,rr9]
   ·obtain hh2|hh2 := lt_or_ge ((r-e)/2) (43:ℤ)
    ·linarith only[bad,hh1,hh2,rr1,rr10,rr11,rr12,rr13,rr14,rr19,rr21,rr22,rr4,rr9]
    ·obtain hh3|hh3 := lt_or_ge i (1:ℤ)
     ·obtain hh4|hh4 := lt_or_ge k (91:ℤ)
      ·obtain hh5|hh5 := lt_or_ge (g/128) (2:ℤ)
       ·linarith only[hh1,hh2,hh3,hh4,hh5,rr13,rr14,rr15,rr23,rr3]
       ·linarith only[bad,hh3,hh4,hh5,rr1,rr10,rr11,rr12,rr15,rr21,rr3,rr7,rr9]
      ·obtain hh5|hh5 := lt_or_ge ((k-r+w)/16) (12:ℤ)
       ·obtain hh6|hh6 := lt_or_ge (g/128) (2:ℤ)
        ·linarith only[bad,hh2,hh3,hh4,hh5,hh6,rr11,rr12,rr13,rr14,rr15,rr20,rr3,rr8]
        ·linarith only[bad,hh5,hh6,rr0,rr10,rr11,rr12,rr14,rr15,rr20,rr21,rr3,rr7,rr9]
       ·obtain hh6|hh6 := lt_or_ge (g/128) (2:ℤ)
        ·linarith only[bad,hh3,hh5,hh6,rr1,rr11,rr12,rr14,rr15,rr22,rr23,rr3,rr8]
        ·linarith only[bad,hh6,rr0,rr10,rr11,rr12,rr15,rr20,rr21,rr22,rr3,rr7,rr9]
     ·obtain hh4|hh4 := lt_or_ge (g/128) (2:ℤ)
      ·linarith only[bad,hh1,hh2,hh3,hh4,rr11,rr12,rr13,rr14,rr15,rr20,rr23,rr3,rr9]
      ·linarith only[bad,hh3,hh4,rr10,rr11,rr12,rr15,rr20,rr21,rr22,rr3,rr7,rr9]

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
  obtain rr21|rr21 := rr21
  ·obtain rr30|rr30 := rr30
   ·obtain rr17|rr17|rr17 := rr17
    ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr3,rr30,rr6,rr7,rr9]
    ·linarith only[bad,rr12,rr17,rr19,rr2,rr20,rr3,rr30,rr5,rr8,rr9]
    ·linarith only[bad,rr0,rr17,rr19,rr21,rr3,rr30,rr5,rr7,rr9]
   ·obtain rr26|rr26 := rr26
    ·obtain rr17|rr17|rr17 := rr17
     ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr26,rr3,rr6,rr7,rr9]
     ·obtain rr22|rr22 := rr22
      ·obtain hh5|hh5 := lt_or_ge i (1:ℤ)
       ·linarith only[bad,hh5,rr12,rr17,rr19,rr20,rr22,rr26,rr3,rr5,rr8]
       ·linarith only[bad,hh5,rr11,rr12,rr19,rr20,rr22,rr26,rr3,rr5,rr9]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr22,rr26,rr3,rr8]
     ·linarith only[bad,rr0,rr17,rr19,rr21,rr26,rr3,rr5,rr7,rr9]
    ·linarith only[bad,rr0,rr19,rr20,rr21,rr26,rr3,rr6,rr7,rr9]
  ·obtain rr26|rr26 := rr26
   ·obtain rr30|rr30 := rr30
    ·obtain rr22|rr22 := rr22
     ·linarith only[bad,rr0,rr19,rr22,rr26,rr3,rr30,rr5,rr7,rr9]
     ·linarith only[bad,rr0,rr19,rr2,rr22,rr26,rr3,rr30,rr7,rr9]
    ·obtain rr17|rr17|rr17 := rr17
     ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr26,rr3,rr7,rr8,rr9]
     ·obtain rr22|rr22 := rr22
      ·obtain hh5|hh5 := lt_or_ge i (1:ℤ)
       ·linarith only[bad,hh5,rr12,rr17,rr19,rr20,rr22,rr26,rr3,rr5,rr8]
       ·linarith only[bad,hh5,rr11,rr12,rr19,rr20,rr22,rr26,rr3,rr5,rr9]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr22,rr26,rr3,rr8]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr0,rr17,rr19,rr22,rr26,rr3,rr5,rr7,rr9]
      ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr26,rr3,rr7,rr9]
   ·obtain rr22|rr22 := rr22
    ·linarith only[bad,rr0,rr19,rr21,rr22,rr26,rr3,rr5,rr7,rr9]
    ·obtain rr30|rr30 := rr30
     ·linarith only[bad,rr0,rr19,rr2,rr21,rr22,rr3,rr30,rr7,rr9]
     ·obtain rr17|rr17|rr17 := rr17
      ·obtain rr23|rr23|rr23 := rr23
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr23,rr26,rr3,rr7,rr9]
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr23,rr26,rr3,rr7,rr9]
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr23,rr26,rr3,rr7,rr9]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr22,rr26,rr3,rr8]
      ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr26,rr3,rr7,rr9]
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
  obtain rr23|rr23 := rr23
  ·linarith only[bad,rr0,rr12,rr19,rr20,rr21,rr22,rr23,rr5,rr7,rr9]
  ·obtain hh1|hh1 := lt_or_ge v (1:ℤ)
   ·linarith only[bad,hh1,rr0,rr12,rr19,rr20,rr21,rr22,rr23,rr7,rr9]
   ·obtain hh2|hh2 := lt_or_ge ((r-e)/2) (1:ℤ)
    ·linarith only[hh2,rr13,rr23,rr4]
    ·obtain hh3|hh3 := lt_or_ge k (3:ℤ)
     ·linarith only[hh1,hh2,hh3,rr13,rr2,rr20,rr21,rr7]
     ·obtain hh4|hh4 := lt_or_ge ((g-(2:ℤ)^l*D)/8) (1:ℤ)
      ·linarith only[bad,hh1,hh2,hh3,hh4,rr0,rr12,rr13,rr19,rr20,rr21,rr24,rr9]
      ·linarith only[bad,hh4,rr0,rr12,rr19,rr2,rr20,rr21,rr22,rr24,rr7,rr9]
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
  obtain rr28|rr28 := rr28
  ·linarith only[bad,rr0,rr10,rr12,rr19,rr21,rr22,rr23,rr28,rr3,rr7,rr9]
  ·obtain hh1|hh1 := lt_or_ge i (1:ℤ)
   ·obtain hh2|hh2 := lt_or_ge ((k-r+w)/8) (11:ℤ)
    ·linarith only[bad,hh2,rr0,rr10,rr11,rr12,rr14,rr19,rr2,rr20,rr21,rr7,rr9]
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (22:ℤ)
     ·obtain hh4|hh4 := lt_or_ge e (1:ℤ)
      ·linarith only[hh1,hh3,hh4,rr1,rr10,rr12,rr13,rr19,rr21,rr22]
      ·obtain hh5|hh5 := lt_or_ge ((r-e)/2) (21:ℤ)
       ·linarith only[hh1,hh5,rr10,rr12,rr13,rr19,rr21,rr23,rr4]
       ·obtain rr24|rr24 := rr24
        ·obtain hh7|hh7 := lt_or_ge (g/64) (2:ℤ)
         ·linarith only[bad,hh2,hh4,hh5,hh7,rr0,rr11,rr12,rr13,rr14,rr15,rr23,rr24,rr9]
         ·linarith only[hh1,hh3,hh7,rr10,rr13,rr15,rr21,rr23,rr4]
        ·linarith only[bad,hh2,hh3,rr11,rr12,rr13,rr14,rr19,rr21,rr22,rr23,rr24,rr4,rr9]
     ·obtain hh4|hh4 := lt_or_ge (g/64) (2:ℤ)
      ·linarith only[bad,hh2,hh3,hh4,rr0,rr11,rr12,rr13,rr14,rr15,rr20,rr23,rr3,rr9]
      ·linarith only[bad,hh4,rr0,rr10,rr11,rr12,rr15,rr21,rr22,rr23,rr3,rr7,rr9]
   ·linarith only[bad,hh1,rr1,rr10,rr11,rr12,rr19,rr21,rr22,rr3,rr7,rr9]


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
  obtain rr26|rr26 := rr26
  ·obtain rr24|rr24 := rr24
   ·obtain rr21|rr21 := rr21
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr31|rr31 := rr31
      ·linarith only[bad,hh3,rr0,rr13,rr19,rr21,rr24,rr31,rr5,rr7,rr9]
      ·obtain rr17|rr17|rr17 := rr17
       ·linarith only[bad,rr12,rr17,rr19,rr21,rr24,rr26,rr4,rr6,rr7,rr9]
       ·obtain rr30|rr30|rr30|rr30|rr30|rr30|rr30 := rr30
        ·linarith only[rr1,rr12,rr17,rr20,rr24,rr30]
        ·obtain rr25|rr25|rr25|rr25|rr25 := rr25
         ·linarith only[rr25,rr30]
         ·linarith only[bad,rr0,rr11,rr12,rr19,rr20,rr24,rr25,rr26,rr4,rr9]
         ·linarith only[bad,rr12,rr17,rr19,rr24,rr25,rr26,rr30,rr4,rr8,rr9]
         ·linarith only[bad,rr0,rr11,rr12,rr19,rr20,rr24,rr25,rr26,rr4,rr9]
         ·linarith only[rr1,rr12,rr17,rr20,rr24,rr25]
        ·linarith only[rr21,rr30]
        ·obtain rr25|rr25|rr25|rr25|rr25 := rr25
         ·linarith only[rr1,rr20,rr24,rr25,rr30]
         ·linarith only[bad,rr0,rr11,rr12,rr19,rr20,rr24,rr25,rr26,rr4,rr9]
         ·linarith only[rr25,rr30]
         ·linarith only[bad,rr0,rr11,rr12,rr19,rr20,rr24,rr25,rr26,rr4,rr9]
         ·linarith only[rr1,rr12,rr17,rr20,rr24,rr25]
        ·linarith only[rr1,rr24,rr30]
        ·linarith only[rr0,rr24,rr30]
        ·linarith only[bad,hh3,rr0,rr11,rr12,rr13,rr19,rr20,rr24,rr26,rr30,rr5]
       ·linarith only[bad,hh3,rr0,rr13,rr17,rr19,rr21,rr26,rr5,rr7,rr9]
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr31|rr31 := rr31
      ·linarith only[bad,hh3,rr0,rr13,rr19,rr21,rr24,rr31,rr5,rr7,rr9]
      ·obtain rr17|rr17|rr17 := rr17
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr24,rr26,rr4,rr7,rr9]
       ·obtain rr30|rr30|rr30|rr30|rr30|rr30|rr30 := rr30
        ·linarith only[rr1,rr12,rr17,rr20,rr24,rr30]
        ·obtain rr25|rr25|rr25|rr25|rr25 := rr25
         ·linarith only[rr25,rr30]
         ·linarith only[bad,rr0,rr11,rr12,rr19,rr20,rr24,rr25,rr26,rr4,rr9]
         ·linarith only[bad,rr12,rr17,rr19,rr24,rr25,rr26,rr30,rr4,rr8,rr9]
         ·linarith only[bad,rr0,rr11,rr12,rr19,rr20,rr24,rr25,rr26,rr4,rr9]
         ·linarith only[rr1,rr12,rr17,rr20,rr24,rr25]
        ·linarith only[bad,hh3,rr1,rr12,rr13,rr17,rr19,rr24,rr26,rr30,rr5,rr8]
        ·obtain rr25|rr25|rr25|rr25|rr25 := rr25
         ·linarith only[rr1,rr20,rr24,rr25,rr30]
         ·linarith only[bad,rr0,rr11,rr12,rr19,rr20,rr24,rr25,rr26,rr4,rr9]
         ·linarith only[rr25,rr30]
         ·linarith only[bad,rr0,rr11,rr12,rr19,rr20,rr24,rr25,rr26,rr4,rr9]
         ·linarith only[rr1,rr12,rr17,rr20,rr24,rr25]
        ·linarith only[rr1,rr24,rr30]
        ·linarith only[rr0,rr24,rr30]
        ·linarith only[bad,hh3,rr0,rr11,rr12,rr13,rr19,rr20,rr24,rr26,rr30,rr5]
       ·linarith only[bad,hh3,rr0,rr13,rr17,rr19,rr24,rr26,rr5,rr7,rr9]
   ·obtain rr31|rr31 := rr31
    ·obtain rr22|rr22 := rr22
     ·linarith only[bad,rr0,rr19,rr22,rr24,rr26,rr31,rr5,rr7,rr9]
     ·linarith only[bad,rr0,rr19,rr2,rr22,rr24,rr26,rr31,rr7,rr9]
    ·obtain rr17|rr17|rr17 := rr17
     ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr24,rr26,rr5,rr7,rr9]
     ·obtain rr22|rr22 := rr22
      ·obtain rr30|rr30|rr30|rr30|rr30|rr30|rr30 := rr30
       ·linarith only[bad,rr12,rr17,rr19,rr2,rr20,rr24,rr26,rr30,rr5,rr9]
       ·linarith only[bad,rr0,rr11,rr12,rr19,rr20,rr22,rr24,rr26,rr30,rr9]
       ·linarith only[bad,rr12,rr17,rr19,rr22,rr24,rr26,rr30,rr5,rr8,rr9]
       ·linarith only[bad,rr0,rr11,rr12,rr19,rr20,rr22,rr24,rr26,rr30,rr9]
       ·linarith only[bad,rr11,rr12,rr19,rr20,rr22,rr24,rr26,rr30,rr5,rr9]
       ·linarith only[rr22,rr30]
       ·linarith only[bad,rr0,rr11,rr12,rr19,rr20,rr22,rr24,rr26,rr30,rr5]
      ·linarith only[bad,rr12,rr17,rr19,rr2,rr22,rr24,rr26,rr8,rr9]
     ·obtain rr22|rr22 := rr22
      ·linarith only[bad,rr0,rr17,rr19,rr20,rr22,rr24,rr26,rr5,rr9]
      ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr24,rr26,rr7,rr9]
  ·obtain rr21|rr21 := rr21
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr31|rr31 := rr31
      ·linarith only[bad,hh3,rr0,rr13,rr19,rr20,rr21,rr26,rr31,rr7,rr9]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain hh6|hh6 := lt_or_ge ((r-e)/2) (2:ℤ)
        ·linarith only[hh6,rr1,rr12,rr13,rr17,rr21,rr24,rr4,rr6]
        ·linarith only[bad,hh6,rr0,rr11,rr12,rr13,rr19,rr21,rr26,rr6,rr7,rr9]
       ·linarith only[bad,hh3,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr5,rr9]
       ·linarith only[bad,hh3,rr0,rr13,rr17,rr19,rr21,rr26,rr6,rr7,rr9]
    ·obtain rr31|rr31 := rr31
     ·linarith only[bad,rr0,rr19,rr21,rr24,rr26,rr31,rr5,rr7,rr9]
     ·obtain rr17|rr17|rr17 := rr17
      ·obtain hh5|hh5 := lt_or_ge i (1:ℤ)
       ·linarith only[bad,hh5,rr12,rr17,rr19,rr21,rr24,rr26,rr6,rr7,rr9]
       ·linarith only[bad,hh5,rr12,rr17,rr19,rr2,rr21,rr24,rr26,rr6,rr9]
      ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr20,rr21,rr24,rr26,rr9]
      ·linarith only[bad,rr17,rr19,rr21,rr24,rr26,rr5,rr6,rr7,rr9]
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr31|rr31 := rr31
      ·linarith only[bad,hh3,rr0,rr13,rr19,rr21,rr24,rr31,rr5,rr7,rr9]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain hh6|hh6 := lt_or_ge ((r-e)/2) (2:ℤ)
        ·linarith only[hh6,rr12,rr13,rr17,rr21,rr4]
        ·linarith only[bad,hh6,rr0,rr11,rr12,rr13,rr19,rr21,rr24,rr26,rr7,rr9]
       ·linarith only[bad,hh3,rr0,rr12,rr13,rr17,rr19,rr20,rr24,rr26,rr5,rr9]
       ·linarith only[bad,hh3,rr0,rr13,rr17,rr19,rr21,rr24,rr26,rr7,rr9]
    ·obtain rr22|rr22 := rr22
     ·linarith only[bad,rr0,rr19,rr21,rr22,rr24,rr26,rr5,rr7,rr9]
     ·obtain rr31|rr31 := rr31
      ·linarith only[bad,rr0,rr19,rr2,rr21,rr22,rr24,rr31,rr7,rr9]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain rr23|rr23|rr23 := rr23
        ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr23,rr24,rr26,rr7,rr9]
        ·linarith only[bad,rr0,rr12,rr17,rr19,rr21,rr23,rr24,rr26,rr7,rr9]
        ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr23,rr24,rr26,rr7,rr9]
       ·linarith only[bad,rr0,rr12,rr17,rr19,rr2,rr22,rr24,rr26,rr9]
       ·linarith only[bad,rr0,rr17,rr19,rr2,rr22,rr24,rr26,rr7,rr9]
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
  obtain hh0|hh0 := lt_or_ge ((r-e)/2) (0:ℤ)
  ·linarith only[hh0,rr13,rr4,rr5]
  ·obtain rr23|rr23 := rr23
   ·obtain hh2|hh2 := lt_or_ge e (1:ℤ)
    ·linarith only[bad,hh2,rr0,rr12,rr19,rr21,rr22,rr23,rr5,rr7,rr9]
    ·obtain hh3|hh3 := lt_or_ge i (1:ℤ)
     ·obtain hh4|hh4 := lt_or_ge k (1:ℤ)
      ·linarith only[hh0,hh2,hh3,hh4,rr1,rr13,rr21,rr7]
      ·linarith only[bad,hh4,rr0,rr12,rr19,rr21,rr22,rr23,rr4,rr7,rr9]
     ·linarith only[bad,hh0,hh3,rr12,rr13,rr19,rr21,rr22,rr23,rr4,rr7,rr9]
   ·obtain hh2|hh2 := lt_or_ge i (1:ℤ)
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (1:ℤ)
     ·linarith only[hh3,rr13,rr23,rr4]
     ·obtain hh4|hh4 := lt_or_ge v (1:ℤ)
      ·linarith only[bad,hh3,hh4,rr0,rr12,rr13,rr19,rr21,rr22,rr4,rr7,rr9]
      ·obtain hh5|hh5 := lt_or_ge k (3:ℤ)
       ·linarith only[hh2,hh3,hh4,hh5,rr13,rr20,rr21,rr7]
       ·obtain hh6|hh6 := lt_or_ge ((g-(2:ℤ)^l*D)/4) (1:ℤ)
        ·linarith only[bad,hh3,hh5,hh6,rr0,rr12,rr13,rr19,rr2,rr20,rr21,rr24,rr9]
        ·obtain hh7|hh7 := lt_or_ge ((r-e)/2) (2:ℤ)
         ·linarith only[hh2,hh6,hh7,rr13,rr22,rr24,rr4]
         ·obtain hh8|hh8 := lt_or_ge ((g-(2:ℤ)^l*D)/4) (2:ℤ)
          ·linarith only[bad,hh7,hh8,rr0,rr12,rr13,rr19,rr2,rr20,rr21,rr24,rr7,rr9]
          ·linarith only[bad,hh8,rr0,rr12,rr19,rr2,rr21,rr22,rr24,rr4,rr7,rr9]
    ·linarith only[bad,hh2,rr12,rr19,rr2,rr21,rr22,rr23,rr4,rr7,rr9]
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
  obtain rr28|rr28 := rr28
  ·linarith only[bad,rr0,rr10,rr12,rr19,rr21,rr22,rr23,rr28,rr4,rr7,rr9]
  ·obtain hh1|hh1 := lt_or_ge ((k-r+w)/4) (11:ℤ)
   ·obtain hh2|hh2 := lt_or_ge ((k-r+w-4)/8) (5:ℤ)
    ·obtain hh3|hh3 := lt_or_ge i (1:ℤ)
     ·obtain hh4|hh4 := lt_or_ge e (1:ℤ)
      ·linarith only[bad,hh2,hh4,rr0,rr10,rr11,rr12,rr19,rr20,rr21,rr28,rr7,rr9]
      ·obtain hh5|hh5 := lt_or_ge ((r-e)/2) (12:ℤ)
       ·linarith only[hh2,hh3,hh5,rr1,rr10,rr12,rr13,rr19,rr21,rr28,rr4,rr7]
       ·obtain rr24|rr24 := rr24
        ·obtain hh7|hh7 := lt_or_ge (g/32) (2:ℤ)
         ·linarith only[bad,hh4,hh5,hh7,rr0,rr10,rr11,rr12,rr13,rr15,rr21,rr24,rr7,rr9]
         ·linarith only[bad,hh2,hh7,rr0,rr10,rr11,rr12,rr15,rr21,rr24,rr28,rr4,rr7,rr9]
        ·linarith only[bad,hh2,rr0,rr11,rr12,rr19,rr2,rr21,rr24,rr28,rr4,rr7,rr9]
     ·linarith only[bad,hh2,hh3,rr10,rr11,rr12,rr19,rr2,rr21,rr28,rr4,rr7,rr9]
    ·linarith only[hh1,hh2,rr14,rr28]
   ·obtain hh2|hh2 := lt_or_ge i (1:ℤ)
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (11:ℤ)
     ·linarith only[hh2,hh3,rr10,rr12,rr13,rr19,rr21,rr23,rr4]
     ·obtain hh4|hh4 := lt_or_ge k (23:ℤ)
      ·obtain hh5|hh5 := lt_or_ge (g/32) (2:ℤ)
       ·linarith only[hh1,hh2,hh3,hh4,hh5,rr13,rr14,rr15,rr23,rr3]
       ·linarith only[hh1,hh2,hh4,hh5,rr1,rr10,rr14,rr15,rr21,rr7]
      ·obtain rr24|rr24 := rr24
       ·obtain hh6|hh6 := lt_or_ge (g/32) (2:ℤ)
        ·linarith only[bad,hh3,hh4,hh6,rr0,rr11,rr12,rr13,rr15,rr20,rr23,rr24,rr9]
        ·obtain hh7|hh7 := lt_or_ge e (1:ℤ)
         ·linarith only[bad,hh6,hh7,rr0,rr1,rr10,rr11,rr12,rr15,rr21,rr22,rr7,rr9]
         ·obtain hh8|hh8 := lt_or_ge ((k-r+w)/4) (22:ℤ)
          ·linarith only[bad,hh6,hh8,rr0,rr10,rr11,rr12,rr14,rr15,rr21,rr24,rr4,rr7,rr9]
          ·linarith only[bad,hh8,rr0,rr10,rr11,rr12,rr14,rr21,rr22,rr23,rr4,rr7,rr9]
       ·obtain hh6|hh6 := lt_or_ge v (1:ℤ)
        ·obtain hh7|hh7 := lt_or_ge (g/32) (2:ℤ)
         ·linarith only[bad,hh3,hh4,hh6,hh7,rr0,rr11,rr12,rr13,rr15,rr20,rr21,rr24,rr9]
         ·linarith only[bad,hh6,hh7,rr0,rr11,rr12,rr15,rr21,rr23,rr24,rr4,rr7,rr9]
        ·obtain hh7|hh7 := lt_or_ge (g/32) (2:ℤ)
         ·linarith only[bad,hh1,hh6,hh7,rr0,rr11,rr12,rr14,rr15,rr21,rr22,rr24,rr4,rr9]
         ·linarith only[bad,hh6,hh7,rr0,rr11,rr12,rr15,rr21,rr22,rr24,rr4,rr7,rr9]
    ·obtain hh3|hh3 := lt_or_ge (g/32) (2:ℤ)
     ·linarith only[bad,hh1,hh2,hh3,rr1,rr10,rr11,rr12,rr14,rr15,rr21,rr22,rr4,rr9]
     ·linarith only[bad,hh2,hh3,rr1,rr10,rr11,rr12,rr15,rr21,rr22,rr4,rr7,rr9]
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
  obtain rr21|rr21 := rr21
  ·obtain rr31|rr31 := rr31
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·linarith only[bad,hh3,rr0,rr1,rr13,rr19,rr20,rr31,rr5,rr6,rr9]
    ·linarith only[bad,rr0,rr1,rr19,rr20,rr24,rr31,rr5,rr6,rr9]
   ·obtain rr24|rr24 := rr24
    ·obtain rr26|rr26 := rr26
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (0:ℤ)
      ·linarith only[hh4,rr13,rr4,rr5]
      ·obtain rr17|rr17|rr17 := rr17
       ·linarith only[bad,rr1,rr12,rr17,rr19,rr21,rr24,rr26,rr4,rr6,rr9]
       ·obtain rr30|rr30|rr30|rr30|rr30|rr30|rr30 := rr30
        ·linarith only[rr1,rr12,rr17,rr20,rr24,rr30]
        ·obtain rr25|rr25|rr25|rr25|rr25 := rr25
         ·linarith only[rr25,rr30]
         ·linarith only[bad,rr0,rr1,rr11,rr12,rr19,rr20,rr25,rr26,rr4,rr9]
         ·linarith only[bad,rr0,rr1,rr11,rr12,rr19,rr25,rr26,rr30,rr4,rr9]
         ·linarith only[bad,rr1,rr11,rr12,rr19,rr20,rr24,rr25,rr26,rr4,rr9]
         ·linarith only[rr1,rr12,rr17,rr20,rr24,rr25]
        ·linarith only[rr21,rr30]
        ·obtain rr25|rr25|rr25|rr25|rr25 := rr25
         ·linarith only[rr1,rr20,rr24,rr25,rr30]
         ·linarith only[bad,rr0,rr1,rr11,rr12,rr19,rr20,rr25,rr26,rr4,rr9]
         ·linarith only[rr25,rr30]
         ·linarith only[bad,rr1,rr11,rr12,rr19,rr20,rr24,rr25,rr26,rr4,rr9]
         ·linarith only[rr1,rr12,rr17,rr20,rr24,rr25]
        ·linarith only[rr1,rr24,rr30]
        ·linarith only[rr0,rr24,rr30]
        ·linarith only[bad,hh4,rr0,rr1,rr11,rr12,rr13,rr19,rr20,rr21,rr26,rr30]
       ·linarith only[bad,hh4,rr0,rr1,rr13,rr17,rr19,rr20,rr21,rr26,rr9]
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (0:ℤ)
      ·linarith only[hh4,rr13,rr4,rr5]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain hh6|hh6 := lt_or_ge ((r-e)/2) (1:ℤ)
        ·linarith only[hh6,rr1,rr12,rr13,rr17,rr21,rr24,rr4,rr6]
        ·linarith only[bad,hh6,rr0,rr1,rr11,rr12,rr13,rr19,rr21,rr26,rr6,rr9]
       ·linarith only[bad,hh4,rr0,rr1,rr12,rr13,rr17,rr19,rr20,rr26,rr5,rr9]
       ·linarith only[bad,hh4,rr0,rr1,rr13,rr17,rr19,rr21,rr26,rr6,rr9]
    ·obtain rr26|rr26 := rr26
     ·obtain rr17|rr17|rr17 := rr17
      ·linarith only[bad,rr1,rr12,rr17,rr19,rr21,rr24,rr26,rr5,rr6,rr9]
      ·obtain rr30|rr30|rr30|rr30|rr30|rr30|rr30 := rr30
       ·linarith only[bad,rr1,rr12,rr17,rr19,rr20,rr24,rr26,rr30,rr5,rr9]
       ·linarith only[bad,rr0,rr1,rr11,rr12,rr19,rr20,rr24,rr26,rr30,rr9]
       ·linarith only[rr21,rr30]
       ·linarith only[bad,rr1,rr11,rr12,rr19,rr20,rr24,rr26,rr30,rr5,rr9]
       ·linarith only[bad,rr1,rr11,rr12,rr19,rr20,rr24,rr26,rr30,rr5,rr9]
       ·obtain rr22|rr22 := rr22
        ·linarith only[rr22,rr30]
        ·linarith only[bad,rr0,rr11,rr12,rr19,rr22,rr24,rr26,rr30,rr9]
       ·linarith only[bad,rr0,rr1,rr11,rr12,rr19,rr20,rr24,rr26,rr30,rr5]
      ·linarith only[bad,rr0,rr1,rr17,rr19,rr20,rr24,rr26,rr5,rr9]
     ·obtain rr17|rr17|rr17 := rr17
      ·obtain hh5|hh5 := lt_or_ge ((r-e)/2) (1:ℤ)
       ·linarith only[hh5,rr1,rr12,rr13,rr17,rr2,rr21,rr24,rr6]
       ·linarith only[bad,hh5,rr1,rr11,rr12,rr13,rr19,rr21,rr24,rr26,rr6,rr9]
      ·linarith only[bad,rr0,rr1,rr12,rr17,rr19,rr20,rr24,rr26,rr5,rr9]
      ·linarith only[bad,rr1,rr17,rr19,rr21,rr24,rr26,rr5,rr6,rr9]
  ·obtain rr26|rr26 := rr26
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr31|rr31 := rr31
      ·linarith only[bad,hh3,rr0,rr1,rr13,rr19,rr20,rr26,rr31,rr5,rr9]
      ·obtain rr17|rr17|rr17 := rr17
       ·linarith only[bad,rr0,rr1,rr12,rr17,rr19,rr21,rr26,rr4,rr6,rr9]
       ·obtain rr30|rr30|rr30|rr30|rr30|rr30|rr30 := rr30
        ·linarith only[rr1,rr12,rr17,rr20,rr24,rr30]
        ·obtain rr25|rr25|rr25|rr25|rr25 := rr25
         ·linarith only[rr25,rr30]
         ·linarith only[bad,rr0,rr1,rr11,rr12,rr19,rr20,rr25,rr26,rr4,rr9]
         ·linarith only[bad,rr0,rr1,rr11,rr12,rr19,rr25,rr26,rr30,rr4,rr9]
         ·linarith only[bad,rr1,rr11,rr12,rr19,rr20,rr24,rr25,rr26,rr4,rr9]
         ·linarith only[rr1,rr12,rr17,rr20,rr24,rr25]
        ·linarith only[bad,hh3,rr0,rr1,rr11,rr12,rr13,rr19,rr26,rr30,rr5,rr9]
        ·obtain rr25|rr25|rr25|rr25|rr25 := rr25
         ·linarith only[rr1,rr20,rr24,rr25,rr30]
         ·linarith only[bad,rr0,rr1,rr11,rr12,rr19,rr20,rr25,rr26,rr4,rr9]
         ·linarith only[rr25,rr30]
         ·linarith only[bad,rr1,rr11,rr12,rr19,rr20,rr24,rr25,rr26,rr4,rr9]
         ·linarith only[rr1,rr12,rr17,rr20,rr24,rr25]
        ·linarith only[rr1,rr24,rr30]
        ·linarith only[rr0,rr24,rr30]
        ·linarith only[bad,hh3,rr0,rr1,rr11,rr12,rr13,rr19,rr20,rr26,rr30,rr5]
       ·linarith only[bad,hh3,rr0,rr1,rr13,rr17,rr19,rr20,rr26,rr5,rr9]
    ·obtain rr31|rr31 := rr31
     ·linarith only[bad,rr0,rr1,rr19,rr20,rr24,rr31,rr5,rr6,rr9]
     ·obtain rr17|rr17|rr17 := rr17
      ·linarith only[bad,rr0,rr1,rr12,rr17,rr19,rr21,rr24,rr26,rr6,rr9]
      ·obtain rr30|rr30|rr30|rr30|rr30|rr30|rr30 := rr30
       ·linarith only[bad,rr1,rr12,rr17,rr19,rr20,rr24,rr26,rr30,rr5,rr9]
       ·linarith only[bad,rr0,rr1,rr11,rr12,rr19,rr20,rr24,rr26,rr30,rr9]
       ·linarith only[bad,rr0,rr1,rr11,rr12,rr19,rr24,rr26,rr30,rr5,rr9]
       ·linarith only[bad,rr1,rr11,rr12,rr19,rr20,rr24,rr26,rr30,rr5,rr9]
       ·linarith only[bad,rr1,rr11,rr12,rr19,rr20,rr24,rr26,rr30,rr5,rr9]
       ·obtain rr22|rr22 := rr22
        ·linarith only[rr22,rr30]
        ·linarith only[bad,rr0,rr11,rr12,rr19,rr22,rr24,rr26,rr30,rr9]
       ·linarith only[bad,rr0,rr1,rr11,rr12,rr19,rr20,rr24,rr26,rr30,rr5]
      ·linarith only[bad,rr0,rr1,rr17,rr19,rr20,rr24,rr26,rr5,rr9]
   ·obtain rr24|rr24 := rr24
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (0:ℤ)
     ·linarith only[hh3,rr13,rr4,rr5]
     ·obtain rr31|rr31 := rr31
      ·linarith only[bad,hh3,rr0,rr1,rr13,rr19,rr21,rr26,rr31,rr6,rr9]
      ·obtain rr17|rr17|rr17 := rr17
       ·obtain hh6|hh6 := lt_or_ge ((r-e)/2) (1:ℤ)
        ·linarith only[hh6,rr12,rr13,rr17,rr21,rr4]
        ·linarith only[bad,hh6,rr0,rr1,rr11,rr12,rr13,rr19,rr21,rr26,rr6,rr9]
       ·linarith only[bad,hh3,rr0,rr1,rr12,rr13,rr17,rr19,rr20,rr26,rr5,rr9]
       ·linarith only[bad,hh3,rr0,rr1,rr13,rr17,rr19,rr21,rr26,rr6,rr9]
    ·linarith only[bad,rr0,rr1,rr19,rr20,rr21,rr24,rr26,rr6,rr9]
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
  obtain hh0|hh0 := lt_or_ge ((r-e)/2) (0:ℤ)
  ·linarith only[hh0,rr13,rr4,rr5]
  ·obtain hh1|hh1 := lt_or_ge ((g-(2:ℤ)^l*D)/2) (1:ℤ)
   ·linarith only[bad,hh0,hh1,rr0,rr1,rr12,rr13,rr19,rr22,rr24,rr6,rr7,rr9]
   ·obtain hh2|hh2 := lt_or_ge k (0:ℤ)
    ·linarith only[hh1,hh2,rr1,rr2,rr21,rr22,rr24,rr7]
    ·obtain hh3|hh3 := lt_or_ge i (1:ℤ)
     ·obtain hh4|hh4 := lt_or_ge e (1:ℤ)
      ·linarith only[bad,hh1,hh3,hh4,rr1,rr12,rr19,rr21,rr22,rr24,rr7,rr9]
      ·obtain hh5|hh5 := lt_or_ge ((r-e)/2) (1:ℤ)
       ·linarith only[hh1,hh3,hh5,rr13,rr22,rr24,rr4]
       ·linarith only[bad,hh3,hh5,rr1,rr12,rr13,rr19,rr21,rr22,rr4,rr7,rr9]
     ·linarith only[bad,hh2,hh3,rr1,rr12,rr19,rr21,rr22,rr4,rr7,rr9]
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
  obtain rr28|rr28 := rr28
  ·linarith only[bad,rr0,rr1,rr10,rr12,rr19,rr21,rr23,rr28,rr4,rr7,rr9]
  ·obtain hh1|hh1 := lt_or_ge ((k-r+w)/2) (11:ℤ)
   ·obtain hh2|hh2 := lt_or_ge ((k-r+w-2)/4) (5:ℤ)
    ·obtain hh3|hh3 := lt_or_ge e (1:ℤ)
     ·linarith only[bad,hh2,hh3,rr0,rr1,rr10,rr11,rr12,rr19,rr21,rr28,rr7,rr9]
     ·obtain hh4|hh4 := lt_or_ge ((r-e)/2) (6:ℤ)
      ·linarith only[hh2,hh4,rr1,rr10,rr12,rr13,rr19,rr2,rr21,rr28,rr4,rr7]
      ·linarith only[bad,hh2,hh4,rr0,rr1,rr10,rr11,rr12,rr13,rr21,rr28,rr4,rr7,rr9]
    ·linarith only[hh1,hh2,rr14,rr28]
   ·obtain hh2|hh2 := lt_or_ge i (1:ℤ)
    ·obtain hh3|hh3 := lt_or_ge ((r-e)/2) (6:ℤ)
     ·obtain hh4|hh4 := lt_or_ge e (1:ℤ)
      ·linarith only[hh2,hh3,hh4,rr1,rr10,rr12,rr13,rr19,rr21,rr22]
      ·obtain hh5|hh5 := lt_or_ge ((r-e)/2) (5:ℤ)
       ·linarith only[hh2,hh5,rr10,rr12,rr13,rr19,rr21,rr23,rr4]
       ·obtain hh6|hh6 := lt_or_ge k (12:ℤ)
        ·obtain hh7|hh7 := lt_or_ge (g/16) (2:ℤ)
         ·linarith only[hh1,hh2,hh4,hh5,hh6,hh7,rr13,rr14,rr15,rr23]
         ·linarith only[hh2,hh3,hh6,hh7,rr1,rr10,rr13,rr15,rr21,rr4,rr7]
        ·obtain hh7|hh7 := lt_or_ge (g/16) (2:ℤ)
         ·linarith only[bad,hh4,hh5,hh6,hh7,rr0,rr1,rr11,rr12,rr13,rr15,rr23,rr9]
         ·linarith only[hh2,hh3,hh7,rr10,rr13,rr15,rr21,rr23,rr4]
     ·obtain hh4|hh4 := lt_or_ge (g/16) (2:ℤ)
      ·linarith only[bad,hh1,hh3,hh4,rr0,rr1,rr11,rr12,rr13,rr14,rr15,rr3,rr7,rr9]
      ·linarith only[bad,hh4,rr0,rr1,rr10,rr11,rr12,rr15,rr21,rr23,rr4,rr7,rr9]
    ·obtain hh3|hh3 := lt_or_ge (g/16) (2:ℤ)
     ·linarith only[bad,hh1,hh2,hh3,rr1,rr10,rr11,rr12,rr14,rr15,rr21,rr22,rr4,rr9]
     ·linarith only[bad,hh2,hh3,rr1,rr10,rr11,rr12,rr15,rr21,rr22,rr4,rr7,rr9]

end ProximityPrize.SubmissionBinaryLower.T60

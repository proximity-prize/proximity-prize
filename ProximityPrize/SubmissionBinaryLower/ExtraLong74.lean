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
  have G:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have s:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have S:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have x:0 ≤ e:=by clear * - en ii iv vn eu en;omega
  have V:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have Q:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have W:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have H:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have m:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have N:4 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 4:=by clear * - lh ii iv vn eu en;omega
  have P:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have A:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w:=by clear * - stp ii iv vn eu en;omega
  have C:g ≤ 0 ∧ 0 ≤ g:=by clear * - g0 ii iv vn eu en;omega
  have c:w ≤ r+i:=by clear * - wi ii iv vn eu en;omega
  have K:0 ≤ w ∨ -w ≤ k:=by clear * - zero ii iv vn eu en;omega
  have L:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0:=by clear * - z3 ii iv vn eu en;omega
  have T:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k:=by clear * - z3 ii iv vn eu en;omega
  have B:i+v ≤ 0 ∨ e ≤ 0:=by clear * - nd ii iv vn eu en;omega
  have F:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D):=by clear * - zl ii iv vn eu en;omega
  have M:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-4 ≤ 2*4*((k-r+w-4)/8) ∧ 2*4*((k-r+w-4)/8) ≤ k-r+w-4:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have E:1+(3399)*k+(3403)*r+(-2230)*e+(-680)*w+(-3397)*g+(8746)*i+(-9999)*v+(3398)*((2:ℤ)^l*D) ≤ 0:=by clear * - hn g0;omega
  obtain F|F:=F
  ·obtain B|B:=B
   ·obtain K|K:=K
    ·obtain O|O:=lt_or_ge ((r-e)/2) 0
     ·linarith only[O,P,V,Q]
     ·linarith only[E,O,G,P,C,c,B,F,Q,H]
    ·obtain O|O:=lt_or_ge ((r-e)/2) 0
     ·linarith only[O,P,V,Q]
     ·linarith only[E,O,G,P,C,c,B,F,Q,H]
   ·obtain M|M:=M
    ·obtain L|L:=L
     ·linarith only[E,G,C,L,B,F,M,Q,H]
     ·linarith only[E,G,C,S,L,B,F,M,H]
    ·obtain A|A|A:=A
     ·linarith only[E,G,N,A,C,S,B,F,Q,H]
     ·obtain L|L:=L
      ·linarith only[E,G,N,A,C,c,L,B,F,Q]
      ·linarith only[E,G,N,A,C,S,L,B,F]
     ·obtain L|L:=L
      ·linarith only[E,G,A,C,L,B,F,Q,H]
      ·linarith only[E,G,A,C,S,L,B,F,H]
  ·obtain K|K:=K
   ·obtain B|B:=B
    ·obtain O|O:=lt_or_ge ((r-e)/2) 0
     ·linarith only[O,P,V,Q]
     ·obtain M|M:=M
      ·linarith only[E,O,G,P,C,K,B,F,M,H]
      ·obtain A|A|A:=A
       ·obtain U|U:=lt_or_ge e 1
        ·linarith only[E,U,N,A,C,K,B,F,W,H]
        ·obtain f|f:=lt_or_ge ((r-e)/2) 2
         ·linarith only[f,s,N,P,A,K,B,V,W]
         ·linarith only[E,U,f,G,m,N,P,C,K,B,H]
       ·linarith only[E,O,G,N,P,A,C,c,B,F,Q]
       ·linarith only[E,O,G,P,A,C,K,B,F,H]
    ·obtain M|M:=M
     ·linarith only[E,G,C,K,B,F,M,Q,H]
     ·obtain A|A|A:=A
      ·obtain o|o:=lt_or_ge i 1
       ·linarith only[E,o,N,A,C,K,B,F,W,H]
       ·linarith only[E,o,N,A,C,S,K,B,F,W]
      ·linarith only[E,G,N,A,C,S,c,B,F,Q]
      ·linarith only[E,A,C,K,B,F,Q,W,H]
   ·obtain B|B:=B
    ·obtain O|O:=lt_or_ge ((r-e)/2) 0
     ·linarith only[O,P,V,Q]
     ·obtain M|M:=M
      ·linarith only[E,O,G,P,C,K,B,M,Q,H]
      ·obtain A|A|A:=A
       ·obtain U|U:=lt_or_ge ((r-e)/2) 2
        ·linarith only[U,N,P,A,K,V]
        ·linarith only[E,U,G,m,N,P,C,K,B,F,H]
       ·linarith only[E,O,G,N,P,A,C,c,B,F,Q]
       ·linarith only[E,O,G,P,A,C,K,B,F,H]
    ·obtain L|L:=L
     ·linarith only[E,G,C,K,L,B,F,Q,H]
     ·obtain M|M:=M
      ·linarith only[E,G,C,S,K,L,B,M,H]
      ·obtain A|A|A:=A
       ·obtain T|T|T:=T
        ·linarith only[E,G,N,A,C,K,T,B,F,H]
        ·linarith only[E,N,A,C,K,T,B,F,W,H]
        ·obtain f|f:=lt_or_ge v 1
         ·linarith only[E,f,G,N,A,C,L,T,B,F]
         ·obtain q|q:=lt_or_ge ((r-e)/2) 3
          ·linarith only[q,N,P,A,T,B]
          ·linarith only[E,q,G,m,N,P,C,S,T,x,H]
       ·linarith only[E,G,N,A,C,S,L,B,F]
       ·linarith only[E,G,A,C,S,L,B,F,H]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have C:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have M:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have E:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have F:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have G:4 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 4:=by clear * - lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have K:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have N:g ≤ r:=by clear * - gr ii iv vn eu en;omega
  have A:2*g ≤ w+r ∨ 2*g-i ≤ r:=by clear * - far ii iv vn eu en;omega
  by_contra! hn
  have L:1+(3399)*k+(3403)*r+(-2230)*e+(-680)*w+(-3397)*g+(8746)*i+(-9999)*v+(3398)*((2:ℤ)^l*D) ≤ 0:=by clear * - hn;omega
  obtain A|A:=A
  ·linarith only[L,B,F,G,H,K,N,A,C,E]
  ·linarith only[L,B,F,G,H,K,A,C,M,E]
 ·have N:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have q:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have V:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have O:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have s:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have B:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have E:4 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 4:=by clear * - lh ii iv vn eu en;omega
  have C:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have F:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have W:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have A:k ≤ r-w ∧ r-w ≤ k:=by clear * - kn ii iv vn eu en;omega
  have P:g-((2:ℤ)^l*D) ≤ r+i:=by clear * - lg ii iv vn eu en;omega
  have L:v ≤ 0 ∨ 2 ≤ r:=by clear * - vr ii iv vn eu en;omega
  have T:g-((2:ℤ)^l*D) ≤ 4*((g-(2:ℤ)^l*D)/4) ∧ 4*((g-(2:ℤ)^l*D)/4) ≤ g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have G:1+(3399)*k+(3403)*r+(-2230)*e+(-680)*w+(-3397)*g+(8746)*i+(-9999)*v+(3398)*((2:ℤ)^l*D) ≤ 0:=by clear * - hn;omega
  obtain c|c:=lt_or_ge ((r-e)/2) 0
  ·linarith only[c,C,O,s]
  ·obtain L|L:=L
   ·obtain H|H:=lt_or_ge e 1
    ·linarith only[G,H,N,E,F,A,P,L,s,B]
    ·obtain S|S:=lt_or_ge k 0
     ·linarith only[c,H,S,q,C,V,A,B]
     ·obtain Q|Q:=lt_or_ge i 1
      ·obtain K|K:=lt_or_ge k 1
       ·linarith only[c,H,Q,K,q,C,A,B]
       ·obtain M|M:=lt_or_ge ((r-e)/2) 1
        ·linarith only[G,K,M,N,E,C,F,A,P,L,O]
        ·obtain U|U:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 1
         ·linarith only[G,H,K,M,U,N,E,C,F,L,T,B]
         ·linarith only[G,U,N,E,F,A,P,L,T,O,B]
      ·linarith only[G,S,Q,E,F,A,P,L,O,B]
   ·obtain H|H:=lt_or_ge i 1
    ·obtain S|S:=lt_or_ge ((r-e)/2) 1
     ·linarith only[S,C,L,O]
     ·obtain Q|Q:=lt_or_ge v 1
      ·obtain K|K:=lt_or_ge e 1
       ·linarith only[G,Q,K,N,E,F,A,P,L,B]
       ·obtain M|M:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 1
        ·linarith only[G,S,Q,K,M,N,E,C,F,A,T,B]
        ·linarith only[G,Q,M,N,E,F,A,P,T,O,B]
      ·obtain K|K:=lt_or_ge k 3
       ·linarith only[H,S,Q,K,C,W,A,B]
       ·obtain M|M:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 1
        ·linarith only[G,S,K,M,N,E,C,F,V,W,A,T]
        ·obtain U|U:=lt_or_ge ((r-e)/2) 2
         ·linarith only[H,M,U,C,P,T,O]
         ·obtain f|f:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 2
          ·linarith only[G,U,f,N,E,C,F,V,W,A,T,B]
          ·obtain m|m:=lt_or_ge ((r-e)/2) 4
           ·linarith only[H,f,m,C,P,T,O]
           ·obtain o|o:=lt_or_ge k 5
            ·linarith only[o,H,Q,m,C,W,A,B]
            ·linarith only[G,o,N,E,F,V,A,P,O,B]
    ·linarith only[G,H,E,F,V,A,P,L,O,B]
 ·have M:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have x:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have y:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have xb:0 ≤ e:=by clear * - en ii iv vn eu en;omega
  have H:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have K:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have P:0 ≤ a:=by clear * - an ii iv vn eu en;omega
  have G:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have A:4 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 4:=by clear * - lh ii iv vn eu en;omega
  have S:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have c:k-r+w ≤ 4*((k-r+w)/4) ∧ 4*((k-r+w)/4) ≤ k-r+w:=by clear * - td ii iv vn eu en;omega
  have N:g ≤ 8*4*(g/32) ∧ 8*4*(g/32) ≤ g:=by clear * - gd ii iv vn eu en;omega
  have m:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have s:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have B:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w:=by clear * - wm ii iv vn eu en;omega
  have V:w ≤ 2*r+i-4*v:=by clear * - wv ii iv vn eu en;omega
  have o:5*w ≤ 4*g+4*r-2*e+5*i+2:=by clear * - wp ii iv vn eu en;omega
  have C:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a:=by clear * - va ii iv vn eu en;omega
  have Q:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-4 ≤ 2*4*((k-r+w-4)/8) ∧ 2*4*((k-r+w-4)/8) ≤ k-r+w-4:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have E:1+(3399)*k+(3403)*r+(-2230)*e+(-680)*w+(-3397)*g+(8746)*i+(-9999)*v+(3398)*((2:ℤ)^l*D) ≤ 0:=by clear * - hn;omega
  obtain Q|Q:=Q
  ·linarith only[E,M,P,A,m,s,B,V,Q,H,K]
  ·obtain q|q:=lt_or_ge ((k-r+w)/4) 11
   ·obtain L|L:=lt_or_ge ((k-r+w-4)/8) 5
    ·obtain O|O:=lt_or_ge i 1
     ·obtain T|T:=lt_or_ge e 1
      ·linarith only[E,L,T,M,P,G,A,m,s,B,Q,K]
      ·obtain W|W:=lt_or_ge ((r-e)/2) 12
       ·linarith only[L,O,W,x,P,A,S,m,B,Q,H,K]
       ·obtain C|C:=C
        ·obtain F|F:=lt_or_ge (g/32) 2
         ·linarith only[E,T,W,F,M,P,G,A,S,N,B,C,K]
         ·linarith only[E,L,F,M,P,G,A,N,B,C,Q,H,K]
        ·obtain F|F:=lt_or_ge v 1
         ·linarith only[E,L,W,F,M,G,A,S,B,C,Q,H,K]
         ·obtain f|f:=lt_or_ge ((r-e)/2) 13
          ·linarith only[L,O,F,f,A,S,m,B,C,Q,H,K]
          ·linarith only[E,L,f,M,G,A,S,s,B,C,Q,H,K]
     ·linarith only[E,L,O,P,G,A,m,y,B,Q,H,K]
    ·linarith only[q,L,c,Q]
   ·obtain L|L:=lt_or_ge i 1
    ·obtain O|O:=lt_or_ge ((r-e)/2) 11
     ·linarith only[L,O,P,A,S,m,B,o,H]
     ·obtain T|T:=lt_or_ge k 23
      ·obtain W|W:=lt_or_ge (g/32) 2
       ·linarith only[q,L,O,T,W,S,c,N,o,xb]
       ·linarith only[q,L,T,W,x,P,c,N,B,K]
      ·obtain C|C:=C
       ·obtain U|U:=lt_or_ge (g/32) 2
        ·linarith only[E,O,T,U,M,G,A,S,N,s,o,C]
        ·obtain F|F:=lt_or_ge e 1
         ·linarith only[E,U,F,M,P,G,A,N,B,V,C,K]
         ·obtain f|f:=lt_or_ge ((k-r+w)/4) 22
          ·linarith only[E,U,f,M,P,G,A,c,N,B,C,H,K]
          ·obtain xa|xa:=lt_or_ge (g/32) 3
           ·linarith only[E,f,xa,M,P,G,A,c,N,B,V,o,H]
           ·linarith only[E,xa,M,P,G,A,N,B,V,C,H,K]
       ·obtain U|U:=lt_or_ge v 1
        ·obtain F|F:=lt_or_ge (g/32) 2
         ·linarith only[E,O,T,U,F,M,G,A,S,N,s,B,C]
         ·linarith only[E,U,F,M,G,A,N,B,o,C,H,K]
        ·obtain F|F:=lt_or_ge (g/32) 2
         ·linarith only[E,q,U,F,M,G,A,c,N,B,V,C,H]
         ·linarith only[E,F,M,G,A,N,y,B,V,C,H,K]
    ·obtain O|O:=lt_or_ge (g/32) 2
     ·linarith only[E,q,L,O,x,G,A,c,N,V,o,H]
     ·linarith only[E,L,O,P,G,A,N,y,B,V,H,K]

def T75L183 : ueU := ⟨2501,2504,-4999,-482,-2499,6332,-9999,2500,7019⟩
theorem T75gL183 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=5) : T75L183.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:32∣(2:ℤ)^l:=show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣32) pd
 have gd:256∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=32:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L183,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have H:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have m:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have c:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have P:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have T:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have y:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have K:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have xa:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have F:32 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 32:=by clear * - lh ii iv vn eu en;omega
  have N:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have A:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w:=by clear * - stp ii iv vn eu en;omega
  have S:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w:=by clear * - mov ii iv vn eu en;omega
  have C:g ≤ 0 ∧ 0 ≤ g:=by clear * - g0 ii iv vn eu en;omega
  have U:w ≤ r+i:=by clear * - wi ii iv vn eu en;omega
  have O:0 ≤ w ∨ -w ≤ k:=by clear * - zero ii iv vn eu en;omega
  have L:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0:=by clear * - z3 ii iv vn eu en;omega
  have s:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k:=by clear * - z3 ii iv vn eu en;omega
  have B:i+v ≤ 0 ∨ e ≤ 0:=by clear * - nd ii iv vn eu en;omega
  have W:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w ∨ k ≤ 1:=by clear * - sh ii iv vn eu en;omega
  have G:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D):=by clear * - zl ii iv vn eu en;omega
  have f:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-32 ≤ 2*32*((k-r+w-32)/64) ∧ 2*32*((k-r+w-32)/64) ≤ k-r+w-32:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have E:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6332)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*0 ≤ 0:=by clear * - hn g0;omega
  obtain f|f:=f
  ·obtain O|O:=O
   ·obtain B|B:=B
    ·obtain x|x:=lt_or_ge ((r-e)/2) 0
     ·linarith only[x,N,P,T]
     ·obtain A|A|A:=A
      ·linarith only[E,F,A,C,O,B,f,P,y,K]
      ·linarith only[E,H,F,A,C,U,B,f,P,T]
      ·obtain q|q:=lt_or_ge e 1
       ·linarith only[E,q,A,C,O,B,f,T,K]
       ·obtain Q|Q:=lt_or_ge k 1
        ·linarith only[x,q,Q,m,N,A,B,K]
        ·linarith only[E,x,Q,H,N,A,C,B,f,P]
    ·obtain L|L:=L
     ·linarith only[E,H,C,O,L,B,f,T,K]
     ·linarith only[E,H,C,c,O,L,B,f,K]
   ·obtain B|B:=B
    ·obtain x|x:=lt_or_ge ((r-e)/2) 0
     ·linarith only[x,N,P,T]
     ·obtain A|A|A:=A
      ·linarith only[E,H,F,A,C,O,B,f,P,K]
      ·linarith only[E,H,F,A,C,U,B,f,P,T]
      ·obtain q|q:=lt_or_ge e 1
       ·linarith only[E,q,H,C,O,B,f,T,K]
       ·obtain Q|Q:=lt_or_ge k 1
        ·linarith only[x,q,Q,m,N,A,B,K]
        ·linarith only[E,x,Q,H,N,A,C,B,f,P]
    ·obtain L|L:=L
     ·linarith only[E,H,C,O,L,B,f,T,K]
     ·obtain A|A|A:=A
      ·linarith only[E,H,F,A,C,c,O,B,f,K]
      ·linarith only[E,H,F,A,C,c,U,L,B,f]
      ·linarith only[E,H,A,C,c,L,B,f,K]
  ·obtain O|O:=O
   ·obtain G|G:=G
    ·obtain B|B:=B
     ·obtain V|V:=lt_or_ge ((r-e)/2) 0
      ·linarith only[V,N,P,T]
      ·obtain A|A|A:=A
       ·linarith only[E,F,A,C,O,B,G,P,y,K]
       ·obtain W|W|W|W|W:=W
        ·linarith only[E,V,H,F,N,A,C,U,B,W,G]
        ·obtain M|M:=lt_or_ge ((r-e)/2) 1
         ·linarith only[M,N,W,P]
         ·linarith only[E,M,H,F,N,A,C,U,B,G,P]
        ·linarith only[E,V,H,F,N,A,C,U,B,W,G]
        ·obtain M|M:=lt_or_ge ((r-e)/2) 1
         ·linarith only[M,m,N,U,B,W,P]
         ·linarith only[E,M,H,F,N,A,C,U,B,G,P]
        ·linarith only[m,F,A,U,B,W]
       ·obtain Q|Q:=lt_or_ge e 1
        ·linarith only[E,Q,A,C,O,B,G,T,K]
        ·obtain M|M:=lt_or_ge k 1
         ·linarith only[V,Q,M,m,N,A,B,K]
         ·linarith only[E,V,M,H,N,A,C,B,G,P]
     ·obtain A|A|A:=A
      ·linarith only[E,F,A,C,c,O,B,G,y,K]
      ·obtain L|L:=L
       ·linarith only[E,H,F,A,C,U,L,B,G,T]
       ·linarith only[E,H,F,A,C,c,L,B,G]
      ·obtain L|L:=L
       ·linarith only[E,H,C,U,L,B,G,T,K]
       ·linarith only[E,A,C,c,O,L,B,G,K]
    ·obtain B|B:=B
     ·obtain V|V:=lt_or_ge ((r-e)/2) 0
      ·linarith only[V,N,P,T]
      ·obtain A|A|A:=A
       ·obtain Q|Q:=lt_or_ge e 1
        ·linarith only[E,Q,F,A,C,O,B,G,y,K]
        ·obtain M|M:=lt_or_ge ((r-e)/2) 16
         ·linarith only[M,m,F,N,A,O,B,P,y]
         ·obtain S|S|S|S|S:=S
          ·linarith only[E,M,F,N,A,S,C,O,B,P,K]
          ·linarith only[E,xa,F,S,C,O,B,P,y,K]
          ·linarith only[F,A,S]
          ·linarith only[F,A,S]
          ·obtain o|o:=lt_or_ge k 1
           ·linarith only[Q,M,o,m,F,N,S,B,K]
           ·linarith only[E,M,o,H,N,C,O,B,G,P]
       ·linarith only[E,H,F,A,C,U,O,B,G,P]
       ·obtain Q|Q:=lt_or_ge e 1
        ·linarith only[E,Q,A,C,O,B,G,T,K]
        ·obtain M|M:=lt_or_ge k 1
         ·linarith only[V,Q,M,m,N,A,B,K]
         ·linarith only[E,V,M,H,N,C,O,B,G,P]
     ·obtain A|A|A:=A
      ·obtain q|q:=lt_or_ge i 1
       ·linarith only[E,q,F,A,C,O,B,G,y,K]
       ·linarith only[E,q,F,A,C,c,O,B,G,y]
      ·linarith only[E,H,F,A,C,c,U,B,G,T]
      ·obtain L|L:=L
       ·linarith only[E,A,C,O,L,B,G,T,K]
       ·linarith only[E,A,C,c,O,L,B,G,K]
   ·obtain G|G:=G
    ·obtain B|B:=B
     ·obtain V|V:=lt_or_ge ((r-e)/2) 0
      ·linarith only[V,N,P,T]
      ·obtain A|A|A:=A
       ·linarith only[E,H,F,A,C,O,B,G,P,K]
       ·obtain W|W|W|W|W:=W
        ·linarith only[E,V,H,F,N,A,C,U,B,W,G]
        ·obtain M|M:=lt_or_ge ((r-e)/2) 1
         ·linarith only[M,N,W,P]
         ·linarith only[E,M,H,F,N,A,C,U,B,G,P]
        ·linarith only[E,V,H,F,N,A,C,U,B,W,G]
        ·obtain M|M:=lt_or_ge ((r-e)/2) 1
         ·linarith only[M,m,N,U,B,W,P]
         ·linarith only[E,M,H,F,N,A,C,U,B,G,P]
        ·linarith only[m,F,A,U,B,W]
       ·obtain Q|Q:=lt_or_ge e 1
        ·linarith only[E,Q,H,A,C,B,G,T,K]
        ·obtain M|M:=lt_or_ge k 1
         ·linarith only[V,Q,M,m,N,A,B,K]
         ·linarith only[E,V,M,H,N,A,C,B,G,P]
     ·obtain A|A|A:=A
      ·linarith only[E,H,F,A,C,c,O,B,G,K]
      ·obtain L|L:=L
       ·linarith only[E,H,F,A,C,U,L,B,G,T]
       ·linarith only[E,H,F,A,C,c,L,B,G]
      ·obtain L|L:=L
       ·linarith only[E,H,C,U,L,B,G,T,K]
       ·linarith only[E,H,A,C,c,L,B,G,K]
    ·obtain B|B:=B
     ·obtain V|V:=lt_or_ge ((r-e)/2) 0
      ·linarith only[V,N,P,T]
      ·obtain A|A|A:=A
       ·obtain Q|Q:=lt_or_ge e 1
        ·linarith only[E,Q,H,F,A,C,O,B,G,K]
        ·obtain M|M:=lt_or_ge ((r-e)/2) 16
         ·linarith only[M,F,N,A,O,P]
         ·obtain S|S|S|S|S:=S
          ·linarith only[E,M,H,N,S,C,O,B,P,K]
          ·linarith only[E,H,xa,F,S,C,O,B,P,K]
          ·linarith only[F,A,S]
          ·linarith only[F,A,S]
          ·obtain o|o:=lt_or_ge k 1
           ·linarith only[Q,M,o,m,F,N,S,B,K]
           ·linarith only[E,M,o,H,xa,F,N,C,B,G,P]
       ·linarith only[E,H,F,A,C,U,B,G,P,T]
       ·obtain Q|Q:=lt_or_ge e 1
        ·linarith only[E,Q,H,C,O,B,G,T,K]
        ·obtain M|M:=lt_or_ge k 1
         ·linarith only[V,Q,M,m,N,A,B,K]
         ·linarith only[E,V,M,H,N,A,C,B,G,P]
     ·obtain L|L:=L
      ·linarith only[E,H,C,O,L,B,G,T,K]
      ·obtain A|A|A:=A
       ·obtain Q|Q:=lt_or_ge i 1
        ·obtain s|s|s:=s
         ·linarith only[E,H,F,A,C,O,s,B,G,K]
         ·linarith only[E,Q,F,A,C,O,s,B,G,K]
         ·obtain xb|xb:=lt_or_ge v 1
          ·linarith only[E,xb,H,F,A,C,L,s,B,G]
          ·obtain o|o:=lt_or_ge ((r-e)/2) 17
           ·linarith only[o,F,N,A,s,B]
           ·obtain S|S|S|S|S:=S
            ·linarith only[E,o,H,N,S,C,c,s,B,K]
            ·linarith only[E,H,xa,F,S,C,c,s,B,K]
            ·linarith only[F,A,S]
            ·linarith only[F,A,S]
            ·linarith only[E,o,H,xa,F,N,S,C,c,B,K]
        ·linarith only[E,Q,F,A,C,c,O,L,B,G]
       ·linarith only[E,H,F,A,C,c,U,L,B,G]
       ·linarith only[E,H,A,C,c,L,B,G,K]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have C:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have M:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have E:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have F:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have G:32 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 32:=by clear * - lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have K:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have N:g ≤ r:=by clear * - gr ii iv vn eu en;omega
  have A:5*g ≤ 4*r ∨ 2*g ≤ w+r:=by clear * - fd ii iv vn eu en;omega
  by_contra! hn
  have L:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6332)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e ≤ 0:=by clear * - hn;omega
  obtain A|A:=A
  ·linarith only[L,B,F,G,H,C,K,A,M,E]
  ·linarith only[L,B,F,G,H,C,K,N,A,E]
 ·have K:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have T:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have U:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have W:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have E:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have F:32 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 32:=by clear * - lh ii iv vn eu en;omega
  have N:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have G:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have B:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have C:k ≤ r-w ∧ r-w ≤ k:=by clear * - kn ii iv vn eu en;omega
  have L:g-((2:ℤ)^l*D) ≤ r+i:=by clear * - lg ii iv vn eu en;omega
  have A:v ≤ 0 ∨ 2 ≤ r:=by clear * - vr ii iv vn eu en;omega
  have V:g-((2:ℤ)^l*D) ≤ 32*((g-(2:ℤ)^l*D)/32) ∧ 32*((g-(2:ℤ)^l*D)/32) ≤ g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6332)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e ≤ 0:=by clear * - hn;omega
  obtain A|A:=A
  ·linarith only[H,K,F,G,B,C,L,A,W,E]
  ·obtain O|O:=lt_or_ge i 1
   ·obtain P|P:=lt_or_ge v 1
    ·linarith only[H,P,K,F,G,B,C,L,A,E]
    ·obtain M|M:=lt_or_ge ((r-e)/2) 1
     ·linarith only[M,N,A,U]
     ·obtain Q|Q:=lt_or_ge k 3
      ·linarith only[O,P,M,Q,N,B,C,E]
      ·obtain S|S:=lt_or_ge ((g-(2:ℤ)^l*D)/32) 1
       ·linarith only[H,M,Q,S,K,F,N,G,T,B,C,V]
       ·linarith only[H,S,K,F,G,B,C,L,V,U,E]
   ·linarith only[H,O,F,G,T,B,C,L,A,E]
 ·have T:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have o:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have q:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have x:0 ≤ e:=by clear * - en ii iv vn eu en;omega
  have s:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have W:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have L:0 ≤ a:=by clear * - an ii iv vn eu en;omega
  have O:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have E:32 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 32:=by clear * - lh ii iv vn eu en;omega
  have F:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have c:k-r+w ≤ 32*((k-r+w)/32) ∧ 32*((k-r+w)/32) ≤ k-r+w:=by clear * - td ii iv vn eu en;omega
  have G:g ≤ 8*32*(g/256) ∧ 8*32*(g/256) ≤ g:=by clear * - gd ii iv vn eu en;omega
  have f:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have Q:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have H:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w:=by clear * - wm ii iv vn eu en;omega
  have U:w ≤ 2*r+i-4*v:=by clear * - wv ii iv vn eu en;omega
  have P:5*w ≤ 4*g+4*r-2*e+5*i+2:=by clear * - wp ii iv vn eu en;omega
  have K:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a:=by clear * - va ii iv vn eu en;omega
  have m:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-32 ≤ 2*32*((k-r+w-32)/64) ∧ 2*32*((k-r+w-32)/64) ≤ k-r+w-32:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have M:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6332)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e ≤ 0:=by clear * - hn;omega
  obtain m|m:=m
  ·linarith only[M,T,L,E,f,q,Q,H,U,m,W]
  ·obtain V|V:=lt_or_ge ((k-r+w)/32) 11
   ·obtain C|C:=lt_or_ge ((k-r+w-32)/64) 5
    ·linarith only[M,C,T,L,O,E,f,q,Q,H,m,W]
    ·linarith only[V,C,c,m]
   ·obtain C|C:=lt_or_ge ((r-e)/2) 86
    ·obtain S|S:=lt_or_ge i 1
     ·obtain A|A:=lt_or_ge e 1
      ·linarith only[C,S,A,o,L,E,F,f,H,U]
      ·obtain B|B:=lt_or_ge ((r-e)/2) 85
       ·linarith only[S,B,L,E,F,f,H,P,s]
       ·obtain N|N:=lt_or_ge k 182
        ·obtain y|y:=lt_or_ge (g/256) 2
         ·linarith only[V,S,A,B,N,y,F,c,G,P]
         ·linarith only[C,S,y,L,F,G,H,P,s]
        ·obtain K|K:=K
         ·obtain xa|xa:=lt_or_ge (g/256) 2
          ·linarith only[M,A,B,N,xa,T,O,E,F,G,P,K]
          ·linarith only[C,S,xa,L,F,G,H,P,s]
         ·linarith only[C,S,E,F,f,H,P,K,s]
     ·obtain A|A:=lt_or_ge e 1
      ·linarith only[C,A,o,L,E,F,f,q,H,U]
      ·obtain B|B:=lt_or_ge (g/256) 2
       ·linarith only[M,V,C,S,A,B,o,O,E,F,c,G,U]
       ·linarith only[C,B,o,L,F,G,q,H,P,s]
    ·obtain K|K:=K
     ·obtain A|A:=lt_or_ge i 1
      ·obtain B|B:=lt_or_ge k 182
       ·obtain N|N:=lt_or_ge (g/256) 2
        ·linarith only[V,C,A,B,N,F,c,G,P,x]
        ·linarith only[M,A,B,N,o,L,O,E,G,H,x,W]
       ·obtain N|N:=lt_or_ge (g/256) 2
        ·linarith only[M,C,B,N,T,O,E,F,G,Q,P,K]
        ·linarith only[M,N,T,L,O,E,G,Q,H,U,K,W]
      ·obtain B|B:=lt_or_ge (g/256) 2
       ·linarith only[M,V,C,A,B,O,E,F,c,G,Q,P,K]
       ·linarith only[M,A,B,L,O,E,G,Q,H,U,K,W]
     ·obtain A|A:=lt_or_ge (g/256) 2
      ·linarith only[M,V,C,A,T,O,E,F,c,G,Q,H,K,x]
      ·linarith only[M,A,T,O,E,G,q,Q,H,U,K,W]

def T75L192 : ueU := ⟨2501,2504,-4999,-482,-2499,6551,-9999,2500,7019⟩
theorem T75gL192 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=5) : T75L192.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:32∣(2:ℤ)^l:=show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣32) pd
 have gd:256∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=32:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L192,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have H:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have f:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have c:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have P:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have V:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have s:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have L:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have y:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have G:32 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 32:=by clear * - lh ii iv vn eu en;omega
  have M:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have A:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w:=by clear * - stp ii iv vn eu en;omega
  have O:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w:=by clear * - mov ii iv vn eu en;omega
  have C:g ≤ 0 ∧ 0 ≤ g:=by clear * - g0 ii iv vn eu en;omega
  have W:w ≤ r+i:=by clear * - wi ii iv vn eu en;omega
  have Q:0 ≤ w ∨ -w ≤ k:=by clear * - zero ii iv vn eu en;omega
  have N:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0:=by clear * - z3 ii iv vn eu en;omega
  have o:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k:=by clear * - z3 ii iv vn eu en;omega
  have B:i+v ≤ 0 ∨ e ≤ 0:=by clear * - nd ii iv vn eu en;omega
  have U:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w ∨ k ≤ 1:=by clear * - sh ii iv vn eu en;omega
  have F:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D):=by clear * - zl ii iv vn eu en;omega
  have q:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-32 ≤ 2*32*((k-r+w-32)/64) ∧ 2*32*((k-r+w-32)/64) ≤ k-r+w-32:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have E:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*0 ≤ 0:=by clear * - hn g0;omega
  obtain q|q:=q
  ·obtain A|A|A:=A
   ·linarith only[E,H,G,A,C,c,q,P,V,s]
   ·linarith only[E,H,G,A,C,c,W,q,P,V]
   ·obtain B|B:=B
    ·obtain xa|xa:=lt_or_ge ((r-e)/2) 0
     ·linarith only[xa,M,P,V]
     ·obtain S|S:=lt_or_ge e 1
      ·linarith only[E,S,H,A,C,B,q,V,L]
      ·obtain x|x:=lt_or_ge k 1
       ·linarith only[xa,S,x,f,M,A,B,L]
       ·linarith only[E,xa,x,H,M,A,C,B,q,P]
    ·obtain N|N:=N
     ·linarith only[E,H,A,C,N,B,q,V,L]
     ·linarith only[E,H,A,C,c,N,B,q,L]
  ·obtain Q|Q:=Q
   ·obtain F|F:=F
    ·obtain B|B:=B
     ·obtain S|S:=lt_or_ge ((r-e)/2) 0
      ·linarith only[S,M,P,V]
      ·obtain A|A|A:=A
       ·linarith only[E,G,A,C,Q,B,F,P,s,L]
       ·obtain U|U|U|U|U:=U
        ·linarith only[E,S,H,G,M,A,C,W,B,U,F]
        ·obtain K|K:=lt_or_ge ((r-e)/2) 1
         ·linarith only[K,M,U,P]
         ·linarith only[E,K,H,G,M,A,C,W,B,F,P]
        ·linarith only[E,S,H,G,M,A,C,W,B,U,F]
        ·obtain K|K:=lt_or_ge ((r-e)/2) 1
         ·linarith only[K,f,M,W,B,U,P]
         ·linarith only[E,K,H,G,M,A,C,W,B,F,P]
        ·linarith only[f,G,A,W,B,U]
       ·obtain T|T:=lt_or_ge e 1
        ·linarith only[E,T,A,C,Q,B,F,V,L]
        ·obtain K|K:=lt_or_ge k 1
         ·linarith only[S,T,K,f,M,A,B,L]
         ·linarith only[E,S,K,H,M,A,C,B,F,P]
     ·obtain A|A|A:=A
      ·linarith only[E,G,A,C,c,Q,B,F,s,L]
      ·obtain N|N:=N
       ·linarith only[E,H,G,A,C,W,N,B,F,V]
       ·linarith only[E,H,G,A,C,c,N,B,F]
      ·obtain N|N:=N
       ·linarith only[E,H,C,W,N,B,F,V,L]
       ·linarith only[E,A,C,c,Q,N,B,F,L]
    ·obtain B|B:=B
     ·obtain S|S:=lt_or_ge ((r-e)/2) 0
      ·linarith only[S,M,P,V]
      ·obtain A|A|A:=A
       ·obtain T|T:=lt_or_ge e 1
        ·linarith only[E,T,G,A,C,Q,B,F,s,L]
        ·obtain K|K:=lt_or_ge ((r-e)/2) 16
         ·linarith only[K,f,G,M,A,Q,B,P,s]
         ·obtain O|O|O|O|O:=O
          ·linarith only[E,K,G,M,A,O,C,Q,B,P,L]
          ·linarith only[E,y,G,O,C,Q,B,P,s,L]
          ·linarith only[G,A,O]
          ·linarith only[G,A,O]
          ·obtain m|m:=lt_or_ge k 1
           ·linarith only[T,K,m,f,G,M,O,B,L]
           ·linarith only[E,K,m,H,M,C,Q,B,F,P]
       ·linarith only[E,H,G,A,C,W,Q,B,F,P]
       ·obtain T|T:=lt_or_ge e 1
        ·linarith only[E,T,A,C,Q,B,F,V,L]
        ·obtain K|K:=lt_or_ge k 1
         ·linarith only[S,T,K,f,M,A,B,L]
         ·linarith only[E,S,K,H,M,C,Q,B,F,P]
     ·obtain A|A|A:=A
      ·obtain x|x:=lt_or_ge i 1
       ·linarith only[E,x,G,A,C,Q,B,F,s,L]
       ·linarith only[E,x,G,A,C,c,Q,B,F,s]
      ·linarith only[E,H,G,A,C,c,W,B,F,V]
      ·obtain N|N:=N
       ·linarith only[E,A,C,Q,N,B,F,V,L]
       ·linarith only[E,A,C,c,Q,N,B,F,L]
   ·obtain F|F:=F
    ·obtain B|B:=B
     ·obtain S|S:=lt_or_ge ((r-e)/2) 0
      ·linarith only[S,M,P,V]
      ·obtain A|A|A:=A
       ·linarith only[E,H,G,A,C,Q,B,F,P,L]
       ·obtain U|U|U|U|U:=U
        ·linarith only[E,S,H,G,M,A,C,W,B,U,F]
        ·obtain K|K:=lt_or_ge ((r-e)/2) 1
         ·linarith only[K,M,U,P]
         ·linarith only[E,K,H,G,M,A,C,W,B,F,P]
        ·linarith only[E,S,H,G,M,A,C,W,B,U,F]
        ·obtain K|K:=lt_or_ge ((r-e)/2) 1
         ·linarith only[K,f,M,W,B,U,P]
         ·linarith only[E,K,H,G,M,A,C,W,B,F,P]
        ·linarith only[f,G,A,W,B,U]
       ·obtain T|T:=lt_or_ge e 1
        ·linarith only[E,T,H,A,C,B,F,V,L]
        ·obtain K|K:=lt_or_ge k 1
         ·linarith only[S,T,K,f,M,A,B,L]
         ·linarith only[E,S,K,H,M,A,C,B,F,P]
     ·obtain A|A|A:=A
      ·linarith only[E,H,G,A,C,c,Q,B,F,L]
      ·obtain N|N:=N
       ·linarith only[E,H,G,A,C,W,N,B,F,V]
       ·linarith only[E,H,G,A,C,c,N,B,F]
      ·obtain N|N:=N
       ·linarith only[E,H,C,W,N,B,F,V,L]
       ·linarith only[E,H,A,C,c,N,B,F,L]
    ·obtain B|B:=B
     ·obtain S|S:=lt_or_ge ((r-e)/2) 0
      ·linarith only[S,M,P,V]
      ·obtain A|A|A:=A
       ·obtain T|T:=lt_or_ge e 1
        ·linarith only[E,T,H,G,A,C,Q,B,F,L]
        ·obtain K|K:=lt_or_ge ((r-e)/2) 16
         ·linarith only[K,G,M,A,Q,P]
         ·obtain O|O|O|O|O:=O
          ·linarith only[E,K,H,M,O,C,Q,B,P,L]
          ·linarith only[E,H,y,G,O,C,Q,B,P,L]
          ·linarith only[G,A,O]
          ·linarith only[G,A,O]
          ·obtain m|m:=lt_or_ge k 1
           ·linarith only[T,K,m,f,G,M,O,B,L]
           ·linarith only[E,K,m,H,y,G,M,C,B,F,P]
       ·linarith only[E,H,G,A,C,W,B,F,P,V]
       ·obtain T|T:=lt_or_ge e 1
        ·linarith only[E,T,H,C,Q,B,F,V,L]
        ·obtain K|K:=lt_or_ge k 1
         ·linarith only[S,T,K,f,M,A,B,L]
         ·linarith only[E,S,K,H,M,A,C,B,F,P]
     ·obtain N|N:=N
      ·linarith only[E,H,C,Q,N,B,F,V,L]
      ·obtain A|A|A:=A
       ·obtain T|T:=lt_or_ge i 1
        ·obtain o|o|o:=o
         ·linarith only[E,H,G,A,C,Q,o,B,F,L]
         ·linarith only[E,T,G,A,C,Q,o,B,F,L]
         ·obtain xb|xb:=lt_or_ge v 1
          ·linarith only[E,xb,H,G,A,C,N,o,B,F]
          ·obtain m|m:=lt_or_ge ((r-e)/2) 17
           ·linarith only[m,G,M,A,o,B]
           ·obtain O|O|O|O|O:=O
            ·linarith only[E,m,H,M,O,C,c,o,B,L]
            ·linarith only[E,H,y,G,O,C,c,o,B,L]
            ·linarith only[G,A,O]
            ·linarith only[G,A,O]
            ·linarith only[E,m,H,y,G,M,O,C,c,B,L]
        ·linarith only[E,T,G,A,C,c,Q,N,B,F]
       ·linarith only[E,H,G,A,C,c,W,N,B,F]
       ·linarith only[E,H,A,C,c,N,B,F,L]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have C:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have M:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have E:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have F:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have G:32 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 32:=by clear * - lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have K:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have N:g ≤ r:=by clear * - gr ii iv vn eu en;omega
  have A:5*g ≤ 4*r ∨ 2*g ≤ w+r:=by clear * - fd ii iv vn eu en;omega
  by_contra! hn
  have L:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e ≤ 0:=by clear * - hn;omega
  obtain A|A:=A
  ·linarith only[L,B,F,G,H,C,K,A,M,E]
  ·linarith only[L,B,F,G,H,C,K,N,A,E]
 ·have K:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have T:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have U:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have W:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have E:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have F:32 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 32:=by clear * - lh ii iv vn eu en;omega
  have N:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have G:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have B:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have C:k ≤ r-w ∧ r-w ≤ k:=by clear * - kn ii iv vn eu en;omega
  have L:g-((2:ℤ)^l*D) ≤ r+i:=by clear * - lg ii iv vn eu en;omega
  have A:v ≤ 0 ∨ 2 ≤ r:=by clear * - vr ii iv vn eu en;omega
  have V:g-((2:ℤ)^l*D) ≤ 32*((g-(2:ℤ)^l*D)/32) ∧ 32*((g-(2:ℤ)^l*D)/32) ≤ g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e ≤ 0:=by clear * - hn;omega
  obtain A|A:=A
  ·linarith only[H,K,F,G,B,C,L,A,W,E]
  ·obtain O|O:=lt_or_ge i 1
   ·obtain P|P:=lt_or_ge v 1
    ·linarith only[H,P,K,F,G,B,C,L,A,E]
    ·obtain M|M:=lt_or_ge ((r-e)/2) 1
     ·linarith only[M,N,A,U]
     ·obtain Q|Q:=lt_or_ge k 3
      ·linarith only[O,P,M,Q,N,B,C,E]
      ·obtain S|S:=lt_or_ge ((g-(2:ℤ)^l*D)/32) 1
       ·linarith only[H,M,Q,S,K,F,N,G,T,B,C,V]
       ·linarith only[H,S,K,F,G,B,C,L,V,U,E]
   ·linarith only[H,O,F,G,T,B,C,L,A,E]
 ·have T:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have o:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have q:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have x:0 ≤ e:=by clear * - en ii iv vn eu en;omega
  have s:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have W:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have L:0 ≤ a:=by clear * - an ii iv vn eu en;omega
  have O:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have E:32 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 32:=by clear * - lh ii iv vn eu en;omega
  have F:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have c:k-r+w ≤ 32*((k-r+w)/32) ∧ 32*((k-r+w)/32) ≤ k-r+w:=by clear * - td ii iv vn eu en;omega
  have G:g ≤ 8*32*(g/256) ∧ 8*32*(g/256) ≤ g:=by clear * - gd ii iv vn eu en;omega
  have f:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have Q:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have H:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w:=by clear * - wm ii iv vn eu en;omega
  have U:w ≤ 2*r+i-4*v:=by clear * - wv ii iv vn eu en;omega
  have P:5*w ≤ 4*g+4*r-2*e+5*i+2:=by clear * - wp ii iv vn eu en;omega
  have K:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a:=by clear * - va ii iv vn eu en;omega
  have m:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-32 ≤ 2*32*((k-r+w-32)/64) ∧ 2*32*((k-r+w-32)/64) ≤ k-r+w-32:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have M:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e ≤ 0:=by clear * - hn;omega
  obtain m|m:=m
  ·linarith only[M,T,L,E,f,q,Q,H,U,m,W]
  ·obtain V|V:=lt_or_ge ((k-r+w)/32) 11
   ·obtain C|C:=lt_or_ge ((k-r+w-32)/64) 5
    ·linarith only[M,C,T,L,O,E,f,q,Q,H,m,W]
    ·linarith only[V,C,c,m]
   ·obtain C|C:=lt_or_ge ((r-e)/2) 86
    ·obtain S|S:=lt_or_ge i 1
     ·obtain A|A:=lt_or_ge e 1
      ·linarith only[C,S,A,o,L,E,F,f,H,U]
      ·obtain B|B:=lt_or_ge ((r-e)/2) 85
       ·linarith only[S,B,L,E,F,f,H,P,s]
       ·obtain N|N:=lt_or_ge k 182
        ·obtain y|y:=lt_or_ge (g/256) 2
         ·linarith only[V,S,A,B,N,y,F,c,G,P]
         ·linarith only[C,S,y,L,F,G,H,P,s]
        ·obtain K|K:=K
         ·obtain xa|xa:=lt_or_ge (g/256) 2
          ·linarith only[M,A,B,N,xa,T,O,E,F,G,P,K]
          ·linarith only[C,S,xa,L,F,G,H,P,s]
         ·linarith only[C,S,E,F,f,H,P,K,s]
     ·obtain A|A:=lt_or_ge e 1
      ·linarith only[C,A,o,L,E,F,f,q,H,U]
      ·obtain B|B:=lt_or_ge (g/256) 2
       ·linarith only[M,V,C,S,A,B,o,O,E,F,c,G,U]
       ·linarith only[C,B,o,L,F,G,q,H,P,s]
    ·obtain K|K:=K
     ·obtain A|A:=lt_or_ge i 1
      ·obtain B|B:=lt_or_ge k 182
       ·obtain N|N:=lt_or_ge (g/256) 2
        ·linarith only[V,C,A,B,N,F,c,G,P,x]
        ·linarith only[M,A,B,N,o,L,O,E,G,H,x,W]
       ·obtain N|N:=lt_or_ge (g/256) 2
        ·linarith only[M,C,B,N,T,O,E,F,G,Q,P,K]
        ·linarith only[M,N,T,L,O,E,G,Q,H,U,K,W]
      ·obtain B|B:=lt_or_ge (g/256) 2
       ·linarith only[M,V,C,A,B,O,E,F,c,G,Q,P,K]
       ·linarith only[M,A,B,L,O,E,G,Q,H,U,K,W]
     ·obtain A|A:=lt_or_ge (g/256) 2
      ·linarith only[M,V,C,A,T,O,E,F,c,G,Q,H,K,x]
      ·linarith only[M,A,T,O,E,G,q,Q,H,U,K,W]

def T75L299 : ueU := ⟨2501,2505,-4999,-441,-2499,2943,-9999,2500,0⟩
theorem T75gL299 {j l:ℕ} (lj:l+3 ≤ j) (hl:4 ≤ l) : T75L299.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣16) pd
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(16:ℤ) ≤ 2^l:=show (2:ℤ)^4 ≤ 2^l from pow_le_pow_right₀ (by decide) hl
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L299,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have N:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have S:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have H:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have P:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have xb:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have L:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have m:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have xY:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have V:16 ≤ ((2:ℤ)^l):=by clear * - lh ii iv vn eu en;omega
  have C:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have M:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w:=by clear * - stp ii iv vn eu en;omega
  have W:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w:=by clear * - mov ii iv vn eu en;omega
  have B:g ≤ 0 ∧ 0 ≤ g:=by clear * - g0 ii iv vn eu en;omega
  have xa:w ≤ r+i:=by clear * - wi ii iv vn eu en;omega
  have K:0 ≤ w ∨ -w ≤ k:=by clear * - zero ii iv vn eu en;omega
  have O:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0:=by clear * - z3 ii iv vn eu en;omega
  have q:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k:=by clear * - z3 ii iv vn eu en;omega
  have A:i+v ≤ 0 ∨ e ≤ 0:=by clear * - nd ii iv vn eu en;omega
  have y:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w ∨ k ≤ 1:=by clear * - sh ii iv vn eu en;omega
  have G:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D):=by clear * - zl ii iv vn eu en;omega
  have E:g-((2:ℤ)^l*D) ≤ 16*((g-(2:ℤ)^l*D)/16) ∧ 16*((g-(2:ℤ)^l*D)/16) ≤ g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  have xZ:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e:=by clear * - er hh75 ii iv vn eu en;omega
  by_contra! hn
  have F:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2499)*g+(2943)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0:=by clear * - hn g0;omega
  obtain K|K:=K
  ·obtain G|G:=G
   ·obtain A|A:=A
    ·obtain x|x:=lt_or_ge ((r-e)/2) 0
     ·linarith only[x,C,P,xb]
     ·obtain M|M|M:=M
      ·linarith only[F,V,M,B,K,A,G,P,L,m]
      ·obtain y|y|y|y|y:=y
       ·linarith only[F,x,N,V,C,M,B,xa,A,y,G]
       ·obtain c|c:=lt_or_ge ((r-e)/2) 1
        ·linarith only[c,C,y,P]
        ·linarith only[F,c,N,V,C,M,B,xa,A,G,P]
       ·linarith only[F,x,N,V,C,M,B,xa,A,y,G]
       ·obtain c|c:=lt_or_ge ((r-e)/2) 1
        ·linarith only[c,S,C,xa,A,y,P]
        ·linarith only[F,c,N,V,C,M,B,xa,A,G,P]
       ·linarith only[S,V,M,xa,A,y]
      ·obtain s|s:=lt_or_ge e 1
       ·linarith only[F,s,M,B,K,A,G,xb,m]
       ·obtain c|c:=lt_or_ge k 1
        ·linarith only[x,s,c,S,C,M,A,m]
        ·linarith only[F,x,c,N,C,M,B,A,G,P]
    ·obtain M|M|M:=M
     ·linarith only[F,V,M,B,H,K,A,G,L,m]
     ·obtain O|O:=O
      ·linarith only[F,N,V,M,B,xa,O,A,G,xb]
      ·linarith only[F,N,V,M,B,H,O,A,G]
     ·obtain O|O:=O
      ·linarith only[F,M,B,K,O,A,G,xb,m]
      ·linarith only[F,M,B,H,K,O,A,G,m]
   ·obtain A|A:=A
    ·obtain x|x:=lt_or_ge ((r-e)/2) 0
     ·linarith only[x,C,P,xb]
     ·obtain M|M|M:=M
      ·obtain s|s:=lt_or_ge ((r-e)/2) 8
       ·linarith only[s,S,V,C,M,K,A,P,L]
       ·obtain c|c:=lt_or_ge e 1
        ·linarith only[F,s,c,C,B,K,A,G,L,m]
        ·obtain W|W|W|W|W:=W
         ·linarith only[F,s,V,C,M,W,B,K,A,P,m]
         ·linarith only[F,xY,V,W,B,K,A,P,L,m]
         ·linarith only[V,M,W]
         ·linarith only[V,M,W]
         ·obtain Q|Q:=lt_or_ge k 1
          ·obtain f|f:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
           ·linarith only[F,s,Q,f,C,B,K,A,E,P,m]
           ·obtain U|U:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
            ·linarith only[U,S,M,K,A,xZ,P,L]
            ·linarith only[U,c,Q,S,W,A,xZ,m]
          ·linarith only[F,s,Q,N,C,B,K,A,G,P]
      ·linarith only[F,N,V,M,B,xa,A,G,P,xb]
      ·obtain s|s:=lt_or_ge e 1
       ·linarith only[F,s,M,B,K,A,G,xb,m]
       ·obtain c|c:=lt_or_ge k 1
        ·linarith only[x,s,c,S,C,M,A,m]
        ·linarith only[F,x,c,N,C,B,K,A,G,P]
    ·obtain M|M|M:=M
     ·obtain xW|xW:=lt_or_ge ((r-e)/2) 8
      ·linarith only[xW,S,V,C,M,H,K,A,L]
      ·obtain W|W|W|W|W:=W
       ·linarith only[F,xW,V,C,M,W,B,H,K,A,m]
       ·linarith only[F,xY,V,W,B,H,K,A,L,m]
       ·linarith only[V,M,W]
       ·linarith only[V,M,W]
       ·obtain O|O:=O
        ·obtain T|T:=lt_or_ge w 1
         ·obtain Q|Q:=lt_or_ge i 1
          ·linarith only[F,xW,Q,C,B,K,O,A,G,L]
          ·obtain f|f:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
           ·linarith only[F,xW,T,Q,f,C,B,O,A,E,L]
           ·obtain U|U:=lt_or_ge ((r-e)/2) 16
            ·linarith only[U,f,S,C,B,H,K,A,G,E,L]
            ·obtain o|o:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 3
             ·linarith only[F,U,o,T,Q,C,B,O,A,E,L]
             ·obtain xc|xc:=lt_or_ge ((r-e)/2) 24
              ·linarith only[o,xc,S,C,B,H,K,A,G,E,L]
              ·obtain xd|xd:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 4
               ·linarith only[F,xc,xd,T,Q,C,B,O,A,E,L]
               ·obtain xe|xe:=lt_or_ge ((r-e)/2) 32
                ·linarith only[xd,xe,S,C,B,H,K,A,G,E,L]
                ·obtain xf|xf:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 5
                 ·linarith only[F,xe,xf,T,Q,C,B,O,A,E,L]
                 ·obtain xg|xg:=lt_or_ge ((r-e)/2) 40
                  ·linarith only[xf,xg,S,C,B,H,K,A,G,E,L]
                  ·obtain xh|xh:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 6
                   ·linarith only[F,xg,xh,T,Q,C,B,O,A,E,L]
                   ·obtain xi|xi:=lt_or_ge ((r-e)/2) 48
                    ·linarith only[xh,xi,S,C,B,H,K,A,G,E,L]
                    ·obtain xj|xj:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 7
                     ·linarith only[F,xi,xj,T,Q,C,B,O,A,E,L]
                     ·obtain xk|xk:=lt_or_ge ((r-e)/2) 56
                      ·linarith only[xj,xk,S,C,B,H,K,A,G,E,L]
                      ·obtain xl|xl:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 8
                       ·linarith only[F,xk,xl,T,Q,C,B,O,A,E,L]
                       ·obtain xm|xm:=lt_or_ge ((r-e)/2) 64
                        ·linarith only[xl,xm,S,C,B,H,K,A,G,E,L]
                        ·obtain xn|xn:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 9
                         ·linarith only[F,xm,xn,T,Q,C,B,O,A,E,L]
                         ·obtain xo|xo:=lt_or_ge ((r-e)/2) 72
                          ·linarith only[xn,xo,S,C,B,H,K,A,G,E,L]
                          ·obtain xp|xp:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 10
                           ·linarith only[F,xo,xp,T,Q,C,B,O,A,E,L]
                           ·obtain xq|xq:=lt_or_ge ((r-e)/2) 80
                            ·linarith only[xp,xq,S,C,B,H,K,A,G,E,L]
                            ·obtain xr|xr:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 11
                             ·linarith only[F,xq,xr,T,Q,C,B,O,A,E,L]
                             ·obtain xs|xs:=lt_or_ge ((r-e)/2) 88
                              ·linarith only[xr,xs,S,C,B,H,K,A,G,E,L]
                              ·obtain xt|xt:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 12
                               ·linarith only[F,xs,xt,T,Q,C,B,O,A,E,L]
                               ·obtain xu|xu:=lt_or_ge ((r-e)/2) 96
                                ·linarith only[xt,xu,S,C,B,H,K,A,G,E,L]
                                ·obtain xv|xv:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 13
                                 ·linarith only[F,xu,xv,T,Q,C,B,O,A,E,L]
                                 ·obtain xw|xw:=lt_or_ge ((r-e)/2) 104
                                  ·linarith only[xv,xw,S,C,B,H,K,A,G,E,L]
                                  ·obtain xx|xx:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 14
                                   ·linarith only[F,xw,xx,T,Q,C,B,O,A,E,L]
                                   ·obtain xy|xy:=lt_or_ge ((r-e)/2) 112
                                    ·linarith only[xx,xy,S,C,B,H,K,A,G,E,L]
                                    ·obtain xz|xz:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 15
                                     ·linarith only[F,xy,xz,T,Q,C,B,O,A,E,L]
                                     ·obtain xA|xA:=lt_or_ge ((r-e)/2) 120
                                      ·linarith only[xz,xA,S,C,B,H,K,A,G,E,L]
                                      ·obtain xB|xB:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 16
                                       ·linarith only[F,xA,xB,T,Q,C,B,O,A,E,L]
                                       ·obtain xC|xC:=lt_or_ge ((r-e)/2) 128
                                        ·linarith only[xB,xC,S,C,B,H,K,A,G,E,L]
                                        ·obtain xD|xD:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 17
                                         ·linarith only[F,xC,xD,T,Q,C,B,O,A,E,L]
                                         ·obtain xE|xE:=lt_or_ge ((r-e)/2) 136
                                          ·linarith only[xD,xE,S,C,B,H,K,A,G,E,L]
                                          ·obtain xF|xF:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 18
                                           ·linarith only[F,xE,xF,T,Q,C,B,O,A,E,L]
                                           ·obtain xG|xG:=lt_or_ge ((r-e)/2) 144
                                            ·linarith only[xF,xG,S,C,B,H,K,A,G,E,L]
                                            ·obtain xH|xH:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 19
                                             ·linarith only[F,xG,xH,T,Q,C,B,O,A,E,L]
                                             ·obtain xI|xI:=lt_or_ge ((r-e)/2) 152
                                              ·linarith only[xH,xI,S,C,B,H,K,A,G,E,L]
                                              ·obtain xJ|xJ:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 20
                                               ·linarith only[F,xI,xJ,T,Q,C,B,O,A,E,L]
                                               ·obtain xK|xK:=lt_or_ge ((r-e)/2) 160
                                                ·linarith only[xJ,xK,S,C,B,H,K,A,G,E,L]
                                                ·obtain xL|xL:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 21
                                                 ·linarith only[F,xK,xL,T,Q,C,B,O,A,E,L]
                                                 ·obtain xM|xM:=lt_or_ge ((r-e)/2) 168
                                                  ·linarith only[xL,xM,S,C,B,H,K,A,G,E,L]
                                                  ·obtain xN|xN:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 22
                                                   ·linarith only[F,xM,xN,T,Q,C,B,O,A,E,L]
                                                   ·obtain xO|xO:=lt_or_ge ((r-e)/2) 176
                                                    ·linarith only[xN,xO,S,C,B,H,K,A,G,E,L]
                                                    ·obtain xP|xP:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 23
                                                     ·linarith only[F,xO,xP,T,Q,C,B,O,A,E,L]
                                                     ·obtain xQ|xQ:=lt_or_ge ((r-e)/2) 184
                                                      ·linarith only[xP,xQ,S,C,B,H,K,A,G,E,L]
                                                      ·obtain xR|xR:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 24
                                                       ·linarith only[F,xQ,xR,T,Q,C,B,O,A,E,L]
                                                       ·obtain xS|xS:=lt_or_ge ((r-e)/2) 192
                                                        ·linarith only[xR,xS,S,C,B,H,K,A,G,E,L]
                                                        ·obtain xT|xT:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 25
                                                         ·linarith only[F,xS,xT,T,Q,C,B,O,A,E,L]
                                                         ·obtain xU|xU:=lt_or_ge ((r-e)/2) 200
                                                          ·linarith only[xT,xU,S,C,B,H,K,A,G,E,L]
                                                          ·obtain xV|xV:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 26
                                                           ·linarith only[F,xU,xV,T,Q,C,B,O,A,E,L]
                                                           ·linarith only[F,xV,B,H,K,O,A,G,E,L]
         ·linarith only[F,xW,T,C,B,H,A,G,L,m]
        ·obtain T|T:=lt_or_ge i 1
         ·linarith only[F,xW,T,C,B,K,A,G,L,m]
         ·obtain Q|Q:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
          ·linarith only[F,xW,T,Q,C,B,H,O,A,E,L]
          ·obtain f|f:=lt_or_ge ((r-e)/2) 16
           ·linarith only[Q,f,S,C,B,H,K,A,G,E,L]
           ·obtain U|U:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 3
            ·linarith only[F,U,T,f,C,B,H,O,A,E,L]
            ·obtain o|o:=lt_or_ge ((r-e)/2) 24
             ·linarith only[U,o,S,C,B,H,K,A,G,E,L]
             ·obtain xc|xc:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 4
              ·linarith only[F,o,xc,T,C,B,H,O,A,E,L]
              ·obtain xd|xd:=lt_or_ge ((r-e)/2) 32
               ·linarith only[xc,xd,S,C,B,H,K,A,G,E,L]
               ·obtain xe|xe:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 5
                ·linarith only[F,xd,xe,T,C,B,H,O,A,E,L]
                ·obtain xf|xf:=lt_or_ge ((r-e)/2) 40
                 ·linarith only[xe,xf,S,C,B,H,K,A,G,E,L]
                 ·obtain xg|xg:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 6
                  ·linarith only[F,xf,xg,T,C,B,H,O,A,E,L]
                  ·obtain xh|xh:=lt_or_ge ((r-e)/2) 48
                   ·linarith only[xg,xh,S,C,B,H,K,A,G,E,L]
                   ·obtain xi|xi:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 7
                    ·linarith only[F,xh,xi,T,C,B,H,O,A,E,L]
                    ·obtain xj|xj:=lt_or_ge ((r-e)/2) 56
                     ·linarith only[xi,xj,S,C,B,H,K,A,G,E,L]
                     ·obtain xk|xk:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 8
                      ·linarith only[F,xj,xk,T,C,B,H,O,A,E,L]
                      ·obtain xl|xl:=lt_or_ge ((r-e)/2) 64
                       ·linarith only[xk,xl,S,C,B,H,K,A,G,E,L]
                       ·obtain xm|xm:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 9
                        ·linarith only[F,xl,xm,T,C,B,H,O,A,E,L]
                        ·obtain xn|xn:=lt_or_ge ((r-e)/2) 72
                         ·linarith only[xm,xn,S,C,B,H,K,A,G,E,L]
                         ·obtain xo|xo:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 10
                          ·linarith only[F,xn,xo,T,C,B,H,O,A,E,L]
                          ·obtain xp|xp:=lt_or_ge ((r-e)/2) 80
                           ·linarith only[xo,xp,S,C,B,H,K,A,G,E,L]
                           ·obtain xq|xq:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 11
                            ·linarith only[F,xp,xq,T,C,B,H,O,A,E,L]
                            ·obtain xr|xr:=lt_or_ge ((r-e)/2) 88
                             ·linarith only[xq,xr,S,C,B,H,K,A,G,E,L]
                             ·obtain xs|xs:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 12
                              ·linarith only[F,xr,xs,T,C,B,H,O,A,E,L]
                              ·obtain xt|xt:=lt_or_ge ((r-e)/2) 96
                               ·linarith only[xs,xt,S,C,B,H,K,A,G,E,L]
                               ·obtain xu|xu:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 13
                                ·linarith only[F,xt,xu,T,C,B,H,O,A,E,L]
                                ·obtain xv|xv:=lt_or_ge ((r-e)/2) 104
                                 ·linarith only[xu,xv,S,C,B,H,K,A,G,E,L]
                                 ·obtain xw|xw:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 14
                                  ·linarith only[F,xv,xw,T,C,B,H,O,A,E,L]
                                  ·obtain xx|xx:=lt_or_ge ((r-e)/2) 112
                                   ·linarith only[xw,xx,S,C,B,H,K,A,G,E,L]
                                   ·obtain xy|xy:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 15
                                    ·linarith only[F,xx,xy,T,C,B,H,O,A,E,L]
                                    ·obtain xz|xz:=lt_or_ge ((r-e)/2) 120
                                     ·linarith only[xy,xz,S,C,B,H,K,A,G,E,L]
                                     ·obtain xA|xA:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 16
                                      ·linarith only[F,xz,xA,T,C,B,H,O,A,E,L]
                                      ·obtain xB|xB:=lt_or_ge ((r-e)/2) 128
                                       ·linarith only[xA,xB,S,C,B,H,K,A,G,E,L]
                                       ·obtain xC|xC:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 17
                                        ·linarith only[F,xB,xC,T,C,B,H,O,A,E,L]
                                        ·obtain xD|xD:=lt_or_ge ((r-e)/2) 136
                                         ·linarith only[xC,xD,S,C,B,H,K,A,G,E,L]
                                         ·obtain xE|xE:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 18
                                          ·linarith only[F,xD,xE,T,C,B,H,O,A,E,L]
                                          ·obtain xF|xF:=lt_or_ge ((r-e)/2) 144
                                           ·linarith only[xE,xF,S,C,B,H,K,A,G,E,L]
                                           ·obtain xG|xG:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 19
                                            ·linarith only[F,xF,xG,T,C,B,H,O,A,E,L]
                                            ·obtain xH|xH:=lt_or_ge ((r-e)/2) 152
                                             ·linarith only[xG,xH,S,C,B,H,K,A,G,E,L]
                                             ·obtain xI|xI:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 20
                                              ·linarith only[F,xH,xI,T,C,B,H,O,A,E,L]
                                              ·obtain xJ|xJ:=lt_or_ge ((r-e)/2) 160
                                               ·linarith only[xI,xJ,S,C,B,H,K,A,G,E,L]
                                               ·obtain xK|xK:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 21
                                                ·linarith only[F,xJ,xK,T,C,B,H,O,A,E,L]
                                                ·obtain xL|xL:=lt_or_ge ((r-e)/2) 168
                                                 ·linarith only[xK,xL,S,C,B,H,K,A,G,E,L]
                                                 ·obtain xM|xM:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 22
                                                  ·linarith only[F,xL,xM,T,C,B,H,O,A,E,L]
                                                  ·obtain xN|xN:=lt_or_ge ((r-e)/2) 176
                                                   ·linarith only[xM,xN,S,C,B,H,K,A,G,E,L]
                                                   ·obtain xO|xO:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 23
                                                    ·linarith only[F,xN,xO,T,C,B,H,O,A,E,L]
                                                    ·obtain xP|xP:=lt_or_ge ((r-e)/2) 184
                                                     ·linarith only[xO,xP,S,C,B,H,K,A,G,E,L]
                                                     ·obtain xQ|xQ:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 24
                                                      ·linarith only[F,xP,xQ,T,C,B,H,O,A,E,L]
                                                      ·obtain xR|xR:=lt_or_ge ((r-e)/2) 192
                                                       ·linarith only[xQ,xR,S,C,B,H,K,A,G,E,L]
                                                       ·obtain xS|xS:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 25
                                                        ·linarith only[F,xR,xS,T,C,B,H,O,A,E,L]
                                                        ·obtain xT|xT:=lt_or_ge ((r-e)/2) 200
                                                         ·linarith only[xS,xT,S,C,B,H,K,A,G,E,L]
                                                         ·obtain xU|xU:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 26
                                                          ·linarith only[F,xT,xU,T,C,B,H,O,A,E,L]
                                                          ·linarith only[F,xU,T,B,H,K,A,G,E,L]
     ·linarith only[F,N,V,M,B,H,xa,K,A,G]
     ·obtain O|O:=O
      ·linarith only[F,M,B,K,O,A,G,xb,m]
      ·linarith only[F,M,B,H,K,O,A,G,m]
  ·obtain G|G:=G
   ·obtain A|A:=A
    ·obtain x|x:=lt_or_ge ((r-e)/2) 0
     ·linarith only[x,C,P,xb]
     ·obtain M|M|M:=M
      ·linarith only[F,N,V,M,B,K,A,G,P,m]
      ·obtain y|y|y|y|y:=y
       ·linarith only[F,x,N,V,C,M,B,xa,A,y,G]
       ·obtain c|c:=lt_or_ge ((r-e)/2) 1
        ·linarith only[c,C,y,P]
        ·linarith only[F,c,N,V,C,M,B,xa,A,G,P]
       ·linarith only[F,x,N,V,C,M,B,xa,A,y,G]
       ·obtain c|c:=lt_or_ge ((r-e)/2) 1
        ·linarith only[c,S,C,xa,A,y,P]
        ·linarith only[F,c,N,V,C,M,B,xa,A,G,P]
       ·linarith only[S,V,M,xa,A,y]
      ·obtain s|s:=lt_or_ge e 1
       ·linarith only[F,s,N,M,B,A,G,xb,m]
       ·obtain c|c:=lt_or_ge k 1
        ·linarith only[x,s,c,S,C,M,A,m]
        ·linarith only[F,x,c,N,C,M,B,A,G,P]
    ·obtain M|M|M:=M
     ·linarith only[F,N,V,M,B,H,K,A,G,m]
     ·obtain O|O:=O
      ·linarith only[F,N,V,M,B,xa,O,A,G,xb]
      ·linarith only[F,N,V,M,B,H,O,A,G]
     ·obtain O|O:=O
      ·linarith only[F,N,M,B,O,A,G,xb,m]
      ·linarith only[F,N,M,B,H,O,A,G,m]
   ·obtain A|A:=A
    ·obtain x|x:=lt_or_ge ((r-e)/2) 0
     ·linarith only[x,C,P,xb]
     ·obtain M|M|M:=M
      ·obtain s|s:=lt_or_ge e 1
       ·linarith only[F,s,N,V,M,B,K,A,G,m]
       ·obtain c|c:=lt_or_ge ((r-e)/2) 8
        ·linarith only[c,V,C,M,K,P]
        ·obtain W|W|W|W|W:=W
         ·linarith only[F,c,N,C,W,B,K,A,P,m]
         ·linarith only[F,N,xY,V,W,B,K,A,P,m]
         ·linarith only[V,M,W]
         ·linarith only[V,M,W]
         ·obtain Q|Q:=lt_or_ge k 1
          ·obtain f|f:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
           ·linarith only[F,c,Q,f,C,B,K,A,E,P,m]
           ·obtain U|U:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
            ·linarith only[U,M,K,xZ,P]
            ·linarith only[U,s,Q,S,W,A,xZ,m]
          ·obtain f|f:=lt_or_ge w 0
           ·obtain U|U:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
            ·linarith only[F,U,c,Q,f,N,C,B,A,E,P]
            ·obtain o|o:=lt_or_ge ((r-e)/2) 16
             ·linarith only[U,o,C,B,K,G,E,P]
             ·obtain xc|xc:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 3
              ·linarith only[F,o,xc,Q,f,N,C,B,A,E,P]
              ·obtain xd|xd:=lt_or_ge ((r-e)/2) 24
               ·linarith only[xc,xd,C,B,K,G,E,P]
               ·obtain xe|xe:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 4
                ·linarith only[F,xd,xe,Q,f,N,C,B,A,E,P]
                ·obtain xf|xf:=lt_or_ge ((r-e)/2) 32
                 ·linarith only[xe,xf,C,B,K,G,E,P]
                 ·obtain xg|xg:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 5
                  ·linarith only[F,xf,xg,Q,f,N,C,B,A,E,P]
                  ·obtain xh|xh:=lt_or_ge ((r-e)/2) 40
                   ·linarith only[xg,xh,C,B,K,G,E,P]
                   ·obtain xi|xi:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 6
                    ·linarith only[F,xh,xi,Q,f,N,C,B,A,E,P]
                    ·obtain xj|xj:=lt_or_ge ((r-e)/2) 48
                     ·linarith only[xi,xj,C,B,K,G,E,P]
                     ·obtain xk|xk:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 7
                      ·linarith only[F,xj,xk,Q,f,N,C,B,A,E,P]
                      ·obtain xl|xl:=lt_or_ge ((r-e)/2) 56
                       ·linarith only[xk,xl,C,B,K,G,E,P]
                       ·obtain xm|xm:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 8
                        ·linarith only[F,xl,xm,Q,f,N,C,B,A,E,P]
                        ·obtain xn|xn:=lt_or_ge ((r-e)/2) 64
                         ·linarith only[xm,xn,C,B,K,G,E,P]
                         ·obtain xo|xo:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 9
                          ·linarith only[F,xn,xo,Q,f,N,C,B,A,E,P]
                          ·obtain xp|xp:=lt_or_ge ((r-e)/2) 72
                           ·linarith only[xo,xp,C,B,K,G,E,P]
                           ·obtain xq|xq:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 10
                            ·linarith only[F,xp,xq,Q,f,N,C,B,A,E,P]
                            ·obtain xr|xr:=lt_or_ge ((r-e)/2) 80
                             ·linarith only[xq,xr,C,B,K,G,E,P]
                             ·obtain xs|xs:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 11
                              ·linarith only[F,xr,xs,Q,f,N,C,B,A,E,P]
                              ·obtain xt|xt:=lt_or_ge ((r-e)/2) 88
                               ·linarith only[xs,xt,C,B,K,G,E,P]
                               ·obtain xu|xu:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 12
                                ·linarith only[F,xt,xu,Q,f,N,C,B,A,E,P]
                                ·obtain xv|xv:=lt_or_ge ((r-e)/2) 96
                                 ·linarith only[xu,xv,C,B,K,G,E,P]
                                 ·obtain xw|xw:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 13
                                  ·linarith only[F,xv,xw,Q,f,N,C,B,A,E,P]
                                  ·obtain xx|xx:=lt_or_ge ((r-e)/2) 104
                                   ·linarith only[xw,xx,C,B,K,G,E,P]
                                   ·obtain xy|xy:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 14
                                    ·linarith only[F,xx,xy,Q,f,N,C,B,A,E,P]
                                    ·obtain xz|xz:=lt_or_ge ((r-e)/2) 112
                                     ·linarith only[xy,xz,C,B,K,G,E,P]
                                     ·obtain xA|xA:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 15
                                      ·linarith only[F,xz,xA,Q,f,N,C,B,A,E,P]
                                      ·obtain xB|xB:=lt_or_ge ((r-e)/2) 120
                                       ·linarith only[xA,xB,C,B,K,G,E,P]
                                       ·obtain xC|xC:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 16
                                        ·linarith only[F,xB,xC,Q,f,N,C,B,A,E,P]
                                        ·obtain xD|xD:=lt_or_ge ((r-e)/2) 128
                                         ·linarith only[xC,xD,C,B,K,G,E,P]
                                         ·obtain xE|xE:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 17
                                          ·linarith only[F,xD,xE,Q,f,N,C,B,A,E,P]
                                          ·obtain xF|xF:=lt_or_ge ((r-e)/2) 136
                                           ·linarith only[xE,xF,C,B,K,G,E,P]
                                           ·obtain xG|xG:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 18
                                            ·linarith only[F,xF,xG,Q,f,N,C,B,A,E,P]
                                            ·obtain xH|xH:=lt_or_ge ((r-e)/2) 144
                                             ·linarith only[xG,xH,C,B,K,G,E,P]
                                             ·obtain xI|xI:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 19
                                              ·linarith only[F,xH,xI,Q,f,N,C,B,A,E,P]
                                              ·obtain xJ|xJ:=lt_or_ge ((r-e)/2) 152
                                               ·linarith only[xI,xJ,C,B,K,G,E,P]
                                               ·obtain xK|xK:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 20
                                                ·linarith only[F,xJ,xK,Q,f,N,C,B,A,E,P]
                                                ·obtain xL|xL:=lt_or_ge ((r-e)/2) 160
                                                 ·linarith only[xK,xL,C,B,K,G,E,P]
                                                 ·obtain xM|xM:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 21
                                                  ·linarith only[F,xL,xM,Q,f,N,C,B,A,E,P]
                                                  ·obtain xN|xN:=lt_or_ge ((r-e)/2) 168
                                                   ·linarith only[xM,xN,C,B,K,G,E,P]
                                                   ·obtain xO|xO:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 22
                                                    ·linarith only[F,xN,xO,Q,f,N,C,B,A,E,P]
                                                    ·obtain xP|xP:=lt_or_ge ((r-e)/2) 176
                                                     ·linarith only[xO,xP,C,B,K,G,E,P]
                                                     ·obtain xQ|xQ:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 23
                                                      ·linarith only[F,xP,xQ,Q,f,N,C,B,A,E,P]
                                                      ·obtain xR|xR:=lt_or_ge ((r-e)/2) 184
                                                       ·linarith only[xQ,xR,C,B,K,G,E,P]
                                                       ·obtain xS|xS:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 24
                                                        ·linarith only[F,xR,xS,Q,f,N,C,B,A,E,P]
                                                        ·obtain xT|xT:=lt_or_ge ((r-e)/2) 192
                                                         ·linarith only[xS,xT,C,B,K,G,E,P]
                                                         ·obtain xU|xU:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 25
                                                          ·linarith only[F,xT,xU,Q,f,N,C,B,A,E,P]
                                                          ·obtain xV|xV:=lt_or_ge ((r-e)/2) 200
                                                           ·linarith only[xU,xV,C,B,K,G,E,P]
                                                           ·obtain xX|xX:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 26
                                                            ·linarith only[F,xV,xX,Q,f,N,C,B,A,E,P]
                                                            ·linarith only[F,xX,Q,N,B,K,A,G,E,P]
           ·linarith only[F,c,Q,f,N,C,B,A,G,P]
      ·linarith only[F,N,V,M,B,xa,A,G,P,xb]
      ·obtain s|s:=lt_or_ge e 1
       ·linarith only[F,s,N,B,K,A,G,xb,m]
       ·obtain c|c:=lt_or_ge k 1
        ·linarith only[x,s,c,S,C,M,A,m]
        ·linarith only[F,x,c,N,C,M,B,A,G,P]
    ·obtain O|O:=O
     ·linarith only[F,N,B,K,O,A,G,xb,m]
     ·obtain M|M|M:=M
      ·obtain s|s:=lt_or_ge i 1
       ·obtain q|q|q:=q
        ·linarith only[F,N,V,M,B,K,q,A,G,m]
        ·linarith only[F,s,V,M,B,K,q,A,G,m]
        ·obtain T|T:=lt_or_ge v 1
         ·linarith only[F,T,N,V,M,B,O,q,A,G]
         ·obtain Q|Q:=lt_or_ge ((r-e)/2) 9
          ·linarith only[Q,V,C,M,q,A]
          ·obtain W|W|W|W|W:=W
           ·linarith only[F,Q,N,C,W,B,H,q,A,m]
           ·linarith only[F,N,xY,V,W,B,H,q,A,m]
           ·linarith only[V,M,W]
           ·linarith only[V,M,W]
           ·obtain U|U:=lt_or_ge k 2
            ·linarith only[U,s,T,q,m]
            ·obtain o|o:=lt_or_ge w 0
             ·obtain xc|xc:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
              ·linarith only[F,U,o,xc,Q,N,C,B,H,A,E]
              ·obtain xd|xd:=lt_or_ge ((r-e)/2) 17
               ·linarith only[xc,xd,C,B,q,A,G,E]
               ·obtain xe|xe:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 3
                ·linarith only[F,U,o,xd,xe,N,C,B,H,A,E]
                ·obtain xf|xf:=lt_or_ge ((r-e)/2) 25
                 ·linarith only[xe,xf,C,B,q,A,G,E]
                 ·obtain xg|xg:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 4
                  ·linarith only[F,U,o,xf,xg,N,C,B,H,A,E]
                  ·obtain xh|xh:=lt_or_ge ((r-e)/2) 33
                   ·linarith only[xg,xh,C,B,q,A,G,E]
                   ·obtain xi|xi:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 5
                    ·linarith only[F,U,o,xh,xi,N,C,B,H,A,E]
                    ·obtain xj|xj:=lt_or_ge ((r-e)/2) 41
                     ·linarith only[xi,xj,C,B,q,A,G,E]
                     ·obtain xk|xk:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 6
                      ·linarith only[F,U,o,xj,xk,N,C,B,H,A,E]
                      ·obtain xl|xl:=lt_or_ge ((r-e)/2) 49
                       ·linarith only[xk,xl,C,B,q,A,G,E]
                       ·obtain xm|xm:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 7
                        ·linarith only[F,U,o,xl,xm,N,C,B,H,A,E]
                        ·obtain xn|xn:=lt_or_ge ((r-e)/2) 57
                         ·linarith only[xm,xn,C,B,q,A,G,E]
                         ·obtain xo|xo:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 8
                          ·linarith only[F,U,o,xn,xo,N,C,B,H,A,E]
                          ·obtain xp|xp:=lt_or_ge ((r-e)/2) 65
                           ·linarith only[xo,xp,C,B,q,A,G,E]
                           ·obtain xq|xq:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 9
                            ·linarith only[F,U,o,xp,xq,N,C,B,H,A,E]
                            ·obtain xr|xr:=lt_or_ge ((r-e)/2) 73
                             ·linarith only[xq,xr,C,B,q,A,G,E]
                             ·obtain xs|xs:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 10
                              ·linarith only[F,U,o,xr,xs,N,C,B,H,A,E]
                              ·obtain xt|xt:=lt_or_ge ((r-e)/2) 81
                               ·linarith only[xs,xt,C,B,q,A,G,E]
                               ·obtain xu|xu:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 11
                                ·linarith only[F,U,o,xt,xu,N,C,B,H,A,E]
                                ·obtain xv|xv:=lt_or_ge ((r-e)/2) 89
                                 ·linarith only[xu,xv,C,B,q,A,G,E]
                                 ·obtain xw|xw:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 12
                                  ·linarith only[F,U,o,xv,xw,N,C,B,H,A,E]
                                  ·obtain xx|xx:=lt_or_ge ((r-e)/2) 97
                                   ·linarith only[xw,xx,C,B,q,A,G,E]
                                   ·obtain xy|xy:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 13
                                    ·linarith only[F,U,o,xx,xy,N,C,B,H,A,E]
                                    ·obtain xz|xz:=lt_or_ge ((r-e)/2) 105
                                     ·linarith only[xy,xz,C,B,q,A,G,E]
                                     ·obtain xA|xA:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 14
                                      ·linarith only[F,U,o,xz,xA,N,C,B,H,A,E]
                                      ·obtain xB|xB:=lt_or_ge ((r-e)/2) 113
                                       ·linarith only[xA,xB,C,B,q,A,G,E]
                                       ·obtain xC|xC:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 15
                                        ·linarith only[F,U,o,xB,xC,N,C,B,H,A,E]
                                        ·obtain xD|xD:=lt_or_ge ((r-e)/2) 121
                                         ·linarith only[xC,xD,C,B,q,A,G,E]
                                         ·obtain xE|xE:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 16
                                          ·linarith only[F,U,o,xD,xE,N,C,B,H,A,E]
                                          ·obtain xF|xF:=lt_or_ge ((r-e)/2) 129
                                           ·linarith only[xE,xF,C,B,q,A,G,E]
                                           ·obtain xG|xG:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 17
                                            ·linarith only[F,U,o,xF,xG,N,C,B,H,A,E]
                                            ·obtain xH|xH:=lt_or_ge ((r-e)/2) 137
                                             ·linarith only[xG,xH,C,B,q,A,G,E]
                                             ·obtain xI|xI:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 18
                                              ·linarith only[F,U,o,xH,xI,N,C,B,H,A,E]
                                              ·obtain xJ|xJ:=lt_or_ge ((r-e)/2) 145
                                               ·linarith only[xI,xJ,C,B,q,A,G,E]
                                               ·obtain xK|xK:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 19
                                                ·linarith only[F,U,o,xJ,xK,N,C,B,H,A,E]
                                                ·obtain xL|xL:=lt_or_ge ((r-e)/2) 153
                                                 ·linarith only[xK,xL,C,B,q,A,G,E]
                                                 ·obtain xM|xM:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 20
                                                  ·linarith only[F,U,o,xL,xM,N,C,B,H,A,E]
                                                  ·obtain xN|xN:=lt_or_ge ((r-e)/2) 161
                                                   ·linarith only[xM,xN,C,B,q,A,G,E]
                                                   ·obtain xO|xO:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 21
                                                    ·linarith only[F,U,o,xN,xO,N,C,B,H,A,E]
                                                    ·obtain xP|xP:=lt_or_ge ((r-e)/2) 169
                                                     ·linarith only[xO,xP,C,B,q,A,G,E]
                                                     ·obtain xQ|xQ:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 22
                                                      ·linarith only[F,U,o,xP,xQ,N,C,B,H,A,E]
                                                      ·obtain xR|xR:=lt_or_ge ((r-e)/2) 177
                                                       ·linarith only[xQ,xR,C,B,q,A,G,E]
                                                       ·obtain xS|xS:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 23
                                                        ·linarith only[F,U,o,xR,xS,N,C,B,H,A,E]
                                                        ·obtain xT|xT:=lt_or_ge ((r-e)/2) 185
                                                         ·linarith only[xS,xT,C,B,q,A,G,E]
                                                         ·obtain xU|xU:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 24
                                                          ·linarith only[F,U,o,xT,xU,N,C,B,H,A,E]
                                                          ·obtain xV|xV:=lt_or_ge ((r-e)/2) 193
                                                           ·linarith only[xU,xV,C,B,q,A,G,E]
                                                           ·obtain xX|xX:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 25
                                                            ·linarith only[F,U,o,xV,xX,N,C,B,H,A,E]
                                                            ·obtain ya|ya:=lt_or_ge ((r-e)/2) 201
                                                             ·linarith only[xX,ya,C,B,q,A,G,E]
                                                             ·obtain yb|yb:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 26
                                                              ·linarith only[F,U,o,ya,yb,N,C,B,H,A,E]
                                                              ·linarith only[F,U,yb,N,B,H,q,A,G,E]
             ·linarith only[F,U,o,Q,C,B,H,A,G,m]
       ·linarith only[F,s,V,M,B,H,K,O,A,G]
      ·linarith only[F,N,V,M,B,H,xa,O,A,G]
      ·linarith only[F,N,M,B,H,O,A,G,m]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have O:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have B:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have C:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have M:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have E:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have F:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have G:16 ≤ ((2:ℤ)^l):=by clear * - lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have K:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have N:g ≤ r:=by clear * - gr ii iv vn eu en;omega
  have A:2*g ≤ w+r ∨ 2*g-i ≤ r:=by clear * - far ii iv vn eu en;omega
  by_contra! hn
  have L:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2499)*g+(2943)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0:=by clear * - hn;omega
  obtain A|A:=A
  ·linarith only[L,F,G,H,B,K,N,A,C,E]
  ·linarith only[L,F,G,H,B,K,A,C,M,E]
 ·have T:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have c:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have U:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have B:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have f:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have H:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have K:16 ≤ ((2:ℤ)^l):=by clear * - lh ii iv vn eu en;omega
  have L:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have M:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have m:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have A:k ≤ r-w ∧ r-w ≤ k:=by clear * - kn ii iv vn eu en;omega
  have V:g-((2:ℤ)^l*D) ≤ r+i:=by clear * - lg ii iv vn eu en;omega
  have P:v ≤ 0 ∨ 2 ≤ r:=by clear * - vr ii iv vn eu en;omega
  have E:g-((2:ℤ)^l*D) ≤ 16*((g-(2:ℤ)^l*D)/16) ∧ 16*((g-(2:ℤ)^l*D)/16) ≤ g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have N:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2499)*g+(2943)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0:=by clear * - hn;omega
  obtain S|S:=lt_or_ge ((r-e)/2) 0
  ·linarith only[S,L,B,f]
  ·obtain O|O:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
   ·obtain P|P:=P
    ·obtain F|F:=lt_or_ge e 1
     ·linarith only[N,O,F,K,M,A,V,P,E,f,H]
     ·obtain G|G:=lt_or_ge k 0
      ·linarith only[S,F,G,c,L,U,A,H]
      ·obtain C|C:=lt_or_ge i 1
       ·obtain Q|Q:=lt_or_ge k 1
        ·linarith only[S,F,C,Q,c,L,A,H]
        ·linarith only[N,S,O,Q,T,K,L,M,A,P,E,B]
       ·linarith only[N,S,O,G,C,K,L,M,A,P,E,B]
    ·obtain F|F:=lt_or_ge i 1
     ·obtain G|G:=lt_or_ge v 1
      ·linarith only[N,O,G,T,K,M,A,P,E,B,H]
      ·obtain C|C:=lt_or_ge ((r-e)/2) 1
       ·linarith only[C,L,P,B]
       ·obtain Q|Q:=lt_or_ge k 3
        ·linarith only[F,G,C,Q,L,m,A,H]
        ·linarith only[N,O,C,Q,T,K,L,M,m,A,E,B]
     ·linarith only[N,O,F,K,M,U,A,P,E,B,H]
   ·obtain W|W:=lt_or_ge i 1
    ·obtain F|F:=lt_or_ge v 1
     ·linarith only[N,O,W,F,K,M,A,V,E,B,H]
     ·obtain G|G:=lt_or_ge ((r-e)/2) 8
      ·linarith only[O,W,G,L,V,E,B]
      ·obtain C|C:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
       ·linarith only[N,G,C,T,K,L,M,U,A,E,B,H]
       ·linarith only[N,C,T,K,M,U,A,V,E,B,H]
    ·linarith only[N,O,W,K,M,U,A,V,E,B,H]
 ·have step2:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 1*(2:ℤ)^l ∨ 3*(2:ℤ)^l ≤ k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 1 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p ≤ 0 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step4:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 3*(2:ℤ)^l ∨ 5*(2:ℤ)^l ≤ k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 2 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p ≤ 1 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step6:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 5*(2:ℤ)^l ∨ 7*(2:ℤ)^l ≤ k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 3 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p ≤ 2 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step8:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 7*(2:ℤ)^l ∨ 9*(2:ℤ)^l ≤ k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 4 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p ≤ 3 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step10:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 9*(2:ℤ)^l ∨ 11*(2:ℤ)^l ≤ k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 5 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p ≤ 4 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step12:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 11*(2:ℤ)^l ∨ 13*(2:ℤ)^l ≤ k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 6 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p ≤ 5 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step14:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 13*(2:ℤ)^l ∨ 15*(2:ℤ)^l ≤ k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 7 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p ≤ 6 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step16:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 15*(2:ℤ)^l ∨ 17*(2:ℤ)^l ≤ k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 8 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p ≤ 7 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have gap75:g ≤ 8*(2:ℤ)^l ∨ 16*(2:ℤ)^l ≤ g:=by
    rcases le_or_gt g (8*(2:ℤ)^l) with e0|e0
    ·exact Or.inl e0
    right
    have v75:=Int.le_of_dvd (sub_pos.mpr e0) (dvd_sub gg dvd_rfl)
    omega
  have C:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have N:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have E:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have O:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have P:0 ≤ a:=by clear * - an ii iv vn eu en;omega
  have K:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have F:16 ≤ ((2:ℤ)^l):=by clear * - lh ii iv vn eu en;omega
  have Q:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have L:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w:=by clear * - wm ii iv vn eu en;omega
  have M:w ≤ 2*r+i-4*v:=by clear * - wv ii iv vn eu en;omega
  have S:5*w ≤ 4*g+4*r-2*e+5*i+2:=by clear * - wp ii iv vn eu en;omega
  have G:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a:=by clear * - va ii iv vn eu en;omega
  have A:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ 9*((2:ℤ)^l) ∨ 11*((2:ℤ)^l) ≤ k-r+w:=by clear * - step10 ii iv vn eu en;omega
  have B:g ≤ 8*((2:ℤ)^l) ∨ 16*((2:ℤ)^l) ≤ g:=by clear * - gap75 ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2499)*g+(2943)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0:=by clear * - hn;omega
  obtain A|A|A:=A
  ·linarith only[H,C,P,F,Q,N,L,M,A,E,O]
  ·linarith only[H,C,P,K,F,Q,N,L,A,E,O]
  ·obtain B|B:=B
   ·obtain G|G:=G
    ·linarith only[H,C,K,F,M,S,G,A,B,E]
    ·linarith only[H,C,K,F,L,M,S,G,A,B,E]
   ·linarith only[H,C,P,K,F,N,L,M,B,E,O]

def T75L302 : ueU := ⟨2501,2505,-4999,-441,-2500,6551,-9999,2500,0⟩
theorem T75gL302 {j l:ℕ} (lj:l+3 ≤ j) (hl:4 ≤ l) : T75L302.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣16) pd
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(16:ℤ) ≤ 2^l:=show (2:ℤ)^4 ≤ 2^l from pow_le_pow_right₀ (by decide) hl
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L302,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have K:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have y:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have P:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have L:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have x:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have xa:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have T:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have xX:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have N:16 ≤ ((2:ℤ)^l):=by clear * - lh ii iv vn eu en;omega
  have B:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have H:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w:=by clear * - stp ii iv vn eu en;omega
  have c:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w:=by clear * - mov ii iv vn eu en;omega
  have E:g ≤ 0 ∧ 0 ≤ g:=by clear * - g0 ii iv vn eu en;omega
  have s:w ≤ r+i:=by clear * - wi ii iv vn eu en;omega
  have M:0 ≤ w ∨ -w ≤ k:=by clear * - zero ii iv vn eu en;omega
  have V:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0:=by clear * - z3 ii iv vn eu en;omega
  have U:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k:=by clear * - z3 ii iv vn eu en;omega
  have A:i+v ≤ 0 ∨ e ≤ 0:=by clear * - nd ii iv vn eu en;omega
  have q:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w ∨ k ≤ 1:=by clear * - sh ii iv vn eu en;omega
  have F:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D):=by clear * - zl ii iv vn eu en;omega
  have G:g-((2:ℤ)^l*D) ≤ 16*((g-(2:ℤ)^l*D)/16) ∧ 16*((g-(2:ℤ)^l*D)/16) ≤ g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  have xW:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e:=by clear * - er hh75 ii iv vn eu en;omega
  by_contra! hn
  have C:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2500)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0:=by clear * - hn g0;omega
  obtain M|M:=M
  ·obtain F|F:=F
   ·obtain A|A:=A
    ·obtain o|o:=lt_or_ge ((r-e)/2) 0
     ·linarith only[o,B,L,x]
     ·obtain H|H|H:=H
      ·linarith only[C,N,H,E,M,A,F,L,xa,T]
      ·obtain q|q|q|q|q:=q
       ·linarith only[C,o,K,N,B,H,E,s,A,q,F]
       ·obtain O|O:=lt_or_ge ((r-e)/2) 1
        ·linarith only[O,B,q,L]
        ·linarith only[C,O,K,N,B,H,E,s,A,F,L]
       ·linarith only[C,o,K,N,B,H,E,s,A,q,F]
       ·obtain O|O:=lt_or_ge ((r-e)/2) 1
        ·linarith only[O,y,B,s,A,q,L]
        ·linarith only[C,O,K,N,B,H,E,s,A,F,L]
       ·linarith only[y,N,H,s,A,q]
      ·obtain f|f:=lt_or_ge e 1
       ·linarith only[C,f,H,E,M,A,F,x,T]
       ·obtain O|O:=lt_or_ge k 1
        ·linarith only[o,f,O,y,B,H,A,T]
        ·linarith only[C,o,O,K,B,H,E,A,F,L]
    ·obtain H|H|H:=H
     ·linarith only[C,N,H,E,P,M,A,F,xa,T]
     ·obtain V|V:=V
      ·linarith only[C,K,N,H,E,s,V,A,F,x]
      ·linarith only[C,K,N,H,E,P,V,A,F]
     ·obtain V|V:=V
      ·linarith only[C,H,E,M,V,A,F,x,T]
      ·linarith only[C,H,E,P,M,V,A,F,T]
   ·obtain A|A:=A
    ·obtain o|o:=lt_or_ge ((r-e)/2) 0
     ·linarith only[o,B,L,x]
     ·obtain H|H|H:=H
      ·obtain f|f:=lt_or_ge ((r-e)/2) 8
       ·linarith only[f,y,N,B,H,M,A,L,xa]
       ·obtain O|O:=lt_or_ge e 1
        ·linarith only[C,f,O,B,E,M,A,F,xa,T]
        ·obtain c|c|c|c|c:=c
         ·linarith only[C,f,N,B,H,c,E,M,A,L,T]
         ·linarith only[C,xX,N,c,E,M,A,L,xa,T]
         ·linarith only[N,H,c]
         ·linarith only[N,H,c]
         ·obtain Q|Q:=lt_or_ge k 1
          ·obtain W|W:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
           ·linarith only[C,f,Q,W,B,M,A,G,L,T]
           ·obtain S|S:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
            ·linarith only[S,y,H,M,A,xW,L,xa]
            ·linarith only[S,O,Q,y,c,A,xW,T]
          ·linarith only[C,f,Q,K,B,E,M,A,F,L]
      ·linarith only[C,K,N,H,E,s,A,F,L,x]
      ·obtain f|f:=lt_or_ge e 1
       ·linarith only[C,f,H,E,M,A,F,x,T]
       ·obtain O|O:=lt_or_ge k 1
        ·linarith only[o,f,O,y,B,H,A,T]
        ·linarith only[C,o,O,K,B,E,M,A,F,L]
    ·obtain H|H|H:=H
     ·obtain xY|xY:=lt_or_ge i 1
      ·linarith only[C,xY,N,H,E,M,A,F,xa,T]
      ·linarith only[C,xY,N,H,E,P,M,A,F,xa]
     ·linarith only[C,K,N,H,E,P,s,M,A,F]
     ·obtain V|V:=V
      ·linarith only[C,H,E,M,V,A,F,x,T]
      ·linarith only[C,H,E,P,M,V,A,F,T]
  ·obtain F|F:=F
   ·obtain A|A:=A
    ·obtain o|o:=lt_or_ge ((r-e)/2) 0
     ·linarith only[o,B,L,x]
     ·obtain H|H|H:=H
      ·linarith only[C,K,N,H,E,M,A,F,L,T]
      ·obtain q|q|q|q|q:=q
       ·linarith only[C,o,K,N,B,H,E,s,A,q,F]
       ·obtain O|O:=lt_or_ge ((r-e)/2) 1
        ·linarith only[O,B,q,L]
        ·linarith only[C,O,K,N,B,H,E,s,A,F,L]
       ·linarith only[C,o,K,N,B,H,E,s,A,q,F]
       ·obtain O|O:=lt_or_ge ((r-e)/2) 1
        ·linarith only[O,y,B,s,A,q,L]
        ·linarith only[C,O,K,N,B,H,E,s,A,F,L]
       ·linarith only[y,N,H,s,A,q]
      ·obtain f|f:=lt_or_ge e 1
       ·linarith only[C,f,K,H,E,A,F,x,T]
       ·obtain O|O:=lt_or_ge k 1
        ·linarith only[o,f,O,y,B,H,A,T]
        ·linarith only[C,o,O,K,B,H,E,A,F,L]
    ·obtain H|H|H:=H
     ·linarith only[C,K,N,H,E,P,M,A,F,T]
     ·obtain V|V:=V
      ·linarith only[C,K,N,H,E,s,V,A,F,x]
      ·linarith only[C,K,N,H,E,P,V,A,F]
     ·obtain V|V:=V
      ·linarith only[C,K,H,E,V,A,F,x,T]
      ·linarith only[C,K,H,E,P,V,A,F,T]
   ·obtain A|A:=A
    ·obtain o|o:=lt_or_ge ((r-e)/2) 0
     ·linarith only[o,B,L,x]
     ·obtain H|H|H:=H
      ·obtain f|f:=lt_or_ge e 1
       ·linarith only[C,f,K,N,H,E,M,A,F,T]
       ·obtain O|O:=lt_or_ge ((r-e)/2) 8
        ·linarith only[O,N,B,H,M,L]
        ·obtain c|c|c|c|c:=c
         ·linarith only[C,O,K,B,c,E,M,A,L,T]
         ·linarith only[C,K,xX,N,c,E,M,A,L,T]
         ·linarith only[N,H,c]
         ·linarith only[N,H,c]
         ·obtain Q|Q:=lt_or_ge k 1
          ·obtain W|W:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
           ·linarith only[C,O,Q,W,B,M,A,G,L,T]
           ·obtain S|S:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
            ·linarith only[S,H,M,xW,L]
            ·linarith only[S,f,Q,y,c,A,xW,T]
          ·obtain W|W:=lt_or_ge w 0
           ·obtain S|S:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
            ·linarith only[C,S,O,Q,W,K,B,A,G,L]
            ·obtain m|m:=lt_or_ge ((r-e)/2) 16
             ·linarith only[S,m,B,E,M,F,G,L]
             ·obtain xb|xb:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 3
              ·linarith only[C,m,xb,Q,W,K,B,A,G,L]
              ·obtain xc|xc:=lt_or_ge ((r-e)/2) 24
               ·linarith only[xb,xc,B,E,M,F,G,L]
               ·obtain xd|xd:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 4
                ·linarith only[C,xc,xd,Q,W,K,B,A,G,L]
                ·obtain xe|xe:=lt_or_ge ((r-e)/2) 32
                 ·linarith only[xd,xe,B,E,M,F,G,L]
                 ·obtain xf|xf:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 5
                  ·linarith only[C,xe,xf,Q,W,K,B,A,G,L]
                  ·obtain xg|xg:=lt_or_ge ((r-e)/2) 40
                   ·linarith only[xf,xg,B,E,M,F,G,L]
                   ·obtain xh|xh:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 6
                    ·linarith only[C,xg,xh,Q,W,K,B,A,G,L]
                    ·obtain xi|xi:=lt_or_ge ((r-e)/2) 48
                     ·linarith only[xh,xi,B,E,M,F,G,L]
                     ·obtain xj|xj:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 7
                      ·linarith only[C,xi,xj,Q,W,K,B,A,G,L]
                      ·obtain xk|xk:=lt_or_ge ((r-e)/2) 56
                       ·linarith only[xj,xk,B,E,M,F,G,L]
                       ·obtain xl|xl:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 8
                        ·linarith only[C,xk,xl,Q,W,K,B,A,G,L]
                        ·obtain xm|xm:=lt_or_ge ((r-e)/2) 64
                         ·linarith only[xl,xm,B,E,M,F,G,L]
                         ·obtain xn|xn:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 9
                          ·linarith only[C,xm,xn,Q,W,K,B,A,G,L]
                          ·obtain xo|xo:=lt_or_ge ((r-e)/2) 72
                           ·linarith only[xn,xo,B,E,M,F,G,L]
                           ·obtain xp|xp:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 10
                            ·linarith only[C,xo,xp,Q,W,K,B,A,G,L]
                            ·obtain xq|xq:=lt_or_ge ((r-e)/2) 80
                             ·linarith only[xp,xq,B,E,M,F,G,L]
                             ·obtain xr|xr:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 11
                              ·linarith only[C,xq,xr,Q,W,K,B,A,G,L]
                              ·obtain xs|xs:=lt_or_ge ((r-e)/2) 88
                               ·linarith only[xr,xs,B,E,M,F,G,L]
                               ·obtain xt|xt:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 12
                                ·linarith only[C,xs,xt,Q,W,K,B,A,G,L]
                                ·obtain xu|xu:=lt_or_ge ((r-e)/2) 96
                                 ·linarith only[xt,xu,B,E,M,F,G,L]
                                 ·obtain xv|xv:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 13
                                  ·linarith only[C,xu,xv,Q,W,K,B,A,G,L]
                                  ·obtain xw|xw:=lt_or_ge ((r-e)/2) 104
                                   ·linarith only[xv,xw,B,E,M,F,G,L]
                                   ·obtain xx|xx:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 14
                                    ·linarith only[C,xw,xx,Q,W,K,B,A,G,L]
                                    ·obtain xy|xy:=lt_or_ge ((r-e)/2) 112
                                     ·linarith only[xx,xy,B,E,M,F,G,L]
                                     ·obtain xz|xz:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 15
                                      ·linarith only[C,xy,xz,Q,W,K,B,A,G,L]
                                      ·obtain xA|xA:=lt_or_ge ((r-e)/2) 120
                                       ·linarith only[xz,xA,B,E,M,F,G,L]
                                       ·obtain xB|xB:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 16
                                        ·linarith only[C,xA,xB,Q,W,K,B,A,G,L]
                                        ·obtain xC|xC:=lt_or_ge ((r-e)/2) 128
                                         ·linarith only[xB,xC,B,E,M,F,G,L]
                                         ·obtain xD|xD:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 17
                                          ·linarith only[C,xC,xD,Q,W,K,B,A,G,L]
                                          ·obtain xE|xE:=lt_or_ge ((r-e)/2) 136
                                           ·linarith only[xD,xE,B,E,M,F,G,L]
                                           ·obtain xF|xF:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 18
                                            ·linarith only[C,xE,xF,Q,W,K,B,A,G,L]
                                            ·obtain xG|xG:=lt_or_ge ((r-e)/2) 144
                                             ·linarith only[xF,xG,B,E,M,F,G,L]
                                             ·obtain xH|xH:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 19
                                              ·linarith only[C,xG,xH,Q,W,K,B,A,G,L]
                                              ·obtain xI|xI:=lt_or_ge ((r-e)/2) 152
                                               ·linarith only[xH,xI,B,E,M,F,G,L]
                                               ·obtain xJ|xJ:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 20
                                                ·linarith only[C,xI,xJ,Q,W,K,B,A,G,L]
                                                ·obtain xK|xK:=lt_or_ge ((r-e)/2) 160
                                                 ·linarith only[xJ,xK,B,E,M,F,G,L]
                                                 ·obtain xL|xL:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 21
                                                  ·linarith only[C,xK,xL,Q,W,K,B,A,G,L]
                                                  ·obtain xM|xM:=lt_or_ge ((r-e)/2) 168
                                                   ·linarith only[xL,xM,B,E,M,F,G,L]
                                                   ·obtain xN|xN:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 22
                                                    ·linarith only[C,xM,xN,Q,W,K,B,A,G,L]
                                                    ·obtain xO|xO:=lt_or_ge ((r-e)/2) 176
                                                     ·linarith only[xN,xO,B,E,M,F,G,L]
                                                     ·obtain xP|xP:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 23
                                                      ·linarith only[C,xO,xP,Q,W,K,B,A,G,L]
                                                      ·obtain xQ|xQ:=lt_or_ge ((r-e)/2) 184
                                                       ·linarith only[xP,xQ,B,E,M,F,G,L]
                                                       ·obtain xR|xR:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 24
                                                        ·linarith only[C,xQ,xR,Q,W,K,B,A,G,L]
                                                        ·obtain xS|xS:=lt_or_ge ((r-e)/2) 192
                                                         ·linarith only[xR,xS,B,E,M,F,G,L]
                                                         ·obtain xT|xT:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 25
                                                          ·linarith only[C,xS,xT,Q,W,K,B,A,G,L]
                                                          ·obtain xU|xU:=lt_or_ge ((r-e)/2) 200
                                                           ·linarith only[xT,xU,B,E,M,F,G,L]
                                                           ·obtain xV|xV:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 26
                                                            ·linarith only[C,xU,xV,Q,W,K,B,A,G,L]
                                                            ·linarith only[C,xV,Q,K,E,M,A,F,G,L]
           ·linarith only[C,O,Q,W,K,B,E,A,F,L]
      ·linarith only[C,K,N,H,E,s,A,F,L,x]
      ·obtain f|f:=lt_or_ge e 1
       ·linarith only[C,f,K,E,M,A,F,x,T]
       ·obtain O|O:=lt_or_ge k 1
        ·linarith only[o,f,O,y,B,H,A,T]
        ·linarith only[C,o,O,K,B,H,E,A,F,L]
    ·obtain V|V:=V
     ·linarith only[C,K,E,M,V,A,F,x,T]
     ·obtain H|H|H:=H
      ·obtain f|f:=lt_or_ge i 1
       ·obtain U|U|U:=U
        ·linarith only[C,K,N,H,E,M,U,A,F,T]
        ·linarith only[C,f,N,H,E,M,U,A,F,T]
        ·obtain xZ|xZ:=lt_or_ge v 1
         ·linarith only[C,xZ,K,N,H,E,V,U,A,F]
         ·obtain Q|Q:=lt_or_ge ((r-e)/2) 9
          ·linarith only[Q,N,B,H,U,A]
          ·obtain c|c|c|c|c:=c
           ·linarith only[C,Q,K,B,c,E,P,U,A,T]
           ·linarith only[C,K,xX,N,c,E,P,U,A,T]
           ·linarith only[N,H,c]
           ·linarith only[N,H,c]
           ·obtain S|S:=lt_or_ge k 2
            ·linarith only[S,f,xZ,U,T]
            ·obtain m|m:=lt_or_ge w 0
             ·obtain xb|xb:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
              ·linarith only[C,S,m,xb,Q,K,B,P,A,G]
              ·obtain xc|xc:=lt_or_ge ((r-e)/2) 17
               ·linarith only[xb,xc,B,E,U,A,F,G]
               ·obtain xd|xd:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 3
                ·linarith only[C,S,m,xc,xd,K,B,P,A,G]
                ·obtain xe|xe:=lt_or_ge ((r-e)/2) 25
                 ·linarith only[xd,xe,B,E,U,A,F,G]
                 ·obtain xf|xf:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 4
                  ·linarith only[C,S,m,xe,xf,K,B,P,A,G]
                  ·obtain xg|xg:=lt_or_ge ((r-e)/2) 33
                   ·linarith only[xf,xg,B,E,U,A,F,G]
                   ·obtain xh|xh:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 5
                    ·linarith only[C,S,m,xg,xh,K,B,P,A,G]
                    ·obtain xi|xi:=lt_or_ge ((r-e)/2) 41
                     ·linarith only[xh,xi,B,E,U,A,F,G]
                     ·obtain xj|xj:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 6
                      ·linarith only[C,S,m,xi,xj,K,B,P,A,G]
                      ·obtain xk|xk:=lt_or_ge ((r-e)/2) 49
                       ·linarith only[xj,xk,B,E,U,A,F,G]
                       ·obtain xl|xl:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 7
                        ·linarith only[C,S,m,xk,xl,K,B,P,A,G]
                        ·obtain xm|xm:=lt_or_ge ((r-e)/2) 57
                         ·linarith only[xl,xm,B,E,U,A,F,G]
                         ·obtain xn|xn:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 8
                          ·linarith only[C,S,m,xm,xn,K,B,P,A,G]
                          ·obtain xo|xo:=lt_or_ge ((r-e)/2) 65
                           ·linarith only[xn,xo,B,E,U,A,F,G]
                           ·obtain xp|xp:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 9
                            ·linarith only[C,S,m,xo,xp,K,B,P,A,G]
                            ·obtain xq|xq:=lt_or_ge ((r-e)/2) 73
                             ·linarith only[xp,xq,B,E,U,A,F,G]
                             ·obtain xr|xr:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 10
                              ·linarith only[C,S,m,xq,xr,K,B,P,A,G]
                              ·obtain xs|xs:=lt_or_ge ((r-e)/2) 81
                               ·linarith only[xr,xs,B,E,U,A,F,G]
                               ·obtain xt|xt:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 11
                                ·linarith only[C,S,m,xs,xt,K,B,P,A,G]
                                ·obtain xu|xu:=lt_or_ge ((r-e)/2) 89
                                 ·linarith only[xt,xu,B,E,U,A,F,G]
                                 ·obtain xv|xv:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 12
                                  ·linarith only[C,S,m,xu,xv,K,B,P,A,G]
                                  ·obtain xw|xw:=lt_or_ge ((r-e)/2) 97
                                   ·linarith only[xv,xw,B,E,U,A,F,G]
                                   ·obtain xx|xx:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 13
                                    ·linarith only[C,S,m,xw,xx,K,B,P,A,G]
                                    ·obtain xy|xy:=lt_or_ge ((r-e)/2) 105
                                     ·linarith only[xx,xy,B,E,U,A,F,G]
                                     ·obtain xz|xz:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 14
                                      ·linarith only[C,S,m,xy,xz,K,B,P,A,G]
                                      ·obtain xA|xA:=lt_or_ge ((r-e)/2) 113
                                       ·linarith only[xz,xA,B,E,U,A,F,G]
                                       ·obtain xB|xB:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 15
                                        ·linarith only[C,S,m,xA,xB,K,B,P,A,G]
                                        ·obtain xC|xC:=lt_or_ge ((r-e)/2) 121
                                         ·linarith only[xB,xC,B,E,U,A,F,G]
                                         ·obtain xD|xD:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 16
                                          ·linarith only[C,S,m,xC,xD,K,B,P,A,G]
                                          ·obtain xE|xE:=lt_or_ge ((r-e)/2) 129
                                           ·linarith only[xD,xE,B,E,U,A,F,G]
                                           ·obtain xF|xF:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 17
                                            ·linarith only[C,S,m,xE,xF,K,B,P,A,G]
                                            ·obtain xG|xG:=lt_or_ge ((r-e)/2) 137
                                             ·linarith only[xF,xG,B,E,U,A,F,G]
                                             ·obtain xH|xH:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 18
                                              ·linarith only[C,S,m,xG,xH,K,B,P,A,G]
                                              ·obtain xI|xI:=lt_or_ge ((r-e)/2) 145
                                               ·linarith only[xH,xI,B,E,U,A,F,G]
                                               ·obtain xJ|xJ:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 19
                                                ·linarith only[C,S,m,xI,xJ,K,B,P,A,G]
                                                ·obtain xK|xK:=lt_or_ge ((r-e)/2) 153
                                                 ·linarith only[xJ,xK,B,E,U,A,F,G]
                                                 ·obtain xL|xL:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 20
                                                  ·linarith only[C,S,m,xK,xL,K,B,P,A,G]
                                                  ·obtain xM|xM:=lt_or_ge ((r-e)/2) 161
                                                   ·linarith only[xL,xM,B,E,U,A,F,G]
                                                   ·obtain xN|xN:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 21
                                                    ·linarith only[C,S,m,xM,xN,K,B,P,A,G]
                                                    ·obtain xO|xO:=lt_or_ge ((r-e)/2) 169
                                                     ·linarith only[xN,xO,B,E,U,A,F,G]
                                                     ·obtain xP|xP:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 22
                                                      ·linarith only[C,S,m,xO,xP,K,B,P,A,G]
                                                      ·obtain xQ|xQ:=lt_or_ge ((r-e)/2) 177
                                                       ·linarith only[xP,xQ,B,E,U,A,F,G]
                                                       ·obtain xR|xR:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 23
                                                        ·linarith only[C,S,m,xQ,xR,K,B,P,A,G]
                                                        ·obtain xS|xS:=lt_or_ge ((r-e)/2) 185
                                                         ·linarith only[xR,xS,B,E,U,A,F,G]
                                                         ·obtain xT|xT:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 24
                                                          ·linarith only[C,S,m,xS,xT,K,B,P,A,G]
                                                          ·obtain xU|xU:=lt_or_ge ((r-e)/2) 193
                                                           ·linarith only[xT,xU,B,E,U,A,F,G]
                                                           ·obtain xV|xV:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 25
                                                            ·linarith only[C,S,m,xU,xV,K,B,P,A,G]
                                                            ·obtain ya|ya:=lt_or_ge ((r-e)/2) 201
                                                             ·linarith only[xV,ya,B,E,U,A,F,G]
                                                             ·obtain yb|yb:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 26
                                                              ·linarith only[C,S,m,ya,yb,K,B,P,A,G]
                                                              ·linarith only[C,S,yb,K,E,P,U,A,F,G]
             ·linarith only[C,S,m,Q,B,E,P,A,F,T]
       ·linarith only[C,f,N,H,E,P,M,V,A,F]
      ·linarith only[C,K,N,H,E,P,s,V,A,F]
      ·linarith only[C,K,H,E,P,V,A,F,T]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have L:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have C:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have M:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have E:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have F:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have G:16 ≤ ((2:ℤ)^l):=by clear * - lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have N:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have O:g ≤ r:=by clear * - gr ii iv vn eu en;omega
  have A:5*g ≤ 4*r ∨ 2*g ≤ w+r:=by clear * - fd ii iv vn eu en;omega
  by_contra! hn
  have K:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2500)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0:=by clear * - hn;omega
  obtain A|A:=A
  ·linarith only[K,B,F,G,H,L,A,C,M,E]
  ·linarith only[K,B,F,G,H,N,O,A,C,E]
 ·have N:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have c:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have T:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have B:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have f:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have G:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have E:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have m:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have C:k ≤ r-w ∧ r-w ≤ k:=by clear * - kn ii iv vn eu en;omega
  have O:g-((2:ℤ)^l*D) ≤ r+i:=by clear * - lg ii iv vn eu en;omega
  have M:v ≤ 0 ∨ 2 ≤ r:=by clear * - vr ii iv vn eu en;omega
  have H:g-((2:ℤ)^l*D) ≤ 16*((g-(2:ℤ)^l*D)/16) ∧ 16*((g-(2:ℤ)^l*D)/16) ≤ g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have K:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2500)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0:=by clear * - hn;omega
  obtain Q|Q:=lt_or_ge ((r-e)/2) 0
  ·linarith only[Q,E,B,f]
  ·obtain U|U:=lt_or_ge e 1
   ·linarith only[K,U,N,m,C,O,f,G]
   ·obtain V|V:=lt_or_ge k 0
    ·linarith only[Q,U,V,c,E,T,C,G]
    ·obtain M|M:=M
     ·obtain L|L:=lt_or_ge i 1
      ·obtain A|A:=lt_or_ge k 1
       ·linarith only[Q,U,L,A,c,E,C,G]
       ·obtain F|F:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
        ·linarith only[K,Q,A,F,N,E,C,M,H,B]
        ·linarith only[K,F,N,C,O,M,H,B,G]
      ·obtain A|A:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
       ·linarith only[K,Q,V,L,A,E,C,M,H,B]
       ·linarith only[K,L,A,C,O,M,H,B,G]
     ·obtain L|L:=lt_or_ge i 1
      ·obtain A|A:=lt_or_ge ((r-e)/2) 1
       ·linarith only[A,E,M,B]
       ·obtain F|F:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
        ·obtain S|S:=lt_or_ge v 1
         ·linarith only[K,A,F,S,N,E,C,H,B,G]
         ·obtain P|P:=lt_or_ge k 3
          ·linarith only[U,L,A,S,P,E,C,G]
          ·linarith only[K,A,F,P,N,E,T,C,H,B]
        ·obtain S|S:=lt_or_ge v 1
         ·linarith only[K,F,S,N,C,O,H,B,G]
         ·obtain P|P:=lt_or_ge ((r-e)/2) 8
          ·linarith only[L,F,P,E,O,H,B]
          ·obtain W|W:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
           ·linarith only[K,P,W,N,E,T,C,H,B,G]
           ·linarith only[K,W,N,m,C,O,H,B,G]
      ·obtain A|A:=lt_or_ge ((r-e)/2) 1
       ·linarith only[A,E,M,B]
       ·obtain F|F:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
        ·linarith only[K,L,A,F,E,T,C,H,B,G]
        ·linarith only[K,L,F,T,C,O,H,B,G]
 ·have step2:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 1*(2:ℤ)^l ∨ 3*(2:ℤ)^l ≤ k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 1 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p ≤ 0 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step4:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 3*(2:ℤ)^l ∨ 5*(2:ℤ)^l ≤ k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 2 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p ≤ 1 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step6:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 5*(2:ℤ)^l ∨ 7*(2:ℤ)^l ≤ k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 3 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p ≤ 2 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step8:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 7*(2:ℤ)^l ∨ 9*(2:ℤ)^l ≤ k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 4 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p ≤ 3 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step10:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 9*(2:ℤ)^l ∨ 11*(2:ℤ)^l ≤ k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 5 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p ≤ 4 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step12:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 11*(2:ℤ)^l ∨ 13*(2:ℤ)^l ≤ k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 6 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p ≤ 5 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step14:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 13*(2:ℤ)^l ∨ 15*(2:ℤ)^l ≤ k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 7 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p ≤ 6 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step16:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 15*(2:ℤ)^l ∨ 17*(2:ℤ)^l ≤ k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 8 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p ≤ 7 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have gap75:g ≤ 8*(2:ℤ)^l ∨ 16*(2:ℤ)^l ≤ g:=by
    rcases le_or_gt g (8*(2:ℤ)^l) with e0|e0
    ·exact Or.inl e0
    right
    have v75:=Int.le_of_dvd (sub_pos.mpr e0) (dvd_sub gg dvd_rfl)
    omega
  have C:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have N:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have E:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have O:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have P:0 ≤ a:=by clear * - an ii iv vn eu en;omega
  have K:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have F:16 ≤ ((2:ℤ)^l):=by clear * - lh ii iv vn eu en;omega
  have Q:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have L:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w:=by clear * - wm ii iv vn eu en;omega
  have M:w ≤ 2*r+i-4*v:=by clear * - wv ii iv vn eu en;omega
  have S:5*w ≤ 4*g+4*r-2*e+5*i+2:=by clear * - wp ii iv vn eu en;omega
  have G:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a:=by clear * - va ii iv vn eu en;omega
  have A:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ 9*((2:ℤ)^l) ∨ 11*((2:ℤ)^l) ≤ k-r+w:=by clear * - step10 ii iv vn eu en;omega
  have B:g ≤ 8*((2:ℤ)^l) ∨ 16*((2:ℤ)^l) ≤ g:=by clear * - gap75 ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2500)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0:=by clear * - hn;omega
  obtain A|A|A:=A
  ·linarith only[H,C,P,F,Q,N,L,M,A,E,O]
  ·linarith only[H,C,P,K,F,Q,N,L,A,E,O]
  ·obtain B|B:=B
   ·obtain G|G:=G
    ·linarith only[H,C,K,F,M,S,G,A,B,E]
    ·linarith only[H,C,K,F,L,M,S,G,A,B,E]
   ·linarith only[H,C,P,K,F,N,L,M,B,E,O]

def T75L118 : ueU := ⟨2501,2505,1,-500,-2499,3002,-9999,2500,0⟩
theorem T75gL118 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=3) : T75L118.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:8∣(2:ℤ)^l:=show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣8) pd
 have gd:64∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=8:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L118,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have N:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have s:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have L:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have C:0 ≤ e:=by clear * - en ii iv vn eu en;omega
  have x:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have U:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have V:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have M:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have m:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have H:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8:=by clear * - lh ii iv vn eu en;omega
  have T:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have A:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w:=by clear * - stp ii iv vn eu en;omega
  have O:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w:=by clear * - mov ii iv vn eu en;omega
  have E:g ≤ 0 ∧ 0 ≤ g:=by clear * - g0 ii iv vn eu en;omega
  have f:w ≤ r+i:=by clear * - wi ii iv vn eu en;omega
  have K:0 ≤ w ∨ -w ≤ k:=by clear * - zero ii iv vn eu en;omega
  have B:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0:=by clear * - z3 ii iv vn eu en;omega
  have Q:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k:=by clear * - z3 ii iv vn eu en;omega
  have S:i+v ≤ 0 ∨ e ≤ 0:=by clear * - nd ii iv vn eu en;omega
  have G:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D):=by clear * - zl ii iv vn eu en;omega
  have P:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-8 ≤ 2*8*((k-r+w-8)/16) ∧ 2*8*((k-r+w-8)/16) ≤ k-r+w-8:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have F:1+(2501)*k+(2505)*r+(1)*e+(-500)*w+(-2499)*g+(3002)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0:=by clear * - hn g0;omega
  obtain K|K:=K
  ·obtain P|P:=P
   ·obtain A|A|A:=A
    ·linarith only[F,H,A,E,L,K,C,P,V,M]
    ·linarith only[F,N,H,A,E,L,f,K,C,P]
    ·obtain B|B:=B
     ·linarith only[F,A,E,K,B,C,P,U,M]
     ·linarith only[F,A,E,L,K,B,C,P,M]
   ·obtain G|G:=G
    ·obtain A|A|A:=A
     ·linarith only[F,H,A,E,L,K,G,C,V,M]
     ·obtain B|B:=B
      ·linarith only[F,H,A,E,f,K,B,G,C,U]
      ·linarith only[F,N,H,A,E,L,B,G,C]
     ·obtain B|B:=B
      ·linarith only[F,N,E,f,B,G,C,U,M]
      ·linarith only[F,A,E,L,K,B,G,C,M]
    ·obtain A|A|A:=A
     ·obtain W|W:=lt_or_ge ((r-e)/2) 4
      ·obtain S|S:=S
       ·linarith only[W,s,H,T,A,K,S,x,V]
       ·linarith only[W,s,H,T,A,L,K,S,V]
      ·obtain O|O|O|O|O:=O
       ·linarith only[F,W,H,T,A,O,E,L,K,C,M]
       ·linarith only[F,m,H,O,E,L,K,C,V,M]
       ·linarith only[H,A,O]
       ·linarith only[H,A,O]
       ·obtain B|B:=B
        ·linarith only[F,W,m,H,T,E,K,B,G,C,V]
        ·obtain c|c:=lt_or_ge i 1
         ·linarith only[F,W,c,T,E,K,G,C,V,M]
         ·linarith only[F,W,c,m,H,T,O,E,L,B,C]
     ·linarith only[F,N,H,A,E,L,f,K,G,C]
     ·obtain B|B:=B
      ·linarith only[F,A,E,K,B,G,C,U,M]
      ·linarith only[F,A,E,L,K,B,G,C,M]
  ·obtain G|G:=G
   ·obtain P|P:=P
    ·obtain B|B:=B
     ·linarith only[F,N,E,K,B,C,P,U,M]
     ·linarith only[F,N,E,L,B,G,C,P,M]
    ·obtain A|A|A:=A
     ·linarith only[F,N,H,A,E,L,K,G,C,M]
     ·obtain B|B:=B
      ·linarith only[F,N,H,A,E,f,B,G,C,U]
      ·linarith only[F,N,H,A,E,L,B,G,C]
     ·obtain B|B:=B
      ·linarith only[F,N,E,f,B,G,C,U,M]
      ·linarith only[F,N,A,E,L,B,G,C,M]
   ·obtain B|B:=B
    ·linarith only[F,N,E,K,B,G,C,U,M]
    ·obtain P|P:=P
     ·obtain A|A|A:=A
      ·linarith only[F,N,H,A,E,L,K,C,P,M]
      ·linarith only[F,N,H,A,E,L,B,G,C]
      ·linarith only[F,N,A,E,L,B,C,P,M]
     ·obtain A|A|A:=A
      ·obtain q|q:=lt_or_ge i 1
       ·obtain Q|Q|Q:=Q
        ·linarith only[F,N,H,A,E,K,Q,G,C,M]
        ·linarith only[F,q,H,A,E,K,Q,G,C,M]
        ·obtain c|c:=lt_or_ge v 1
         ·linarith only[F,c,N,H,A,E,B,Q,G,C]
         ·obtain o|o:=lt_or_ge ((r-e)/2) 5
          ·obtain S|S:=S
           ·linarith only[c,N,S]
           ·linarith only[o,H,T,A,Q,S]
          ·obtain O|O|O|O|O:=O
           ·linarith only[F,o,N,T,O,E,L,Q,C,M]
           ·linarith only[F,N,m,H,O,E,L,Q,C,M]
           ·linarith only[H,A,O]
           ·linarith only[H,A,O]
           ·linarith only[F,o,N,m,H,T,O,E,L,C,M]
       ·linarith only[F,q,H,A,E,L,K,B,G,C]
      ·linarith only[F,N,H,A,E,L,B,G,C]
      ·linarith only[F,N,A,E,L,B,G,C,M]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have C:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have M:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have E:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have F:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have G:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8:=by clear * - lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have K:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have N:g ≤ r:=by clear * - gr ii iv vn eu en;omega
  have A:2*g ≤ w+r ∨ 2*g-i ≤ r:=by clear * - far ii iv vn eu en;omega
  by_contra! hn
  have L:1+(2501)*k+(2505)*r+(1)*e+(-500)*w+(-2499)*g+(3002)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0:=by clear * - hn;omega
  obtain A|A:=A
  ·linarith only[L,B,F,G,H,C,K,N,A,E]
  ·linarith only[L,B,F,G,H,C,K,A,M,E]
 ·have P:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have M:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have c:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have f:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have B:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have C:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8:=by clear * - lh ii iv vn eu en;omega
  have Q:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have E:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have F:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have A:k ≤ r-w ∧ r-w ≤ k:=by clear * - kn ii iv vn eu en;omega
  have K:g-((2:ℤ)^l*D) ≤ r+i:=by clear * - lg ii iv vn eu en;omega
  have N:v ≤ 0 ∨ 2 ≤ r:=by clear * - vr ii iv vn eu en;omega
  have G:g-((2:ℤ)^l*D) ≤ 8*((g-(2:ℤ)^l*D)/8) ∧ 8*((g-(2:ℤ)^l*D)/8) ≤ g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2505)*r+(1)*e+(-500)*w+(-2499)*g+(3002)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0:=by clear * - hn;omega
  obtain L|L:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 1
  ·obtain N|N:=N
   ·linarith only[H,L,C,E,F,A,K,N,G,f,B]
   ·linarith only[H,L,P,C,E,M,F,A,N,G,B]
  ·obtain O|O:=lt_or_ge i 1
   ·obtain S|S:=lt_or_ge v 1
    ·linarith only[H,L,O,S,C,E,F,A,K,G,B]
    ·obtain T|T:=lt_or_ge ((r-e)/2) 4
     ·linarith only[L,O,T,Q,K,G,c]
     ·obtain U|U:=lt_or_ge k 5
      ·linarith only[O,S,T,U,Q,F,A,B]
      ·obtain V|V:=lt_or_ge ((r-e)/2) 5
       ·linarith only[H,U,V,P,C,Q,E,M,A,K,c]
       ·obtain W|W:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 2
        ·linarith only[H,V,W,P,C,Q,E,M,F,A,G,B]
        ·linarith only[H,W,P,C,E,M,F,A,K,G,B]
   ·linarith only[H,L,O,C,E,M,F,A,K,G,B]
 ·have m:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have o:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have L:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have xb:0 ≤ e:=by clear * - en ii iv vn eu en;omega
  have s:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have U:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have Q:0 ≤ a:=by clear * - an ii iv vn eu en;omega
  have P:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have G:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8:=by clear * - lh ii iv vn eu en;omega
  have B:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have c:k-r+w ≤ 8*((k-r+w)/8) ∧ 8*((k-r+w)/8) ≤ k-r+w:=by clear * - td ii iv vn eu en;omega
  have C:g ≤ 8*8*(g/64) ∧ 8*8*(g/64) ≤ g:=by clear * - gd ii iv vn eu en;omega
  have x:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have S:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have A:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w:=by clear * - wm ii iv vn eu en;omega
  have y:w ≤ 2*r+i-4*v:=by clear * - wv ii iv vn eu en;omega
  have W:5*w ≤ 4*g+4*r-2*e+5*i+2:=by clear * - wp ii iv vn eu en;omega
  have F:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a:=by clear * - va ii iv vn eu en;omega
  have f:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-8 ≤ 2*8*((k-r+w-8)/16) ∧ 2*8*((k-r+w-8)/16) ≤ k-r+w-8:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have N:1+(2501)*k+(2505)*r+(1)*e+(-500)*w+(-2499)*g+(3002)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0:=by clear * - hn;omega
  obtain f|f:=f
  ·linarith only[N,m,Q,G,x,L,S,A,y,f,U]
  ·obtain q|q:=lt_or_ge ((k-r+w)/8) 11
   ·obtain H|H:=lt_or_ge ((k-r+w-8)/16) 5
    ·obtain O|O:=lt_or_ge ((r-e)/2) 24
     ·linarith only[H,O,o,Q,G,B,x,L,A,f,s,U]
     ·obtain E|E:=lt_or_ge ((k-r+w)/8) 9
      ·linarith only[N,E,m,Q,P,G,c,x,L,S,A,U]
      ·obtain M|M:=lt_or_ge (g/64) 2
       ·obtain F|F:=F
        ·linarith only[N,O,E,M,Q,P,G,B,c,C,S,A,F,U]
        ·obtain K|K:=lt_or_ge i 1
         ·obtain T|T:=lt_or_ge v 1
          ·linarith only[N,H,O,K,T,P,B,x,S,A,F,f,U]
          ·obtain xa|xa:=lt_or_ge ((r-e)/2) 25
           ·linarith only[H,K,T,xa,G,B,x,A,F,f,s,U]
           ·linarith only[N,E,M,xa,m,P,G,B,c,C,L,S,A,F]
         ·linarith only[N,H,O,K,P,G,B,L,S,A,F,f,U]
       ·linarith only[N,H,M,m,Q,P,G,C,L,S,A,f,U]
    ·linarith only[q,H,c,f]
   ·obtain H|H:=lt_or_ge ((r-e)/2) 22
    ·obtain O|O:=lt_or_ge e 1
     ·linarith only[H,O,o,Q,G,B,x,L,A,y]
     ·obtain E|E:=lt_or_ge ((r-e)/2) 21
      ·linarith only[E,o,Q,G,B,x,L,A,y,s]
      ·obtain M|M:=lt_or_ge k 45
       ·obtain V|V:=lt_or_ge (g/64) 2
        ·linarith only[q,O,E,M,V,o,B,c,C,L,W]
        ·linarith only[H,V,o,Q,B,C,L,A,W,s]
       ·obtain V|V:=lt_or_ge i 1
        ·obtain K|K:=lt_or_ge k 46
         ·obtain T|T:=lt_or_ge (g/64) 2
          ·linarith only[q,O,E,V,K,T,B,c,C,W]
          ·linarith only[H,V,T,Q,B,C,A,W,s]
         ·obtain F|F:=F
          ·obtain xa|xa:=lt_or_ge (g/64) 2
           ·linarith only[N,O,E,K,xa,m,P,G,B,C,W,F]
           ·linarith only[H,V,xa,Q,B,C,A,W,s]
          ·linarith only[H,V,G,B,x,A,W,F,s]
        ·obtain K|K:=lt_or_ge (g/64) 2
         ·linarith only[N,O,E,M,V,K,P,G,B,C,L,W]
         ·linarith only[H,K,o,Q,B,C,L,A,W,s]
    ·obtain O|O:=lt_or_ge k 45
     ·obtain E|E:=lt_or_ge (g/64) 2
      ·linarith only[q,H,O,E,o,B,c,C,L,W,xb]
      ·linarith only[q,O,E,o,Q,c,C,L,A,U]
     ·obtain E|E:=lt_or_ge i 1
      ·obtain M|M:=lt_or_ge k 46
       ·obtain V|V:=lt_or_ge (g/64) 2
        ·linarith only[q,H,E,M,V,B,c,C,W,xb]
        ·linarith only[q,E,M,V,o,Q,c,C,A,U]
       ·obtain F|F:=F
        ·obtain K|K:=lt_or_ge (g/64) 2
         ·linarith only[N,H,M,K,m,P,G,B,C,S,W,F]
         ·linarith only[N,E,K,Q,P,G,C,S,A,y,F,U]
        ·obtain K|K:=lt_or_ge v 1
         ·obtain T|T:=lt_or_ge (g/64) 2
          ·linarith only[N,H,M,K,T,m,P,G,B,C,S,A,F]
          ·linarith only[N,E,K,T,P,G,C,S,A,y,F,U]
         ·obtain T|T:=lt_or_ge (g/64) 2
          ·linarith only[N,q,H,T,m,P,G,B,c,C,L,S,A,F]
          ·linarith only[N,T,m,P,G,C,L,S,A,y,F,U]
      ·obtain M|M:=lt_or_ge (g/64) 2
       ·linarith only[N,H,O,E,M,P,G,B,C,L,S,W]
       ·linarith only[N,E,M,Q,P,G,C,L,S,A,y,U]

def T75L121 : ueU := ⟨2501,2505,-2654,-469,-2499,6551,-9999,2500,0⟩
theorem T75gL121 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=3) : T75L121.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:8∣(2:ℤ)^l:=show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣8) pd
 have gd:64∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=8:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L121,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have G:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have y:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have T:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have xc:0 ≤ e:=by clear * - en ii iv vn eu en;omega
  have Q:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have V:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have o:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have L:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have q:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have F:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8:=by clear * - lh ii iv vn eu en;omega
  have P:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have A:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w:=by clear * - stp ii iv vn eu en;omega
  have N:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w:=by clear * - mov ii iv vn eu en;omega
  have C:g ≤ 0 ∧ 0 ≤ g:=by clear * - g0 ii iv vn eu en;omega
  have U:w ≤ r+i:=by clear * - wi ii iv vn eu en;omega
  have M:0 ≤ w ∨ -w ≤ k:=by clear * - zero ii iv vn eu en;omega
  have K:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0:=by clear * - z3 ii iv vn eu en;omega
  have f:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k:=by clear * - z3 ii iv vn eu en;omega
  have B:i+v ≤ 0 ∨ e ≤ 0:=by clear * - nd ii iv vn eu en;omega
  have S:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w ∨ k ≤ 1:=by clear * - sh ii iv vn eu en;omega
  have H:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D):=by clear * - zl ii iv vn eu en;omega
  have O:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-8 ≤ 2*8*((k-r+w-8)/16) ∧ 2*8*((k-r+w-8)/16) ≤ k-r+w-8:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have E:1+(2501)*k+(2505)*r+(-2654)*e+(-469)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0:=by clear * - hn g0;omega
  obtain M|M:=M
  ·obtain O|O:=O
   ·obtain B|B:=B
    ·obtain W|W:=lt_or_ge ((r-e)/2) 0
     ·linarith only[W,P,Q,V]
     ·obtain A|A|A:=A
      ·linarith only[E,F,A,C,M,B,O,Q,o,L]
      ·linarith only[E,W,G,F,P,A,C,U,B,O,Q]
      ·linarith only[E,W,G,P,A,C,M,B,O,L]
    ·obtain K|K:=K
     ·linarith only[E,G,C,U,M,K,B,O,L]
     ·linarith only[E,G,C,T,M,K,B,O,L]
   ·obtain H|H:=H
    ·obtain B|B:=B
     ·obtain m|m:=lt_or_ge ((r-e)/2) 0
      ·linarith only[m,P,Q,V]
      ·obtain A|A|A:=A
       ·linarith only[E,F,A,C,M,B,H,Q,o,L]
       ·obtain S|S|S|S|S:=S
        ·linarith only[E,m,G,F,P,A,C,U,B,S,H]
        ·linarith only[E,G,F,A,C,U,B,S,H,Q]
        ·linarith only[E,m,G,F,P,A,C,U,B,S,H]
        ·linarith only[E,G,F,A,C,U,B,S,H,Q]
        ·linarith only[y,F,A,U,B,S]
       ·linarith only[E,m,G,P,A,C,M,B,H,L]
     ·obtain A|A|A:=A
      ·linarith only[E,F,A,C,T,M,B,H,o,L]
      ·obtain K|K:=K
       ·linarith only[E,G,F,A,C,U,K,B,H,V]
       ·linarith only[E,G,F,A,C,T,K,B,H]
      ·obtain K|K:=K
       ·linarith only[E,G,C,U,K,B,H,V,L]
       ·linarith only[E,A,C,T,M,K,B,H,L]
    ·obtain B|B:=B
     ·obtain m|m:=lt_or_ge ((r-e)/2) 0
      ·linarith only[m,P,Q,V]
      ·obtain A|A|A:=A
       ·obtain c|c:=lt_or_ge e 1
        ·linarith only[E,c,F,A,C,M,B,H,o,L]
        ·obtain s|s:=lt_or_ge ((r-e)/2) 4
         ·linarith only[s,y,F,P,A,M,B,Q,o]
         ·obtain N|N|N|N|N:=N
          ·linarith only[E,s,F,P,A,N,C,M,B,Q,L]
          ·linarith only[E,q,F,N,C,M,B,Q,o,L]
          ·linarith only[F,A,N]
          ·linarith only[F,A,N]
          ·linarith only[E,c,s,G,q,F,P,N,C,B,L]
       ·linarith only[E,G,F,A,C,U,M,B,H,Q]
       ·linarith only[E,m,G,P,A,C,M,B,H,L]
     ·obtain A|A|A:=A
      ·obtain xa|xa:=lt_or_ge i 1
       ·linarith only[E,xa,F,A,C,M,B,H,o,L]
       ·linarith only[E,xa,F,A,C,T,M,B,H,o]
      ·linarith only[E,G,F,A,C,T,U,B,H,V]
      ·obtain K|K:=K
       ·linarith only[E,A,C,M,K,B,H,V,L]
       ·linarith only[E,A,C,T,M,K,B,H,L]
  ·obtain H|H:=H
   ·obtain B|B:=B
    ·obtain W|W:=lt_or_ge ((r-e)/2) 0
     ·linarith only[W,P,Q,V]
     ·obtain O|O:=O
      ·linarith only[E,W,G,P,C,B,H,O,V,L]
      ·obtain A|A|A:=A
       ·linarith only[E,G,F,A,C,M,B,H,Q,L]
       ·obtain S|S|S|S|S:=S
        ·linarith only[E,W,G,F,P,A,C,U,B,S,H]
        ·linarith only[E,G,F,A,C,U,B,S,H,Q]
        ·linarith only[E,W,G,F,P,A,C,U,B,S,H]
        ·linarith only[E,G,F,A,C,U,B,S,H,Q]
        ·linarith only[y,F,A,U,B,S]
       ·linarith only[E,W,G,P,A,C,B,H,V,L]
    ·obtain O|O:=O
     ·obtain K|K:=K
      ·linarith only[E,G,C,M,K,B,O,V,L]
      ·linarith only[E,G,C,T,K,B,H,O,L]
     ·obtain A|A|A:=A
      ·linarith only[E,G,F,A,C,T,M,B,H,L]
      ·obtain K|K:=K
       ·linarith only[E,G,F,A,C,U,K,B,H,V]
       ·linarith only[E,G,F,A,C,T,K,B,H]
      ·obtain K|K:=K
       ·linarith only[E,G,C,U,K,B,H,V,L]
       ·linarith only[E,G,A,C,T,K,B,H,L]
   ·obtain B|B:=B
    ·obtain W|W:=lt_or_ge ((r-e)/2) 0
     ·linarith only[W,P,Q,V]
     ·obtain O|O:=O
      ·obtain A|A|A:=A
       ·linarith only[E,G,F,A,C,M,B,O,Q,L]
       ·linarith only[E,G,F,A,C,U,B,H,Q,V]
       ·linarith only[E,W,G,P,A,C,M,B,O,L]
      ·obtain A|A|A:=A
       ·obtain c|c:=lt_or_ge ((r-e)/2) 4
        ·linarith only[c,F,P,A,M,Q]
        ·obtain N|N|N|N|N:=N
         ·linarith only[E,c,G,P,N,C,M,B,Q,L]
         ·linarith only[E,G,q,F,N,C,M,B,Q,L]
         ·linarith only[F,A,N]
         ·linarith only[F,A,N]
         ·linarith only[E,c,G,q,F,P,N,C,M,B,L]
       ·linarith only[E,G,F,A,C,U,B,H,Q,V]
       ·linarith only[E,W,G,P,A,C,M,B,H,L]
    ·obtain K|K:=K
     ·linarith only[E,G,C,M,K,B,H,V,L]
     ·obtain O|O:=O
      ·obtain A|A|A:=A
       ·linarith only[E,G,F,A,C,T,M,B,O,L]
       ·linarith only[E,G,F,A,C,T,K,B,H]
       ·linarith only[E,G,A,C,T,K,B,O,L]
      ·obtain A|A|A:=A
       ·obtain c|c:=lt_or_ge i 1
        ·obtain f|f|f:=f
         ·linarith only[E,G,F,A,C,M,f,B,H,L]
         ·linarith only[E,c,F,A,C,M,f,B,H,L]
         ·obtain xb|xb:=lt_or_ge v 1
          ·linarith only[E,xb,G,F,A,C,K,f,B,H]
          ·obtain x|x:=lt_or_ge ((r-e)/2) 5
           ·linarith only[x,F,P,A,f,B]
           ·obtain N|N|N|N|N:=N
            ·linarith only[E,x,G,P,N,C,T,f,B,L]
            ·linarith only[E,G,q,F,N,C,T,f,B,L]
            ·linarith only[F,A,N]
            ·linarith only[F,A,N]
            ·linarith only[E,x,G,q,F,P,N,C,T,xc,L]
        ·linarith only[E,c,F,A,C,T,M,K,B,H]
       ·linarith only[E,G,F,A,C,T,K,B,H]
       ·linarith only[E,G,A,C,T,K,B,H,L]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have L:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have C:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have M:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have E:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have F:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have G:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8:=by clear * - lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have N:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have O:g ≤ r:=by clear * - gr ii iv vn eu en;omega
  have A:5*g ≤ 4*r ∨ 2*g ≤ w+r:=by clear * - fd ii iv vn eu en;omega
  by_contra! hn
  have K:1+(2501)*k+(2505)*r+(-2654)*e+(-469)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0:=by clear * - hn;omega
  obtain A|A:=A
  ·linarith only[K,B,F,G,H,L,A,C,M,E]
  ·linarith only[K,B,F,G,H,N,O,A,C,E]
 ·have P:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have q:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have V:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have C:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have s:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have E:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have F:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8:=by clear * - lh ii iv vn eu en;omega
  have B:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have G:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have c:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have A:k ≤ r-w ∧ r-w ≤ k:=by clear * - kn ii iv vn eu en;omega
  have Q:g-((2:ℤ)^l*D) ≤ r+i:=by clear * - lg ii iv vn eu en;omega
  have S:v ≤ 0 ∨ 2 ≤ r:=by clear * - vr ii iv vn eu en;omega
  have T:g-((2:ℤ)^l*D) ≤ 8*((g-(2:ℤ)^l*D)/8) ∧ 8*((g-(2:ℤ)^l*D)/8) ≤ g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2505)*r+(-2654)*e+(-469)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0:=by clear * - hn;omega
  obtain U|U:=lt_or_ge ((r-e)/2) 0
  ·linarith only[U,B,C,s]
  ·obtain S|S:=S
   ·obtain K|K:=lt_or_ge e 1
    ·linarith only[H,K,P,F,G,A,Q,S,s,E]
    ·obtain N|N:=lt_or_ge k 0
     ·linarith only[U,K,N,q,B,V,A,E]
     ·obtain O|O:=lt_or_ge i 1
      ·obtain L|L:=lt_or_ge k 1
       ·linarith only[U,K,O,L,q,B,A,E]
       ·obtain M|M:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 1
        ·linarith only[H,U,L,M,P,F,B,G,A,S,T,C]
        ·linarith only[H,M,P,F,G,A,Q,S,T,C,E]
      ·linarith only[H,N,O,F,G,A,Q,S,C,E]
   ·obtain K|K:=lt_or_ge ((r-e)/2) 1
    ·linarith only[K,B,S,C]
    ·obtain N|N:=lt_or_ge i 1
     ·obtain O|O:=lt_or_ge v 1
      ·obtain L|L:=lt_or_ge e 1
       ·linarith only[H,O,L,P,F,G,A,Q,S,E]
       ·obtain M|M:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 1
        ·linarith only[H,K,O,L,M,P,F,B,G,A,T,E]
        ·linarith only[H,O,M,P,F,G,A,Q,T,C,E]
      ·obtain L|L:=lt_or_ge k 3
       ·linarith only[K,N,O,L,B,c,A,E]
       ·obtain M|M:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 1
        ·linarith only[H,K,L,M,P,F,B,G,V,A,T,C]
        ·obtain W|W:=lt_or_ge ((r-e)/2) 4
         ·linarith only[N,M,W,B,Q,T,C]
         ·obtain f|f:=lt_or_ge k 5
          ·linarith only[N,O,W,f,B,c,A,E]
          ·obtain m|m:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 2
           ·linarith only[H,W,f,m,P,F,B,G,V,A,T,C]
           ·obtain o|o:=lt_or_ge ((r-e)/2) 8
            ·linarith only[o,N,m,B,Q,T,C]
            ·linarith only[H,o,P,F,B,G,c,A,Q,C,E]
     ·linarith only[H,K,N,F,B,G,V,A,Q,C,E]
 ·have O:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have y:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have V:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have E:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have P:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have S:0 ≤ a:=by clear * - an ii iv vn eu en;omega
  have K:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have B:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8:=by clear * - lh ii iv vn eu en;omega
  have M:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have q:k-r+w ≤ 8*((k-r+w)/8) ∧ 8*((k-r+w)/8) ≤ k-r+w:=by clear * - td ii iv vn eu en;omega
  have L:g ≤ 8*8*(g/64) ∧ 8*8*(g/64) ≤ g:=by clear * - gd ii iv vn eu en;omega
  have T:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have s:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have F:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w:=by clear * - wm ii iv vn eu en;omega
  have m:w ≤ 2*r+i-4*v:=by clear * - wv ii iv vn eu en;omega
  have U:5*w ≤ 4*g+4*r-2*e+5*i+2:=by clear * - wp ii iv vn eu en;omega
  have A:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a:=by clear * - va ii iv vn eu en;omega
  have Q:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-8 ≤ 2*8*((k-r+w-8)/16) ∧ 2*8*((k-r+w-8)/16) ≤ k-r+w-8:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have H:1+(2501)*k+(2505)*r+(-2654)*e+(-469)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) ≤ 0:=by clear * - hn;omega
  obtain Q|Q:=Q
  ·linarith only[H,O,S,B,T,s,F,m,Q,E,P]
  ·obtain o|o:=lt_or_ge ((k-r+w)/8) 11
   ·obtain C|C:=lt_or_ge ((k-r+w-8)/16) 5
    ·obtain A|A:=A
     ·linarith only[H,C,O,S,K,B,T,F,A,Q,E,P]
     ·obtain W|W:=lt_or_ge i 1
      ·obtain G|G:=lt_or_ge v 1
       ·linarith only[H,C,G,O,K,B,T,F,A,Q,E,P]
       ·obtain c|c:=lt_or_ge ((r-e)/2) 25
        ·linarith only[C,W,G,c,B,M,T,F,A,Q,E,P]
        ·obtain f|f:=lt_or_ge (g/64) 2
         ·linarith only[H,c,f,O,K,B,M,L,V,F,A,E,P]
         ·linarith only[H,C,f,O,K,B,L,V,F,A,Q,E,P]
      ·linarith only[H,C,W,K,B,T,V,F,A,Q,E,P]
    ·linarith only[o,C,q,Q]
   ·obtain C|C:=lt_or_ge i 1
    ·obtain N|N:=lt_or_ge ((r-e)/2) 22
     ·obtain W|W:=lt_or_ge e 1
      ·linarith only[C,N,W,y,S,B,M,T,F,m]
      ·obtain G|G:=lt_or_ge ((r-e)/2) 21
       ·linarith only[C,G,S,B,M,T,F,U,E]
       ·obtain c|c:=lt_or_ge k 46
        ·obtain f|f:=lt_or_ge (g/64) 2
         ·linarith only[o,C,W,G,c,f,M,q,L,U]
         ·linarith only[C,N,f,S,M,L,F,U,E]
        ·obtain A|A:=A
         ·obtain x|x:=lt_or_ge (g/64) 2
          ·linarith only[H,G,c,x,O,K,B,M,L,U,A,E]
          ·linarith only[C,N,x,S,M,L,F,U,E]
         ·linarith only[C,N,B,M,T,F,U,A,E]
     ·obtain A|A:=A
      ·obtain G|G:=lt_or_ge (g/64) 2
       ·linarith only[H,o,N,G,O,K,B,M,q,L,s,U,A]
       ·linarith only[H,G,O,S,K,B,L,F,m,A,E,P]
      ·obtain G|G:=lt_or_ge (g/64) 2
       ·linarith only[H,o,N,G,O,K,B,M,q,L,V,s,F,A]
       ·linarith only[H,G,O,K,B,L,V,F,m,A,E,P]
    ·obtain N|N:=lt_or_ge (g/64) 2
     ·linarith only[H,o,C,N,K,B,q,L,V,m,U,E]
     ·linarith only[H,C,N,S,K,B,L,V,F,m,E,P]

def T75L228 : ueU := ⟨2501,2504,-4999,-472,-2499,6551,-9999,2500,7029⟩
theorem T75gL228 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=6) : T75L228.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣64) pd
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L228,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have G:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have m:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have f:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have O:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have T:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have y:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have L:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have xa:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have F:64 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 64:=by clear * - lh ii iv vn eu en;omega
  have M:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have A:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w:=by clear * - stp ii iv vn eu en;omega
  have S:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w:=by clear * - mov ii iv vn eu en;omega
  have C:g ≤ 0 ∧ 0 ≤ g:=by clear * - g0 ii iv vn eu en;omega
  have W:w ≤ r+i:=by clear * - wi ii iv vn eu en;omega
  have N:0 ≤ w ∨ -w ≤ k:=by clear * - zero ii iv vn eu en;omega
  have Q:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0:=by clear * - z3 ii iv vn eu en;omega
  have s:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k:=by clear * - z3 ii iv vn eu en;omega
  have B:i+v ≤ 0 ∨ e ≤ 0:=by clear * - nd ii iv vn eu en;omega
  have V:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w ∨ k ≤ 1:=by clear * - sh ii iv vn eu en;omega
  have H:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D):=by clear * - zl ii iv vn eu en;omega
  have c:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-64 ≤ 2*64*((k-r+w-64)/128) ∧ 2*64*((k-r+w-64)/128) ≤ k-r+w-64:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have E:1+(2501)*k+(2504)*r+(-4999)*e+(-472)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7029)*0 ≤ 0:=by clear * - hn g0;omega
  obtain c|c:=c
  ·obtain N|N:=N
   ·obtain B|B:=B
    ·obtain x|x:=lt_or_ge ((r-e)/2) 0
     ·linarith only[x,M,O,T]
     ·obtain A|A|A:=A
      ·linarith only[E,F,A,C,N,B,c,O,y,L]
      ·linarith only[E,G,F,A,C,W,B,c,O,T]
      ·obtain q|q:=lt_or_ge e 1
       ·linarith only[E,q,A,C,N,B,c,T,L]
       ·obtain P|P:=lt_or_ge k 1
        ·linarith only[x,q,P,m,M,A,B,L]
        ·linarith only[E,x,P,G,M,A,C,B,c,O]
    ·obtain Q|Q:=Q
     ·linarith only[E,G,C,N,Q,B,c,T,L]
     ·linarith only[E,G,C,f,N,Q,B,c,L]
   ·obtain B|B:=B
    ·obtain x|x:=lt_or_ge ((r-e)/2) 0
     ·linarith only[x,M,O,T]
     ·obtain A|A|A:=A
      ·linarith only[E,G,F,A,C,N,B,c,O,L]
      ·linarith only[E,G,F,A,C,W,B,c,O,T]
      ·obtain q|q:=lt_or_ge e 1
       ·linarith only[E,q,G,C,N,B,c,T,L]
       ·obtain P|P:=lt_or_ge k 1
        ·linarith only[x,q,P,m,M,A,B,L]
        ·linarith only[E,x,P,G,M,A,C,B,c,O]
    ·obtain Q|Q:=Q
     ·linarith only[E,G,C,N,Q,B,c,T,L]
     ·obtain A|A|A:=A
      ·linarith only[E,G,F,A,C,f,N,B,c,L]
      ·linarith only[E,G,F,A,C,f,W,Q,B,c]
      ·linarith only[E,G,A,C,f,Q,B,c,L]
  ·obtain H|H:=H
   ·obtain B|B:=B
    ·obtain N|N:=N
     ·obtain U|U:=lt_or_ge ((r-e)/2) 0
      ·linarith only[U,M,O,T]
      ·obtain A|A|A:=A
       ·linarith only[E,F,A,C,N,B,H,O,y,L]
       ·obtain V|V|V|V|V:=V
        ·linarith only[E,U,G,F,M,A,C,W,B,V,H]
        ·obtain K|K:=lt_or_ge ((r-e)/2) 1
         ·linarith only[K,M,V,O]
         ·linarith only[E,K,G,F,M,A,C,W,B,H,O]
        ·linarith only[E,U,G,F,M,A,C,W,B,V,H]
        ·obtain K|K:=lt_or_ge ((r-e)/2) 1
         ·linarith only[K,m,M,W,B,V,O]
         ·linarith only[E,K,G,F,M,A,C,W,B,H,O]
        ·linarith only[m,F,A,W,B,V]
       ·obtain P|P:=lt_or_ge e 1
        ·linarith only[E,P,A,C,N,B,H,T,L]
        ·obtain K|K:=lt_or_ge k 1
         ·linarith only[U,P,K,m,M,A,B,L]
         ·linarith only[E,U,K,G,M,A,C,B,H,O]
     ·obtain U|U:=lt_or_ge ((r-e)/2) 0
      ·linarith only[U,M,O,T]
      ·obtain A|A|A:=A
       ·linarith only[E,G,F,A,C,N,B,H,O,L]
       ·obtain V|V|V|V|V:=V
        ·linarith only[E,U,G,F,M,A,C,W,B,V,H]
        ·obtain K|K:=lt_or_ge ((r-e)/2) 1
         ·linarith only[K,M,V,O]
         ·linarith only[E,K,G,F,M,A,C,W,B,H,O]
        ·linarith only[E,U,G,F,M,A,C,W,B,V,H]
        ·obtain K|K:=lt_or_ge ((r-e)/2) 1
         ·linarith only[K,m,M,W,B,V,O]
         ·linarith only[E,K,G,F,M,A,C,W,B,H,O]
        ·linarith only[m,F,A,W,B,V]
       ·obtain P|P:=lt_or_ge e 1
        ·linarith only[E,P,G,A,C,B,H,T,L]
        ·obtain K|K:=lt_or_ge k 1
         ·linarith only[U,P,K,m,M,A,B,L]
         ·linarith only[E,U,K,G,M,A,C,B,H,O]
    ·obtain A|A|A:=A
     ·linarith only[E,G,F,A,C,f,B,H,T,y]
     ·obtain Q|Q:=Q
      ·linarith only[E,G,F,A,C,W,Q,B,H,T]
      ·linarith only[E,G,F,A,C,f,Q,B,H]
     ·obtain Q|Q:=Q
      ·linarith only[E,G,C,W,Q,B,H,T,L]
      ·linarith only[E,G,A,C,f,Q,B,H,L]
   ·obtain N|N:=N
    ·obtain B|B:=B
     ·obtain U|U:=lt_or_ge ((r-e)/2) 0
      ·linarith only[U,M,O,T]
      ·obtain A|A|A:=A
       ·obtain P|P:=lt_or_ge e 1
        ·linarith only[E,P,F,A,C,N,B,H,y,L]
        ·obtain K|K:=lt_or_ge ((r-e)/2) 32
         ·linarith only[K,m,F,M,A,N,B,O,y]
         ·obtain S|S|S|S|S:=S
          ·linarith only[E,K,F,M,A,S,C,N,B,O,L]
          ·linarith only[E,xa,F,S,C,N,B,O,y,L]
          ·linarith only[F,A,S]
          ·linarith only[F,A,S]
          ·obtain o|o:=lt_or_ge k 1
           ·linarith only[P,K,o,m,F,M,S,B,L]
           ·linarith only[E,K,o,G,M,C,N,B,H,O]
       ·linarith only[E,G,F,A,C,W,B,H,O,T]
       ·obtain P|P:=lt_or_ge e 1
        ·linarith only[E,P,A,C,N,B,H,T,L]
        ·obtain K|K:=lt_or_ge k 1
         ·linarith only[U,P,K,m,M,A,B,L]
         ·linarith only[E,U,K,G,M,C,N,B,H,O]
     ·obtain A|A|A:=A
      ·obtain q|q:=lt_or_ge i 1
       ·linarith only[E,q,F,A,C,N,B,H,y,L]
       ·linarith only[E,q,F,A,C,f,N,B,H,y]
      ·linarith only[E,G,F,A,C,f,W,B,H,T]
      ·obtain Q|Q:=Q
       ·linarith only[E,A,C,N,Q,B,H,T,L]
       ·linarith only[E,A,C,f,N,Q,B,H,L]
    ·obtain B|B:=B
     ·obtain U|U:=lt_or_ge ((r-e)/2) 0
      ·linarith only[U,M,O,T]
      ·obtain A|A|A:=A
       ·obtain P|P:=lt_or_ge e 1
        ·linarith only[E,P,G,F,A,C,N,B,H,L]
        ·obtain K|K:=lt_or_ge ((r-e)/2) 32
         ·linarith only[K,F,M,A,N,O]
         ·obtain S|S|S|S|S:=S
          ·linarith only[E,K,G,M,S,C,N,B,O,L]
          ·linarith only[E,G,xa,F,S,C,N,B,O,L]
          ·linarith only[F,A,S]
          ·linarith only[F,A,S]
          ·obtain o|o:=lt_or_ge k 1
           ·linarith only[P,K,o,m,F,M,S,B,L]
           ·linarith only[E,K,o,G,xa,F,M,C,B,H,O]
       ·linarith only[E,G,F,A,C,W,B,H,O,T]
       ·obtain P|P:=lt_or_ge e 1
        ·linarith only[E,P,G,C,N,B,H,T,L]
        ·obtain K|K:=lt_or_ge k 1
         ·linarith only[U,P,K,m,M,A,B,L]
         ·linarith only[E,U,K,G,M,A,C,B,H,O]
     ·obtain Q|Q:=Q
      ·linarith only[E,G,C,N,Q,B,H,T,L]
      ·obtain A|A|A:=A
       ·obtain P|P:=lt_or_ge i 1
        ·obtain s|s|s:=s
         ·linarith only[E,G,F,A,C,N,s,B,H,L]
         ·linarith only[E,P,F,A,C,N,s,B,H,L]
         ·obtain xb|xb:=lt_or_ge v 1
          ·linarith only[E,xb,G,F,A,C,Q,s,B,H]
          ·obtain o|o:=lt_or_ge ((r-e)/2) 33
           ·linarith only[o,F,M,A,s,B]
           ·obtain S|S|S|S|S:=S
            ·linarith only[E,o,G,M,S,C,f,s,B,L]
            ·linarith only[E,G,xa,F,S,C,f,s,B,L]
            ·linarith only[F,A,S]
            ·linarith only[F,A,S]
            ·linarith only[E,o,G,xa,F,M,S,C,f,B,L]
        ·linarith only[E,P,F,A,C,f,N,Q,B,H]
       ·linarith only[E,G,F,A,C,f,W,Q,B,H]
       ·linarith only[E,G,A,C,f,Q,B,H,L]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have C:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have M:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have E:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have F:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have G:64 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 64:=by clear * - lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have K:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have N:g ≤ r:=by clear * - gr ii iv vn eu en;omega
  have A:5*g ≤ 4*r ∨ 2*g ≤ w+r:=by clear * - fd ii iv vn eu en;omega
  by_contra! hn
  have L:1+(2501)*k+(2504)*r+(-4999)*e+(-472)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7029)*e ≤ 0:=by clear * - hn;omega
  obtain A|A:=A
  ·linarith only[L,B,F,G,H,C,K,A,M,E]
  ·linarith only[L,B,F,G,H,C,K,N,A,E]
 ·have K:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have M:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have W:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have c:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have E:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have F:64 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 64:=by clear * - lh ii iv vn eu en;omega
  have N:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have G:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have A:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have B:k ≤ r-w ∧ r-w ≤ k:=by clear * - kn ii iv vn eu en;omega
  have L:g-((2:ℤ)^l*D) ≤ r+i:=by clear * - lg ii iv vn eu en;omega
  have C:v ≤ 0 ∨ 2 ≤ r:=by clear * - vr ii iv vn eu en;omega
  have V:g-((2:ℤ)^l*D) ≤ 64*((g-(2:ℤ)^l*D)/64) ∧ 64*((g-(2:ℤ)^l*D)/64) ≤ g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2504)*r+(-4999)*e+(-472)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7029)*e ≤ 0:=by clear * - hn;omega
  obtain C|C:=C
  ·linarith only[H,K,F,G,A,B,L,C,c,E]
  ·obtain O|O:=lt_or_ge i 1
   ·obtain P|P:=lt_or_ge v 1
    ·linarith only[H,P,K,F,G,A,B,L,C,E]
    ·obtain Q|Q:=lt_or_ge ((r-e)/2) 1
     ·linarith only[Q,N,C,W]
     ·obtain S|S:=lt_or_ge k 3
      ·linarith only[O,P,Q,S,N,A,B,E]
      ·obtain T|T:=lt_or_ge ((r-e)/2) 2
       ·linarith only[H,S,T,K,F,N,G,M,A,B,L]
       ·obtain U|U:=lt_or_ge ((g-(2:ℤ)^l*D)/64) 1
        ·linarith only[H,T,U,K,F,N,G,M,A,B,V,E]
        ·linarith only[H,U,K,F,G,M,A,B,L,V,E]
   ·linarith only[H,O,F,G,M,A,B,L,C,E]
 ·have M:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have V:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have m:0 ≤ e:=by clear * - en ii iv vn eu en;omega
  have o:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have P:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have Q:0 ≤ a:=by clear * - an ii iv vn eu en;omega
  have G:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have A:64 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 64:=by clear * - lh ii iv vn eu en;omega
  have W:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have U:k-r+w ≤ 64*((k-r+w)/64) ∧ 64*((k-r+w)/64) ≤ k-r+w:=by clear * - td ii iv vn eu en;omega
  have N:g ≤ 8*64*(g/512) ∧ 8*64*(g/512) ≤ g:=by clear * - gd ii iv vn eu en;omega
  have c:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have B:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have H:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w:=by clear * - wm ii iv vn eu en;omega
  have S:w ≤ 2*r+i-4*v:=by clear * - wv ii iv vn eu en;omega
  have f:5*w ≤ 4*g+4*r-2*e+5*i+2:=by clear * - wp ii iv vn eu en;omega
  have K:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a:=by clear * - va ii iv vn eu en;omega
  have O:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-64 ≤ 2*64*((k-r+w-64)/128) ∧ 2*64*((k-r+w-64)/128) ≤ k-r+w-64:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have C:1+(2501)*k+(2504)*r+(-4999)*e+(-472)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7029)*e ≤ 0:=by clear * - hn;omega
  obtain O|O:=O
  ·linarith only[C,M,Q,A,c,B,H,S,O,o,P]
  ·obtain T|T:=lt_or_ge ((k-r+w)/64) 11
   ·obtain E|E:=lt_or_ge ((k-r+w-64)/128) 5
    ·linarith only[C,E,M,Q,G,A,c,V,B,H,O,P]
    ·linarith only[T,E,U,O]
   ·obtain E|E:=lt_or_ge i 1
    ·obtain F|F:=lt_or_ge ((r-e)/2) 171
     ·linarith only[E,F,Q,A,W,c,H,f,o]
     ·obtain K|K:=K
      ·obtain L|L:=lt_or_ge (g/512) 2
       ·linarith only[C,T,F,L,M,G,A,W,U,N,B,f,K]
       ·linarith only[C,L,M,Q,G,A,N,B,H,S,K,P]
      ·obtain L|L:=lt_or_ge (g/512) 2
       ·linarith only[C,T,F,L,M,G,A,W,U,N,B,H,K,m]
       ·linarith only[C,L,M,G,A,N,V,B,H,S,K,P]
    ·obtain F|F:=lt_or_ge (g/512) 2
     ·linarith only[C,T,E,F,G,A,U,N,B,S,f,m]
     ·linarith only[C,E,F,Q,G,A,N,V,B,H,S,P]

def T75L556 : ueU := ⟨2133,10004,-9999,2132,-9999,10002,-9999,10000,10001⟩
theorem T75gL556 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=6) : T75L556.Good72 1135 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣64) pd
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L556,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have N:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have q:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have S:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have T:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have K:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have c:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have L:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have V:8*k-4*w-34-31*i ≤ cash:=by clear * - floor ii iv vn eu en;omega
  have F:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have s:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have M:64 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 64:=by clear * - lh ii iv vn eu en;omega
  have O:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have A:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w:=by clear * - stp ii iv vn eu en;omega
  have C:g ≤ 0 ∧ 0 ≤ g:=by clear * - g0 ii iv vn eu en;omega
  have W:w ≤ r+i:=by clear * - wi ii iv vn eu en;omega
  have H:0 ≤ w ∨ -w ≤ k:=by clear * - zero ii iv vn eu en;omega
  have P:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0:=by clear * - z3 ii iv vn eu en;omega
  have f:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k:=by clear * - z3 ii iv vn eu en;omega
  have B:i+v ≤ 0 ∨ e ≤ 0:=by clear * - nd ii iv vn eu en;omega
  have G:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D):=by clear * - zl ii iv vn eu en;omega
  have U:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-64 ≤ 2*64*((k-r+w-64)/128) ∧ 2*64*((k-r+w-64)/128) ≤ k-r+w-64:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have E:1+(2133)*k+(10004)*r+(-9999)*e+(2132)*w+(-9999)*g+(10002)*i+(-9999)*v+(10000)*((2:ℤ)^l*D)+(10001)*0+(1135)*cash ≤ 0:=by clear * - hn g0;omega
  obtain U|U:=U
  ·obtain H|H:=H
   ·obtain B|B:=B
    ·obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     ·linarith only[Q,O,T,K]
     ·linarith only[E,Q,N,O,C,W,H,B,U,L,F]
    ·obtain A|A|A:=A
     ·linarith only[E,M,A,C,S,H,B,U,c,L,F]
     ·linarith only[E,M,A,C,S,W,B,U,K,V,F]
     ·linarith only[E,N,A,C,H,B,U,K,L,F]
   ·obtain B|B:=B
    ·obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     ·linarith only[Q,O,T,K]
     ·linarith only[E,Q,N,O,C,H,B,U,K,L,F]
    ·obtain P|P:=P
     ·linarith only[E,N,C,H,P,B,U,K,L,F]
     ·linarith only[E,N,C,S,H,P,B,U,L,F]
  ·obtain G|G:=G
   ·obtain B|B:=B
    ·obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     ·linarith only[Q,O,T,K]
     ·obtain A|A|A:=A
      ·linarith only[E,M,A,C,B,G,T,K,c,V,F]
      ·linarith only[E,Q,q,M,O,A,C,W,B,G,T,V]
      ·linarith only[E,Q,N,O,A,C,B,G,K,L,F]
    ·obtain A|A|A:=A
     ·linarith only[E,M,A,C,S,B,G,K,c,V,F]
     ·linarith only[E,q,M,A,C,S,W,B,G,K,V]
     ·obtain P|P:=P
      ·linarith only[E,N,A,C,W,P,B,G,K,F]
      ·linarith only[E,N,A,C,S,P,B,G,L,F]
   ·obtain H|H:=H
    ·obtain B|B:=B
     ·obtain m|m:=lt_or_ge ((r-e)/2) 0
      ·linarith only[m,O,T,K]
      ·obtain A|A|A:=A
       ·obtain o|o:=lt_or_ge ((r-e)/2) 32
        ·linarith only[o,q,M,O,A,H,B,T,c]
        ·linarith only[E,o,N,s,M,O,C,H,B,G,L,F]
       ·linarith only[E,M,A,C,W,B,G,T,K,V,F]
       ·linarith only[E,m,N,O,A,C,H,B,G,L,F]
     ·obtain A|A|A:=A
      ·obtain x|x:=lt_or_ge ((r-e)/2) 32
       ·linarith only[x,q,M,O,A,S,H,B,c]
       ·linarith only[E,x,s,M,O,C,H,B,G,c,L,F]
      ·linarith only[E,M,A,C,S,W,B,G,K,V,F]
      ·linarith only[E,A,C,H,B,G,K,c,L,F]
    ·obtain B|B:=B
     ·obtain m|m:=lt_or_ge ((r-e)/2) 0
      ·linarith only[m,O,T,K]
      ·obtain A|A|A:=A
       ·obtain o|o:=lt_or_ge ((r-e)/2) 32
        ·linarith only[o,M,O,A,H,T]
        ·linarith only[E,o,N,s,M,O,C,H,B,G,L,F]
       ·linarith only[E,M,A,C,W,B,G,T,K,V,F]
       ·linarith only[E,m,N,O,A,C,H,B,G,L,F]
     ·obtain P|P:=P
      ·linarith only[E,N,C,H,P,B,G,K,L,F]
      ·obtain A|A|A:=A
       ·obtain f|f|f:=f
        ·linarith only[E,N,M,A,C,H,f,B,G,L,F]
        ·linarith only[E,N,M,A,C,H,f,B,G,L,F]
        ·linarith only[E,N,M,A,C,S,f,B,G,L,F]
       ·linarith only[E,M,A,C,S,W,P,B,G,V,F]
       ·linarith only[E,N,A,C,S,P,B,G,L,F]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have S:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have L:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have B:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have M:0 ≤ e:=by clear * - en ii iv vn eu en;omega
  have N:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have O:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have C:8*k-4*w-34-31*i ≤ cash:=by clear * - floor ii iv vn eu en;omega
  have E:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have F:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have G:64 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 64:=by clear * - lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have P:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have Q:g ≤ r:=by clear * - gr ii iv vn eu en;omega
  have A:5*g ≤ 4*r ∨ 2*g ≤ w+r:=by clear * - fd ii iv vn eu en;omega
  by_contra! hn
  have K:1+(2133)*k+(10004)*r+(-9999)*e+(2132)*w+(-9999)*g+(10002)*i+(-9999)*v+(10000)*((2:ℤ)^l*D)+(10001)*e+(1135)*cash ≤ 0:=by clear * - hn;omega
  obtain A|A:=A
  ·linarith only[K,L,F,G,H,B,A,M,N,C,E]
  ·linarith only[K,F,G,H,B,P,Q,A,O,C,E]
 ·have L:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have U:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have W:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have c:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have E:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have F:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have G:64 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 64:=by clear * - lh ii iv vn eu en;omega
  have P:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have B:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have C:k ≤ r-w ∧ r-w ≤ k:=by clear * - kn ii iv vn eu en;omega
  have M:g-((2:ℤ)^l*D) ≤ r+i:=by clear * - lg ii iv vn eu en;omega
  have A:v ≤ 0 ∨ 2 ≤ r:=by clear * - vr ii iv vn eu en;omega
  have V:g-((2:ℤ)^l*D) ≤ 64*((g-(2:ℤ)^l*D)/64) ∧ 64*((g-(2:ℤ)^l*D)/64) ≤ g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have K:1+(2133)*k+(10004)*r+(-9999)*e+(2132)*w+(-9999)*g+(10002)*i+(-9999)*v+(10000)*((2:ℤ)^l*D)+(10001)*e+(1135)*cash ≤ 0:=by clear * - hn;omega
  obtain A|A:=A
  ·linarith only[K,L,G,H,B,C,M,A,c,E,F]
  ·obtain Q|Q:=lt_or_ge i 1
   ·obtain N|N:=lt_or_ge v 1
    ·linarith only[K,N,L,G,H,B,C,M,A,E,F]
    ·obtain O|O:=lt_or_ge ((r-e)/2) 1
     ·linarith only[O,P,A,W]
     ·obtain S|S:=lt_or_ge k 3
      ·linarith only[Q,N,O,S,P,B,C,E]
      ·obtain T|T:=lt_or_ge ((g-(2:ℤ)^l*D)/64) 1
       ·linarith only[K,N,O,S,T,L,G,P,H,B,C,V,F]
       ·linarith only[K,T,L,G,H,U,B,C,M,V,E,F]
   ·linarith only[K,Q,G,H,U,B,C,M,A,E,F]
 ·have L:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have U:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have M:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have V:0 ≤ e:=by clear * - en ii iv vn eu en;omega
  have q:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have N:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have W:8*k-4*w-34-31*i ≤ cash:=by clear * - floor ii iv vn eu en;omega
  have O:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have F:0 ≤ a:=by clear * - an ii iv vn eu en;omega
  have G:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have C:64 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 64:=by clear * - lh ii iv vn eu en;omega
  have c:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have P:k-r+w ≤ 64*((k-r+w)/64) ∧ 64*((k-r+w)/64) ≤ k-r+w:=by clear * - td ii iv vn eu en;omega
  have f:g ≤ 8*64*(g/512) ∧ 8*64*(g/512) ≤ g:=by clear * - gd ii iv vn eu en;omega
  have m:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have o:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have H:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w:=by clear * - wm ii iv vn eu en;omega
  have Q:w ≤ 2*r+i-4*v:=by clear * - wv ii iv vn eu en;omega
  have S:5*w ≤ 4*g+4*r-2*e+5*i+2:=by clear * - wp ii iv vn eu en;omega
  have B:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-64 ≤ 2*64*((k-r+w-64)/128) ∧ 2*64*((k-r+w-64)/128) ≤ k-r+w-64:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have E:1+(2133)*k+(10004)*r+(-9999)*e+(2132)*w+(-9999)*g+(10002)*i+(-9999)*v+(10000)*((2:ℤ)^l*D)+(10001)*e+(1135)*cash ≤ 0:=by clear * - hn;omega
  obtain B|B:=B
  ·linarith only[E,L,F,C,m,o,H,Q,S,B,N,O]
  ·obtain K|K:=lt_or_ge ((k-r+w)/64) 11
   ·obtain A|A:=lt_or_ge ((k-r+w-64)/128) 5
    ·linarith only[E,A,L,F,G,C,m,M,o,H,B,N,O]
    ·linarith only[K,A,P,B]
   ·obtain A|A:=lt_or_ge ((r-e)/2) 171
    ·linarith only[E,K,A,U,F,G,C,c,P,M,H,Q,q,W]
    ·obtain T|T:=lt_or_ge (g/512) 2
     ·linarith only[E,K,A,T,U,G,C,c,P,f,M,S,V,W]
     ·linarith only[E,T,L,F,G,C,f,H,Q,S,V,N,O]

def T75L372 : ueU := ⟨2135,10011,-9997,2132,-9997,10005,2,9999,10000⟩
theorem T75gL372 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=6) : T75L372.Good72 1136 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣64) pd
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L372,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have S:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have C:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have o:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have Q:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have H:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have N:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have U:8*k-4*w-34-31*i ≤ cash:=by clear * - floor ii iv vn eu en;omega
  have L:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have f:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have O:64 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 64:=by clear * - lh ii iv vn eu en;omega
  have M:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have A:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w:=by clear * - stp ii iv vn eu en;omega
  have E:g ≤ 0 ∧ 0 ≤ g:=by clear * - g0 ii iv vn eu en;omega
  have T:w ≤ r+i:=by clear * - wi ii iv vn eu en;omega
  have F:0 ≤ w ∨ -w ≤ k:=by clear * - zero ii iv vn eu en;omega
  have B:i+v ≤ 0 ∨ e ≤ 0:=by clear * - nd ii iv vn eu en;omega
  have K:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D):=by clear * - zl ii iv vn eu en;omega
  have V:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-64 ≤ 2*64*((k-r+w-64)/128) ∧ 2*64*((k-r+w-64)/128) ≤ k-r+w-64:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have G:1+(2135)*k+(10011)*r+(-9997)*e+(2132)*w+(-9997)*g+(10005)*i+(2)*v+(9999)*((2:ℤ)^l*D)+(10000)*0+(1136)*cash ≤ 0:=by clear * - hn g0;omega
  obtain V|V:=V
  ·obtain F|F:=F
   ·obtain B|B:=B
    ·obtain P|P:=lt_or_ge ((r-e)/2) 0
     ·linarith only[P,M,Q,H]
     ·linarith only[G,P,S,C,M,E,F,V,H,N,L]
    ·linarith only[G,C,E,T,F,B,V,H,N,L]
   ·obtain B|B:=B
    ·obtain P|P:=lt_or_ge ((r-e)/2) 0
     ·linarith only[P,M,Q,H]
     ·linarith only[G,P,S,C,M,E,F,V,H,N,L]
    ·linarith only[G,S,C,E,T,F,B,V,H,L]
  ·obtain K|K:=K
   ·obtain B|B:=B
    ·obtain P|P:=lt_or_ge ((r-e)/2) 0
     ·linarith only[P,M,Q,H]
     ·obtain A|A|A:=A
      ·linarith only[G,C,O,A,E,K,Q,H,N,U,L]
      ·linarith only[G,P,C,O,M,A,E,T,B,K,Q,U]
      ·linarith only[G,P,S,C,M,A,E,T,K,H,L]
    ·obtain A|A|A:=A
     ·linarith only[G,C,O,A,E,B,K,H,N,U,L]
     ·linarith only[G,C,O,A,E,o,T,B,K,H,U]
     ·linarith only[G,S,C,A,E,T,B,K,H,L]
   ·obtain F|F:=F
    ·obtain B|B:=B
     ·obtain W|W:=lt_or_ge ((r-e)/2) 0
      ·linarith only[W,M,Q,H]
      ·obtain A|A|A:=A
       ·obtain c|c:=lt_or_ge ((r-e)/2) 32
        ·linarith only[c,C,O,M,A,F,B,Q,N]
        ·linarith only[G,c,S,C,f,O,M,E,F,K,N,L]
       ·linarith only[G,C,O,A,E,T,K,Q,H,U,L]
       ·linarith only[G,W,S,C,M,A,E,F,K,N,L]
     ·obtain A|A|A:=A
      ·obtain m|m:=lt_or_ge ((r-e)/2) 32
       ·linarith only[m,C,O,M,A,o,F,B,N]
       ·linarith only[G,m,C,f,O,M,E,F,B,K,N,L]
      ·linarith only[G,C,O,A,E,T,B,K,H,U,L]
      ·linarith only[G,C,A,E,F,B,K,H,N,L]
    ·obtain B|B:=B
     ·obtain W|W:=lt_or_ge ((r-e)/2) 0
      ·linarith only[W,M,Q,H]
      ·obtain A|A|A:=A
       ·obtain c|c:=lt_or_ge ((r-e)/2) 32
        ·linarith only[c,O,M,A,F,Q]
        ·linarith only[G,c,S,C,f,O,M,E,F,K,N,L]
       ·linarith only[G,C,O,A,E,T,K,Q,H,U,L]
       ·linarith only[G,W,S,C,M,A,E,F,K,N,L]
     ·linarith only[G,S,C,E,T,F,B,K,H,L]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have L:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have B:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have M:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have C:0 ≤ e:=by clear * - en ii iv vn eu en;omega
  have N:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have O:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have P:8*k-4*w-34-31*i ≤ cash:=by clear * - floor ii iv vn eu en;omega
  have E:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have F:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have G:64 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 64:=by clear * - lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have Q:g ≤ r:=by clear * - gr ii iv vn eu en;omega
  have A:5*g ≤ 4*r ∨ 2*g ≤ w+r:=by clear * - fd ii iv vn eu en;omega
  by_contra! hn
  have K:1+(2135)*k+(10011)*r+(-9997)*e+(2132)*w+(-9997)*g+(10005)*i+(2)*v+(9999)*((2:ℤ)^l*D)+(10000)*e+(1136)*cash ≤ 0:=by clear * - hn;omega
  obtain A|A:=A
  ·linarith only[K,B,F,G,H,M,A,C,N,P,E]
  ·linarith only[K,L,B,F,G,H,Q,A,C,O,E]
 ·have A:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have B:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have C:0 ≤ e:=by clear * - en ii iv vn eu en;omega
  have E:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have F:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have G:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have H:64 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 64:=by clear * - lh ii iv vn eu en;omega
  have K:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have L:k ≤ r-w ∧ r-w ≤ k:=by clear * - kn ii iv vn eu en;omega
  have M:g-((2:ℤ)^l*D) ≤ r+i:=by clear * - lg ii iv vn eu en;omega
  by_contra! hn
  have N:1+(2135)*k+(10011)*r+(-9997)*e+(2132)*w+(-9997)*g+(10005)*i+(2)*v+(9999)*((2:ℤ)^l*D)+(10000)*e+(1136)*cash ≤ 0:=by clear * - hn;omega
  linarith only[N,A,B,H,K,L,M,C,E,F,G]
 ·have H:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have C:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have V:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have E:0 ≤ e:=by clear * - en ii iv vn eu en;omega
  have K:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have W:8*k-4*w-34-31*i ≤ cash:=by clear * - floor ii iv vn eu en;omega
  have L:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have M:0 ≤ a:=by clear * - an ii iv vn eu en;omega
  have N:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have F:64 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 64:=by clear * - lh ii iv vn eu en;omega
  have S:k-r+w ≤ 64*((k-r+w)/64) ∧ 64*((k-r+w)/64) ≤ k-r+w:=by clear * - td ii iv vn eu en;omega
  have T:g ≤ 8*64*(g/512) ∧ 8*64*(g/512) ≤ g:=by clear * - gd ii iv vn eu en;omega
  have U:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have O:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w:=by clear * - wm ii iv vn eu en;omega
  have c:w ≤ 2*r+i-4*v:=by clear * - wv ii iv vn eu en;omega
  have P:5*w ≤ 4*g+4*r-2*e+5*i+2:=by clear * - wp ii iv vn eu en;omega
  have B:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-64 ≤ 2*64*((k-r+w-64)/128) ∧ 2*64*((k-r+w-64)/128) ≤ k-r+w-64:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have G:1+(2135)*k+(10011)*r+(-9997)*e+(2132)*w+(-9997)*g+(10005)*i+(2)*v+(9999)*((2:ℤ)^l*D)+(10000)*e+(1136)*cash ≤ 0:=by clear * - hn;omega
  obtain B|B:=B
  ·linarith only[G,H,C,M,F,U,O,P,B,E,K,L]
  ·obtain Q|Q:=lt_or_ge ((k-r+w)/64) 11
   ·obtain A|A:=lt_or_ge ((k-r+w-64)/128) 5
    ·linarith only[G,A,H,C,M,N,F,U,O,B,E,K,L]
    ·linarith only[Q,A,S,B]
   ·obtain A|A:=lt_or_ge (g/512) 2
    ·linarith only[G,Q,A,C,N,F,S,T,V,c,P,E,W]
    ·linarith only[G,A,H,C,M,N,F,T,O,P,E,K,L]

def T75L485 : ueU := ⟨955,4483,-4574,952,-4469,10005,-6748,4471,10000⟩
theorem T75gL485 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=4) : T75L485.Good72 909 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣16) pd
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=16:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L485,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have H:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have q:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have W:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have P:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have Q:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have m:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have K:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have V:8*k-4*w-34-31*i ≤ cash:=by clear * - floor ii iv vn eu en;omega
  have F:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have s:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have M:16 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 16:=by clear * - lh ii iv vn eu en;omega
  have O:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have A:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w:=by clear * - stp ii iv vn eu en;omega
  have C:g ≤ 0 ∧ 0 ≤ g:=by clear * - g0 ii iv vn eu en;omega
  have U:w ≤ r+i:=by clear * - wi ii iv vn eu en;omega
  have N:0 ≤ w ∨ -w ≤ k:=by clear * - zero ii iv vn eu en;omega
  have S:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0:=by clear * - z3 ii iv vn eu en;omega
  have c:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k:=by clear * - z3 ii iv vn eu en;omega
  have B:i+v ≤ 0 ∨ e ≤ 0:=by clear * - nd ii iv vn eu en;omega
  have G:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D):=by clear * - zl ii iv vn eu en;omega
  have L:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-16 ≤ 2*16*((k-r+w-16)/32) ∧ 2*16*((k-r+w-16)/32) ≤ k-r+w-16:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have E:1+(955)*k+(4483)*r+(-4574)*e+(952)*w+(-4469)*g+(10005)*i+(-6748)*v+(4471)*((2:ℤ)^l*D)+(10000)*0+(909)*cash ≤ 0:=by clear * - hn g0;omega
  obtain N|N:=N
  ·obtain L|L:=L
   ·obtain B|B:=B
    ·obtain T|T:=lt_or_ge ((r-e)/2) 0
     ·linarith only[T,O,P,Q]
     ·obtain A|A|A:=A
      ·linarith only[E,H,M,A,C,N,L,P,m,K,F]
      ·linarith only[E,M,A,C,U,B,L,P,Q,V,F]
      ·linarith only[E,T,H,O,A,C,N,B,L,K,F]
    ·obtain A|A|A:=A
     ·linarith only[E,H,M,A,C,N,B,L,m,K,F]
     ·linarith only[E,M,A,C,W,U,B,L,Q,V,F]
     ·linarith only[E,H,A,C,N,B,L,Q,K,F]
   ·obtain G|G:=G
    ·obtain B|B:=B
     ·obtain f|f:=lt_or_ge ((r-e)/2) 0
      ·linarith only[f,O,P,Q]
      ·obtain A|A|A:=A
       ·linarith only[E,H,M,A,C,N,G,P,m,K,F]
       ·linarith only[E,f,q,M,O,A,C,U,B,G,P,V]
       ·linarith only[E,f,H,O,A,C,N,B,G,K,F]
     ·obtain A|A|A:=A
      ·linarith only[E,H,M,A,C,N,B,G,m,K,F]
      ·linarith only[E,q,M,A,C,W,U,B,G,Q,V]
      ·linarith only[E,H,A,C,U,N,B,G,K,F]
    ·obtain B|B:=B
     ·obtain f|f:=lt_or_ge ((r-e)/2) 0
      ·linarith only[f,O,P,Q]
      ·obtain A|A|A:=A
       ·obtain o|o:=lt_or_ge ((r-e)/2) 8
        ·linarith only[o,q,M,O,A,N,B,P,m]
        ·linarith only[E,o,H,s,M,O,C,N,B,P,K,F]
       ·linarith only[E,M,A,C,U,B,G,P,Q,V,F]
       ·linarith only[E,f,H,O,A,C,N,B,G,K,F]
     ·linarith only[E,H,C,U,N,B,G,m,K,F]
  ·obtain G|G:=G
   ·obtain B|B:=B
    ·obtain T|T:=lt_or_ge ((r-e)/2) 0
     ·linarith only[T,O,P,Q]
     ·obtain L|L:=L
      ·linarith only[E,T,H,O,C,B,G,L,Q,K,F]
      ·obtain A|A|A:=A
       ·linarith only[E,M,A,C,N,B,G,P,K,V,F]
       ·linarith only[E,T,q,M,O,A,C,U,B,G,P,V]
       ·linarith only[E,T,H,O,A,C,B,G,Q,K,F]
    ·obtain L|L:=L
     ·obtain S|S:=S
      ·linarith only[E,H,C,S,B,G,L,Q,K,F]
      ·linarith only[E,H,C,W,S,B,G,L,K,F]
     ·obtain A|A|A:=A
      ·linarith only[E,M,A,C,W,N,B,G,K,V,F]
      ·linarith only[E,q,M,A,C,W,U,B,G,Q,V]
      ·obtain S|S:=S
       ·linarith only[E,H,A,C,U,S,B,G,Q,F]
       ·linarith only[E,H,A,C,W,S,B,G,K,F]
   ·obtain B|B:=B
    ·obtain T|T:=lt_or_ge ((r-e)/2) 0
     ·linarith only[T,O,P,Q]
     ·obtain L|L:=L
      ·obtain A|A|A:=A
       ·linarith only[E,H,M,A,C,N,B,L,P,K,F]
       ·linarith only[E,M,A,C,U,B,G,P,Q,V,F]
       ·linarith only[E,T,H,O,A,C,N,B,L,K,F]
      ·obtain A|A|A:=A
       ·obtain o|o:=lt_or_ge ((r-e)/2) 8
        ·linarith only[o,M,O,A,N,P]
        ·linarith only[E,o,H,s,M,O,C,N,B,P,K,F]
       ·linarith only[E,M,A,C,U,B,G,P,Q,V,F]
       ·linarith only[E,T,H,O,A,C,N,B,G,K,F]
    ·obtain S|S:=S
     ·linarith only[E,H,C,N,S,B,G,Q,K,F]
     ·obtain L|L:=L
      ·linarith only[E,H,C,W,N,S,B,L,K,F]
      ·obtain A|A|A:=A
       ·obtain c|c|c:=c
        ·linarith only[E,H,M,A,C,N,c,B,G,K,F]
        ·linarith only[E,H,M,A,C,c,B,G,m,K,F]
        ·obtain y|y:=lt_or_ge v 1
         ·linarith only[E,y,H,M,A,C,S,c,B,G,F]
         ·obtain x|x:=lt_or_ge ((r-e)/2) 9
          ·linarith only[x,M,O,A,c,B]
          ·linarith only[E,x,H,s,M,O,C,W,c,B,K,F]
       ·linarith only[E,M,A,C,W,U,S,B,G,V,F]
       ·linarith only[E,H,A,C,W,S,B,G,K,F]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have L:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have M:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have N:0 ≤ e:=by clear * - en ii iv vn eu en;omega
  have O:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have B:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have P:8*k-4*w-34-31*i ≤ cash:=by clear * - floor ii iv vn eu en;omega
  have C:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have E:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have F:16 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 16:=by clear * - lh ii iv vn eu en;omega
  have G:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have H:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have Q:g ≤ r:=by clear * - gr ii iv vn eu en;omega
  have A:5*g ≤ 4*r ∨ 2*g ≤ w+r:=by clear * - fd ii iv vn eu en;omega
  by_contra! hn
  have K:1+(955)*k+(4483)*r+(-4574)*e+(952)*w+(-4469)*g+(10005)*i+(-6748)*v+(4471)*((2:ℤ)^l*D)+(10000)*e+(909)*cash ≤ 0:=by clear * - hn;omega
  obtain A|A:=A
  ·linarith only[K,E,F,G,M,H,A,O,B,P,C]
  ·linarith only[K,L,E,F,G,H,Q,A,N,B,C]
 ·have B:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have N:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have O:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have C:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have E:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have F:16 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 16:=by clear * - lh ii iv vn eu en;omega
  have G:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have H:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have K:k ≤ r-w ∧ r-w ≤ k:=by clear * - kn ii iv vn eu en;omega
  have L:g-((2:ℤ)^l*D) ≤ r+i:=by clear * - lg ii iv vn eu en;omega
  have A:v ≤ 0 ∨ 2 ≤ r:=by clear * - vr ii iv vn eu en;omega
  by_contra! hn
  have M:1+(955)*k+(4483)*r+(-4574)*e+(952)*w+(-4469)*g+(10005)*i+(-6748)*v+(4471)*((2:ℤ)^l*D)+(10000)*e+(909)*cash ≤ 0:=by clear * - hn;omega
  obtain A|A:=A
  ·linarith only[M,B,F,G,H,K,L,A,O,C,E]
  ·linarith only[M,B,F,G,H,K,L,A,N,C,E]
 ·have c:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have o:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have A:0 ≤ e:=by clear * - en ii iv vn eu en;omega
  have x:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have S:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have s:8*k-4*w-34-31*i ≤ cash:=by clear * - floor ii iv vn eu en;omega
  have G:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have H:0 ≤ a:=by clear * - an ii iv vn eu en;omega
  have F:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have B:16 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 16:=by clear * - lh ii iv vn eu en;omega
  have f:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have K:k-r+w ≤ 16*((k-r+w)/16) ∧ 16*((k-r+w)/16) ≤ k-r+w:=by clear * - td ii iv vn eu en;omega
  have L:g ≤ 8*16*(g/128) ∧ 8*16*(g/128) ≤ g:=by clear * - gd ii iv vn eu en;omega
  have m:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have M:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have N:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w:=by clear * - wm ii iv vn eu en;omega
  have W:w ≤ 2*r+i-4*v:=by clear * - wv ii iv vn eu en;omega
  have q:5*w ≤ 4*g+4*r-2*e+5*i+2:=by clear * - wp ii iv vn eu en;omega
  have U:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-16 ≤ 2*16*((k-r+w-16)/32) ∧ 2*16*((k-r+w-16)/32) ≤ k-r+w-16:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have C:1+(955)*k+(4483)*r+(-4574)*e+(952)*w+(-4469)*g+(10005)*i+(-6748)*v+(4471)*((2:ℤ)^l*D)+(10000)*e+(909)*cash ≤ 0:=by clear * - hn;omega
  obtain U|U:=U
  ·linarith only[C,c,H,B,m,M,N,W,U,A,S,G]
  ·obtain V|V:=lt_or_ge ((k-r+w)/16) 11
   ·obtain O|O:=lt_or_ge i 1
    ·obtain E|E:=lt_or_ge ((k-r+w-16)/32) 5
     ·linarith only[C,E,c,H,F,B,m,M,N,U,A,S,G]
     ·linarith only[V,E,K,U]
    ·linarith only[C,V,O,H,F,B,K,m,M,N,A,S,G]
   ·obtain O|O:=lt_or_ge ((r-e)/2) 43
    ·linarith only[C,V,O,o,H,F,B,f,K,m,N,W,x,G]
    ·obtain E|E:=lt_or_ge i 1
     ·obtain P|P:=lt_or_ge k 91
      ·obtain Q|Q:=lt_or_ge (g/128) 2
       ·linarith only[V,O,E,P,Q,f,K,L,q,A]
       ·linarith only[C,E,P,Q,o,H,F,B,L,N,A,S,G]
      ·obtain Q|Q:=lt_or_ge ((k-r+w)/16) 12
       ·obtain T|T:=lt_or_ge (g/128) 2
        ·linarith only[C,O,E,P,Q,T,F,B,f,K,L,M,A,s]
        ·linarith only[C,Q,T,c,H,F,B,K,L,M,N,A,S,G]
       ·obtain T|T:=lt_or_ge (g/128) 2
        ·linarith only[C,E,Q,T,o,F,B,K,L,W,q,A,s]
        ·linarith only[C,T,c,H,F,B,L,M,N,W,A,S,G]
     ·obtain P|P:=lt_or_ge (g/128) 2
      ·linarith only[C,V,O,E,P,F,B,f,K,L,M,q,A,G]
      ·linarith only[C,E,P,H,F,B,L,M,N,W,A,S,G]

def T75L449 : ueU := ⟨35516,160525,2700,35513,-160510,1000005,-176028,160513,0⟩
theorem T75gL449 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=3) : T75L449.Good72 33334 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:8∣(2:ℤ)^l:=show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣8) pd
 have gd:64∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=8:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L449,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have H:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have Q:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have E:0 ≤ e:=by clear * - en ii iv vn eu en;omega
  have P:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have W:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have L:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have S:8*k-4*w-34-31*i ≤ cash:=by clear * - floor ii iv vn eu en;omega
  have K:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have c:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have N:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8:=by clear * - lh ii iv vn eu en;omega
  have A:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w:=by clear * - stp ii iv vn eu en;omega
  have F:g ≤ 0 ∧ 0 ≤ g:=by clear * - g0 ii iv vn eu en;omega
  have V:w ≤ r+i:=by clear * - wi ii iv vn eu en;omega
  have O:0 ≤ w ∨ -w ≤ k:=by clear * - zero ii iv vn eu en;omega
  have B:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0:=by clear * - z3 ii iv vn eu en;omega
  have T:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k:=by clear * - z3 ii iv vn eu en;omega
  have C:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D):=by clear * - zl ii iv vn eu en;omega
  have M:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-8 ≤ 2*8*((k-r+w-8)/16) ∧ 2*8*((k-r+w-8)/16) ≤ k-r+w-8:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have G:1+(35516)*k+(160525)*r+(2700)*e+(35513)*w+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*((2:ℤ)^l*D)+(33334)*cash ≤ 0:=by clear * - hn g0;omega
  obtain O|O:=O
  ·obtain M|M:=M
   ·obtain A|A|A:=A
    ·linarith only[G,H,N,A,F,O,E,M,W,L,K]
    ·linarith only[G,N,A,F,Q,V,E,M,P,S,K]
    ·linarith only[G,H,A,F,O,E,M,P,L,K]
   ·obtain C|C:=C
    ·obtain A|A|A:=A
     ·linarith only[G,H,N,A,F,O,C,E,W,L,K]
     ·obtain B|B:=B
      ·obtain U|U:=lt_or_ge i 1
       ·linarith only[G,U,N,A,F,V,B,C,E,P,S]
       ·linarith only[G,U,c,N,F,V,B,C,E,P,K]
      ·linarith only[G,H,N,A,F,Q,B,C,E,S]
     ·linarith only[G,H,A,F,O,C,E,P,L,K]
    ·linarith only[G,H,F,V,O,C,E,W,L,K]
  ·obtain C|C:=C
   ·obtain M|M:=M
    ·obtain B|B:=B
     ·linarith only[G,H,F,B,C,E,M,P,L,K]
     ·linarith only[G,H,F,Q,B,C,E,M,L,K]
    ·obtain A|A|A:=A
     ·linarith only[G,H,N,A,F,O,C,E,L,S,K]
     ·obtain B|B:=B
      ·obtain U|U:=lt_or_ge i 1
       ·linarith only[G,U,N,A,F,V,B,C,E,P,S]
       ·linarith only[G,U,c,N,F,V,B,C,E,P,K]
      ·linarith only[G,H,N,A,F,Q,B,C,E,S]
     ·obtain B|B:=B
      ·linarith only[G,H,A,F,B,C,E,P,L,K]
      ·linarith only[G,H,A,F,Q,B,C,E,L,K]
   ·obtain B|B:=B
    ·linarith only[G,H,F,O,B,C,E,P,L,K]
    ·obtain M|M:=M
     ·linarith only[G,H,F,Q,O,B,E,M,L,K]
     ·obtain A|A|A:=A
      ·obtain T|T|T:=T
       ·linarith only[G,H,N,A,F,O,T,C,E,L,K]
       ·linarith only[G,H,N,A,F,O,T,C,E,L,K]
       ·linarith only[G,H,N,A,F,Q,T,C,E,L,K]
      ·linarith only[G,H,N,A,F,Q,B,C,E,S]
      ·linarith only[G,H,A,F,Q,B,C,E,L,K]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have C:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have M:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have N:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have O:8*k-4*w-34-31*i ≤ cash:=by clear * - floor ii iv vn eu en;omega
  have E:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have F:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have G:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8:=by clear * - lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have K:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have P:g ≤ r:=by clear * - gr ii iv vn eu en;omega
  have A:5*g ≤ 4*r ∨ 2*g ≤ w+r:=by clear * - fd ii iv vn eu en;omega
  by_contra! hn
  have L:1+(35516)*k+(160525)*r+(2700)*e+(35513)*w+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*((2:ℤ)^l*D)+(33334)*cash ≤ 0:=by clear * - hn;omega
  obtain A|A:=A
  ·linarith only[L,B,F,G,H,C,K,A,M,O,E]
  ·linarith only[L,B,F,G,H,C,K,P,A,N,E]
 ·have E:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have T:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have V:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have W:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have F:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have G:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have H:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8:=by clear * - lh ii iv vn eu en;omega
  have O:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have K:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have B:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have C:k ≤ r-w ∧ r-w ≤ k:=by clear * - kn ii iv vn eu en;omega
  have P:g-((2:ℤ)^l*D) ≤ r+i:=by clear * - lg ii iv vn eu en;omega
  have A:v ≤ 0 ∨ 2 ≤ r:=by clear * - vr ii iv vn eu en;omega
  have U:g-((2:ℤ)^l*D) ≤ 8*((g-(2:ℤ)^l*D)/8) ∧ 8*((g-(2:ℤ)^l*D)/8) ≤ g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have L:1+(35516)*k+(160525)*r+(2700)*e+(35513)*w+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*((2:ℤ)^l*D)+(33334)*cash ≤ 0:=by clear * - hn;omega
  obtain A|A:=A
  ·linarith only[L,E,H,K,B,C,P,A,W,F,G]
  ·obtain M|M:=lt_or_ge v 1
   ·linarith only[L,M,E,H,K,B,C,P,A,F,G]
   ·obtain N|N:=lt_or_ge ((r-e)/2) 1
    ·linarith only[N,O,A,V]
    ·obtain Q|Q:=lt_or_ge k 3
     ·linarith only[M,N,Q,O,T,B,C,F]
     ·obtain S|S:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 1
      ·linarith only[L,M,N,Q,S,E,H,O,K,B,C,U,G]
      ·linarith only[L,S,E,H,K,T,B,C,P,U,F,G]
 ·have N:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have s:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have y:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have U:0 ≤ e:=by clear * - en ii iv vn eu en;omega
  have m:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have V:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have C:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have E:0 ≤ a:=by clear * - an ii iv vn eu en;omega
  have K:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have A:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8:=by clear * - lh ii iv vn eu en;omega
  have L:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have W:k-r+w ≤ 8*((k-r+w)/8) ∧ 8*((k-r+w)/8) ≤ k-r+w:=by clear * - td ii iv vn eu en;omega
  have c:g ≤ 8*8*(g/64) ∧ 8*8*(g/64) ≤ g:=by clear * - gd ii iv vn eu en;omega
  have M:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have x:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have B:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w:=by clear * - wm ii iv vn eu en;omega
  have O:w ≤ 2*r+i-4*v:=by clear * - wv ii iv vn eu en;omega
  have F:5*w ≤ 4*g+4*r-2*e+5*i+2:=by clear * - wp ii iv vn eu en;omega
  have P:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a:=by clear * - va ii iv vn eu en;omega
  have f:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-8 ≤ 2*8*((k-r+w-8)/16) ∧ 2*8*((k-r+w-8)/16) ≤ k-r+w-8:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have G:1+(35516)*k+(160525)*r+(2700)*e+(35513)*w+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*((2:ℤ)^l*D)+(33334)*cash ≤ 0:=by clear * - hn;omega
  obtain f|f:=f
  ·linarith only[G,N,E,A,M,B,O,F,f,U,V,C]
  ·obtain Q|Q:=lt_or_ge i 1
   ·obtain S|S:=lt_or_ge ((k-r+w)/8) 11
    ·linarith only[G,S,N,E,K,A,W,M,y,x,B,V,C]
    ·obtain T|T:=lt_or_ge ((r-e)/2) 22
     ·obtain H|H:=lt_or_ge e 1
      ·linarith only[Q,T,H,s,E,A,L,M,B,O]
      ·obtain o|o:=lt_or_ge ((r-e)/2) 21
       ·linarith only[Q,o,E,A,L,M,B,F,m]
       ·obtain P|P:=P
        ·obtain q|q:=lt_or_ge (g/64) 2
         ·linarith only[G,S,H,o,q,N,K,A,L,W,c,F,P,C]
         ·linarith only[Q,T,q,E,L,c,B,F,m]
        ·linarith only[G,S,T,K,A,L,W,M,B,O,F,P,m,C]
     ·obtain H|H:=lt_or_ge (g/64) 2
      ·linarith only[G,S,T,H,N,K,A,L,W,c,x,F,U,C]
      ·linarith only[G,H,N,E,K,A,c,B,O,F,U,V,C]
   ·linarith only[G,Q,s,E,K,A,M,B,O,U,V,C]


set_option maxHeartbeats 14000000
def T75L411 : ueU := ⟨3404,4412,-2458,-381,-4397,10005,-9382,4400,0⟩
theorem T75gL411 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=2) : T75L411.Good75 1000 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor bonus
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣4) pd
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=4:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L411,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have L:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have f:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have m:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have W:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have T:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have o:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have S:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have x:8*k-4*w-34-31*i ≤ cash:=by clear * - floor ii iv vn eu en;omega
  have H:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have c:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have M:4 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 4:=by clear * - lh ii iv vn eu en;omega
  have V:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have B:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w:=by clear * - stp ii iv vn eu en;omega
  have C:g ≤ 0 ∧ 0 ≤ g:=by clear * - g0 ii iv vn eu en;omega
  have P:w ≤ r+i:=by clear * - wi ii iv vn eu en;omega
  have N:0 ≤ w ∨ -w ≤ k:=by clear * - zero ii iv vn eu en;omega
  have Q:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0:=by clear * - z3 ii iv vn eu en;omega
  have q:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k:=by clear * - z3 ii iv vn eu en;omega
  have A:i+v ≤ 0 ∨ e ≤ 0:=by clear * - nd ii iv vn eu en;omega
  have K:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w ∨ k ≤ 1:=by clear * - sh ii iv vn eu en;omega
  have F:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D):=by clear * - zl ii iv vn eu en;omega
  have G:k ≤ 2 ∨ 1 ≤ r ∨ w ≤ -1 ∨ 1 ≤ w ∨ 1 ≤ i ∨ 1 ≤ v ∨ 4 ≤ cash:=by clear * - bonus rn g0 ii iv vn eu en;omega
  have O:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-4 ≤ 2*4*((k-r+w-4)/8) ∧ 2*4*((k-r+w-4)/8) ≤ k-r+w-4:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have E:1+(3404)*k+(4412)*r+(-2458)*e+(-381)*w+(-4397)*g+(10005)*i+(-9382)*v+(4400)*((2:ℤ)^l*D)+(1000)*cash ≤ 0:=by clear * - hn g0;omega
  obtain F|F:=F
  ·obtain A|A:=A
   ·obtain N|N:=N
    ·obtain U|U:=lt_or_ge ((r-e)/2) 0
     ·linarith only[U,V,W,T]
     ·obtain O|O:=O
      ·linarith only[E,U,L,V,C,N,A,O,T,S,H]
      ·obtain B|B|B:=B
       ·linarith only[E,M,B,C,N,A,F,W,o,S,H]
       ·obtain G|G|G|G|G|G|G:=G
        ·linarith only[f,M,B,P,A,G]
        ·obtain K|K|K|K|K:=K
         ·linarith only[K,G]
         ·linarith only[E,L,c,M,C,P,A,K,F,W,H]
         ·linarith only[E,M,B,C,A,K,F,G,W,x,H]
         ·linarith only[E,L,c,M,C,P,A,K,F,W,H]
         ·linarith only[f,M,B,P,A,K]
        ·linarith only[N,G]
        ·obtain K|K|K|K|K:=K
         ·linarith only[f,P,A,K,G]
         ·linarith only[E,L,c,M,C,P,A,K,F,W,H]
         ·linarith only[K,G]
         ·linarith only[E,L,c,M,C,P,A,K,F,W,H]
         ·linarith only[f,M,B,P,A,K]
        ·linarith only[f,A,G]
        ·linarith only[L,A,G]
        ·linarith only[E,U,L,c,M,V,C,P,A,F,G,T]
       ·linarith only[E,U,L,V,B,C,N,F,T,S,H]
    ·obtain U|U:=lt_or_ge ((r-e)/2) 0
     ·linarith only[U,V,W,T]
     ·obtain O|O:=O
      ·linarith only[E,U,L,V,C,N,A,O,T,S,H]
      ·obtain B|B|B:=B
       ·linarith only[E,L,M,B,C,N,A,F,W,S,H]
       ·obtain G|G|G|G|G|G|G:=G
        ·linarith only[f,M,B,P,A,G]
        ·obtain K|K|K|K|K:=K
         ·linarith only[K,G]
         ·linarith only[E,L,c,M,C,P,A,K,F,W,H]
         ·linarith only[E,M,B,C,A,K,F,G,W,x,H]
         ·linarith only[E,L,c,M,C,P,A,K,F,W,H]
         ·linarith only[f,M,B,P,A,K]
        ·linarith only[E,U,f,M,V,B,C,A,F,G,T,x]
        ·obtain K|K|K|K|K:=K
         ·linarith only[f,P,A,K,G]
         ·linarith only[E,L,c,M,C,P,A,K,F,W,H]
         ·linarith only[K,G]
         ·linarith only[E,L,c,M,C,P,A,K,F,W,H]
         ·linarith only[f,M,B,P,A,K]
        ·linarith only[f,A,G]
        ·linarith only[L,A,G]
        ·linarith only[E,U,L,c,M,V,C,P,A,F,G,T]
       ·linarith only[E,U,L,V,B,C,A,F,T,S,H]
   ·obtain O|O:=O
    ·obtain Q|Q:=Q
     ·linarith only[E,L,C,Q,A,F,O,T,S,H]
     ·linarith only[E,L,C,m,Q,A,F,O,S,H]
    ·obtain B|B|B:=B
     ·linarith only[E,L,M,B,C,m,A,F,T,S,H]
     ·obtain Q|Q:=Q
      ·obtain G|G|G|G|G|G|G:=G
       ·linarith only[E,M,B,C,m,P,A,F,G,T,H]
       ·linarith only[E,L,c,M,C,P,Q,A,F,G,H]
       ·linarith only[E,M,B,C,Q,A,F,G,T,x,H]
       ·linarith only[E,L,c,M,C,P,Q,A,F,G,H]
       ·linarith only[E,c,M,C,P,Q,A,F,G,T,H]
       ·linarith only[Q,G]
       ·linarith only[E,L,c,M,C,P,Q,A,F,G,T]
      ·linarith only[E,M,B,C,m,Q,A,F,x,H]
     ·obtain Q|Q:=Q
      ·linarith only[E,L,B,C,P,Q,A,F,T,H]
      ·linarith only[E,L,B,C,m,Q,A,F,S,H]
  ·obtain N|N:=N
   ·obtain A|A:=A
    ·obtain U|U:=lt_or_ge ((r-e)/2) 0
     ·linarith only[U,V,W,T]
     ·obtain O|O:=O
      ·linarith only[E,U,L,V,C,P,N,F,O,S,H]
      ·obtain B|B|B:=B
       ·obtain s|s:=lt_or_ge ((r-e)/2) 2
        ·linarith only[s,f,M,V,B,N,A,W,o]
        ·linarith only[E,s,L,c,M,V,C,N,F,o,S,H]
       ·linarith only[E,U,L,M,V,B,C,P,A,F,T,H]
       ·linarith only[E,U,L,V,B,C,N,F,o,S,H]
    ·obtain O|O:=O
     ·linarith only[E,L,C,N,A,F,O,T,S,H]
     ·obtain B|B|B:=B
      ·obtain y|y:=lt_or_ge i 1
       ·linarith only[E,y,M,B,C,N,A,F,o,S,H]
       ·linarith only[E,y,M,B,C,m,N,A,F,o,H]
      ·linarith only[E,L,M,B,C,m,P,N,A,F,H]
      ·linarith only[E,B,C,N,A,F,T,o,S,H]
   ·obtain A|A:=A
    ·obtain U|U:=lt_or_ge ((r-e)/2) 0
     ·linarith only[U,V,W,T]
     ·obtain O|O:=O
      ·linarith only[E,U,L,V,C,N,A,O,T,S,H]
      ·obtain B|B|B:=B
       ·obtain s|s:=lt_or_ge ((r-e)/2) 2
        ·linarith only[s,M,V,B,N,W]
        ·linarith only[E,s,L,c,M,V,C,N,A,F,S,H]
       ·linarith only[E,U,L,M,V,B,C,P,A,F,T,H]
       ·linarith only[E,U,L,V,B,C,N,A,F,S,H]
    ·obtain Q|Q:=Q
     ·linarith only[E,L,C,N,Q,A,F,T,S,H]
     ·obtain O|O:=O
      ·linarith only[E,L,C,m,N,Q,A,O,S,H]
      ·obtain B|B|B:=B
       ·obtain q|q|q:=q
        ·linarith only[E,L,M,B,C,N,q,A,F,S,H]
        ·linarith only[E,L,M,B,C,N,q,A,F,S,H]
        ·linarith only[E,L,M,B,C,m,q,A,F,S,H]
       ·linarith only[E,L,M,B,C,m,Q,A,F,H]
       ·linarith only[E,L,B,C,m,Q,A,F,S,H]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have L:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have M:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have B:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have N:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have C:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have O:8*k-4*w-34-31*i ≤ cash:=by clear * - floor ii iv vn eu en;omega
  have E:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have F:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have G:4 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 4:=by clear * - lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have P:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have Q:g ≤ r:=by clear * - gr ii iv vn eu en;omega
  have A:2*g ≤ w+r ∨ 2*g-i ≤ r:=by clear * - far ii iv vn eu en;omega
  by_contra! hn
  have K:1+(3404)*k+(4412)*r+(-2458)*e+(-381)*w+(-4397)*g+(10005)*i+(-9382)*v+(4400)*((2:ℤ)^l*D)+(1000)*cash ≤ 0:=by clear * - hn;omega
  obtain A|A:=A
  ·linarith only[K,L,F,G,H,P,Q,A,B,C,E]
  ·linarith only[K,F,G,H,M,A,B,N,C,O,E]
 ·have Q:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have q:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have S:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have F:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have o:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have B:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have G:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have H:4 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 4:=by clear * - lh ii iv vn eu en;omega
  have C:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have K:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have V:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have A:k ≤ r-w ∧ r-w ≤ k:=by clear * - kn ii iv vn eu en;omega
  have O:g-((2:ℤ)^l*D) ≤ r+i:=by clear * - lg ii iv vn eu en;omega
  have L:v ≤ 0 ∨ 2 ≤ r:=by clear * - vr ii iv vn eu en;omega
  have T:g-((2:ℤ)^l*D) ≤ 4*((g-(2:ℤ)^l*D)/4) ∧ 4*((g-(2:ℤ)^l*D)/4) ≤ g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have M:1+(3404)*k+(4412)*r+(-2458)*e+(-381)*w+(-4397)*g+(10005)*i+(-9382)*v+(4400)*((2:ℤ)^l*D)+(1000)*cash ≤ 0:=by clear * - hn;omega
  obtain U|U:=lt_or_ge ((r-e)/2) 0
  ·linarith only[U,C,F,o]
  ·obtain L|L:=L
   ·obtain N|N:=lt_or_ge e 1
    ·linarith only[M,N,Q,H,K,A,O,L,o,B,G]
    ·obtain E|E:=lt_or_ge i 1
     ·obtain P|P:=lt_or_ge k 1
      ·linarith only[U,N,E,P,q,C,A,B]
      ·linarith only[M,P,Q,H,K,A,O,L,F,B,G]
     ·linarith only[M,U,E,H,C,K,A,O,L,F,B,G]
   ·obtain N|N:=lt_or_ge i 1
    ·obtain E|E:=lt_or_ge ((r-e)/2) 1
     ·linarith only[E,C,L,F]
     ·obtain P|P:=lt_or_ge v 1
      ·linarith only[M,E,P,Q,H,C,K,A,O,F,B,G]
      ·obtain W|W:=lt_or_ge k 3
       ·linarith only[N,E,P,W,C,V,A,B]
       ·obtain c|c:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 1
        ·linarith only[M,E,W,c,Q,H,C,K,S,V,A,T,G]
        ·obtain f|f:=lt_or_ge ((r-e)/2) 2
         ·linarith only[N,c,f,C,O,T,F]
         ·obtain m|m:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 2
          ·linarith only[M,f,m,Q,H,C,K,S,V,A,T,B,G]
          ·linarith only[M,m,Q,H,K,S,A,O,T,F,B,G]
    ·linarith only[M,N,H,K,S,A,O,L,F,B,G]
 ·have M:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have s:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have xa:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have xb:0 ≤ e:=by clear * - en ii iv vn eu en;omega
  have N:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have H:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have E:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have O:0 ≤ a:=by clear * - an ii iv vn eu en;omega
  have F:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have B:4 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 4:=by clear * - lh ii iv vn eu en;omega
  have f:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have V:k-r+w ≤ 4*((k-r+w)/4) ∧ 4*((k-r+w)/4) ≤ k-r+w:=by clear * - td ii iv vn eu en;omega
  have P:g ≤ 8*4*(g/32) ∧ 8*4*(g/32) ≤ g:=by clear * - gd ii iv vn eu en;omega
  have m:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have x:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have C:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w:=by clear * - wm ii iv vn eu en;omega
  have W:w ≤ 2*r+i-4*v:=by clear * - wv ii iv vn eu en;omega
  have o:5*w ≤ 4*g+4*r-2*e+5*i+2:=by clear * - wp ii iv vn eu en;omega
  have G:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a:=by clear * - va ii iv vn eu en;omega
  have S:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-4 ≤ 2*4*((k-r+w-4)/8) ∧ 2*4*((k-r+w-4)/8) ≤ k-r+w-4:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have A:1+(3404)*k+(4412)*r+(-2458)*e+(-381)*w+(-4397)*g+(10005)*i+(-9382)*v+(4400)*((2:ℤ)^l*D)+(1000)*cash ≤ 0:=by clear * - hn;omega
  obtain S|S:=S
  ·linarith only[A,M,O,B,m,C,W,o,S,N,H,E]
  ·obtain q|q:=lt_or_ge ((k-r+w)/4) 11
   ·obtain K|K:=lt_or_ge ((k-r+w-4)/8) 5
    ·obtain Q|Q:=lt_or_ge i 1
     ·obtain U|U:=lt_or_ge e 1
      ·linarith only[A,K,U,M,O,F,B,m,x,C,S,H,E]
      ·obtain c|c:=lt_or_ge ((r-e)/2) 12
       ·linarith only[K,Q,c,s,O,B,f,m,C,S,N,H]
       ·obtain G|G:=G
        ·obtain L|L:=lt_or_ge (g/32) 2
         ·linarith only[A,U,c,L,M,O,F,B,f,P,C,G,H,E]
         ·linarith only[A,K,L,M,O,F,B,P,C,G,S,N,H,E]
        ·linarith only[A,K,M,F,B,m,xa,C,G,S,N,H,E]
     ·linarith only[A,K,Q,O,F,B,m,xa,C,S,N,H,E]
    ·linarith only[q,K,V,S]
   ·obtain K|K:=lt_or_ge i 1
    ·obtain Q|Q:=lt_or_ge ((r-e)/2) 11
     ·linarith only[K,Q,O,B,f,m,C,o,N]
     ·obtain U|U:=lt_or_ge k 23
      ·obtain c|c:=lt_or_ge (g/32) 2
       ·linarith only[q,K,Q,U,c,f,V,P,o,xb]
       ·linarith only[q,K,U,c,s,O,V,P,C,H]
      ·obtain G|G:=G
       ·obtain T|T:=lt_or_ge (g/32) 2
        ·linarith only[A,Q,U,T,M,F,B,f,P,x,o,G,E]
        ·obtain L|L:=lt_or_ge e 1
         ·linarith only[A,T,L,M,s,O,F,B,P,C,W,H,E]
         ·obtain y|y:=lt_or_ge ((k-r+w)/4) 22
          ·linarith only[A,T,y,M,O,F,B,V,P,C,G,N,H,E]
          ·linarith only[A,y,M,O,F,B,V,C,W,o,N,H,E]
       ·obtain T|T:=lt_or_ge v 1
        ·obtain L|L:=lt_or_ge (g/32) 2
         ·linarith only[A,Q,U,T,L,M,F,B,f,P,x,C,G,E]
         ·linarith only[A,T,L,M,F,B,P,C,o,G,N,H,E]
        ·obtain L|L:=lt_or_ge (g/32) 2
         ·linarith only[A,q,T,L,M,F,B,V,P,C,W,G,N,E]
         ·linarith only[A,T,L,M,F,B,P,C,W,G,N,H,E]
    ·obtain Q|Q:=lt_or_ge (g/32) 2
     ·linarith only[A,q,K,Q,s,O,F,B,V,P,C,W,N,E]
     ·linarith only[A,K,Q,s,O,F,B,P,C,W,N,H,E]
set_option maxHeartbeats 3500000 in
theorem h2VariationRow {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
 (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3≤j) (hl:l=1)
 (node:g=0 → (i=1 ∨ v=1) → e=0)
 (sharp:g=0 → r=1 → w=1 → k≤1) :
 0≤39*k+39*r-77*e-7*w-36*g+100*i-100*v+39*((2:ℤ)^l*D)+65*b:=by
 obtain ⟨_,lo,gd,_,td,_,neg⟩:=u4V ft lj
 have power:(2:ℤ)^l=2:=by simp [hl]
 rw[power] at lo gd td neg ⊢
 have cases:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft
 let rh:=(r-e)/2
 let gh:=g/16
 let th:=(k-r+w)/2
 let zh:=(k-r+w-2)/4
 have dlo:-1≤D:=by clear * - lo; omega
 have re:r-e=2*rh:=by clear * - er; unfold rh; omega
 have gt:g=16*gh:=by clear * - gd; unfold gh; omega
 have t2:k-r+w=2*th:=by clear * - td; unfold th; omega
 have t4:0≤D∨k-r+w=4*zh+2:=by
  rcases le_or_gt 0 D with h|h
  ·exact .inl h
  ·have div:4∣k-r+w-2:=by have z:2*D<0:=by omega
                          exact (neg z).2
   right
   clear * - div
   unfold zh
   omega
 clear neg
 simp only[cond_true] at cases
 try rw[power] at cases
 by_contra! h
 have A:39*k+39*r-77*e-7*w-36*g+100*i-100*v+78*D+65*b≤-1:=by clear * - h; omega
 rcases cases with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have sh:=sharp g0
  have nh:=node g0
  have nd:i+v=0∨e=0:=by clear * - nh ii iv vn; omega
  have zw:0≤w∨-w≤k:=by clear * - zero; omega
  have zv:v=0∨2≤r∧w≤0:=by clear * - z3 vn iv ii; omega
  have zk:v=0∨0≤w∨1-w≤k:=by clear * - z3 vn iv ii; omega
  have zd:r-k-w≤2*D∨k-r+w≤2*D:=by clear * - zl; omega
  have sk:r=0∨2≤r∨w≤0∨2≤w∨k≤1:=by clear * - sh rn; omega
  obtain nd|nd:=nd
  ·obtain h1|h1:=lt_or_ge rh 0
   ·linarith only[eu,rn,re,h1]
   ·obtain zd|zd:=zd
    ·obtain t4|t4:=t4
     ·obtain h4|h4:=lt_or_ge e 1
      ·linarith only[ii,bn,rn,so,A,g0,nd,zd,t4,h4]
      ·obtain h5|h5:=lt_or_ge th 0
       ·linarith only[ii,bn,eu,ki,re,t2,A,g0,nd,h1,zd,h5]
       ·obtain h6|h6:=lt_or_ge D 1
        ·obtain h7|h7:=lt_or_ge k 1
         ·linarith only[bn,vn,so,re,t2,nd,h1,h4,h5,h7]
         ·obtain h8|h8:=lt_or_ge th 1
          ·linarith only[ii,bn,eu,re,t2,A,g0,nd,h1,t4,h7,h8]
          ·linarith only[ii,bn,eu,re,t2,A,g0,wi,nd,h1,t4,h8]
        ·linarith only[ii,bn,eu,so,re,t2,A,g0,nd,h1,h5,h6]
     ·obtain h4|h4:=lt_or_ge e 1
      ·linarith only[ii,bn,rn,A,g0,wi,nd,zd,h4]
      ·obtain h5|h5:=lt_or_ge th 0
       ·linarith only[ii,bn,eu,ki,re,t2,A,g0,nd,h1,zd,h5]
       ·obtain h6|h6:=lt_or_ge zh 0
        ·linarith only[t2,t4,h5,h6]
        ·obtain sk|sk|sk|sk|sk:=sk
         ·linarith only[re,h1,h4,sk]
         ·obtain h8|h8:=lt_or_ge rh 1
          ·linarith only[eu,re,sk,h8]
          ·linarith only[ii,bn,eu,re,A,g0,wi,nd,zd,h8]
         ·linarith only[ii,bn,re,A,g0,nd,h1,zd,h4,sk]
         ·obtain h8|h8:=lt_or_ge rh 1
          ·linarith only[vn,eu,re,wi,nd,sk,h8]
          ·linarith only[ii,bn,eu,re,A,g0,wi,nd,zd,h8]
         ·linarith only[vn,wi,nd,t4,h6,sk]
    ·obtain zw|zw:=zw
     ·obtain t4|t4:=t4
      ·obtain h5|h5:=lt_or_ge e 1
       ·linarith only[ii,bn,rn,so,A,g0,zd,zw,t4,h5]
       ·obtain h6|h6:=lt_or_ge th 0
        ·linarith only[bn,eu,ki,so,t2,A,g0,nd,zw,t4,h6]
        ·obtain h7|h7:=lt_or_ge D 1
         ·obtain h8|h8:=lt_or_ge k 1
          ·linarith only[bn,vn,so,re,t2,nd,h1,h5,h6,h8]
          ·linarith only[ii,bn,eu,A,g0,nd,zd,zw,h8]
         ·linarith only[ii,bn,eu,so,re,t2,A,g0,nd,h1,h6,h7]
      ·obtain h5|h5:=lt_or_ge e 1
       ·linarith only[bn,ki,so,A,g0,nd,zd,zw,h5]
       ·obtain h6|h6:=lt_or_ge th 0
        ·obtain h7|h7:=lt_or_ge rh 1
         ·linarith only[vn,eu,ki,re,t2,nd,zw,h6,h7]
         ·obtain h8|h8:=lt_or_ge th (-1:ℤ)
          ·linarith only[bn,eu,ki,so,dlo,t2,A,g0,nd,zw,h8]
          ·obtain h9|h9:=lt_or_ge D 0
           ·obtain h10|h10:=lt_or_ge k 1
            ·linarith only[bn,vn,so,re,t2,nd,h5,h7,h8,h10]
            ·linarith only[ii,bn,eu,A,g0,nd,zd,zw,h10]
           ·linarith only[ii,bn,eu,so,re,t2,A,g0,nd,h7,h8,h9]
        ·obtain h7|h7:=lt_or_ge zh 0
         ·linarith only[t2,t4,h6,h7]
         ·linarith only[ii,bn,eu,re,A,g0,wi,nd,h1,zd,t4,h7]
     ·obtain t4|t4:=t4
      ·obtain h5|h5:=lt_or_ge e 1
       ·linarith only[ii,bn,so,A,g0,nd,zd,zw,h5]
       ·obtain h6|h6:=lt_or_ge th 0
        ·linarith only[ii,bn,eu,so,t2,A,g0,nd,zw,t4,h6]
        ·obtain h7|h7:=lt_or_ge D 1
         ·obtain h8|h8:=lt_or_ge k 1
          ·linarith only[bn,vn,so,re,t2,nd,h1,h5,h6,h8]
          ·linarith only[ii,bn,eu,re,A,g0,nd,h1,zd,t4,h8]
         ·linarith only[ii,bn,eu,so,re,t2,A,g0,nd,h1,h6,h7]
      ·obtain h5|h5:=lt_or_ge e 1
       ·linarith only[ii,bn,so,A,g0,nd,zd,zw,h5]
       ·obtain h6|h6:=lt_or_ge th 0
        ·obtain h7|h7:=lt_or_ge rh 1
         ·linarith only[eu,re,t2,zw,h6,h7]
         ·obtain h8|h8:=lt_or_ge th (-1:ℤ)
          ·linarith only[ii,bn,eu,so,dlo,t2,A,g0,nd,zw,h8]
          ·obtain h9|h9:=lt_or_ge D 0
           ·obtain h10|h10:=lt_or_ge k 1
            ·linarith only[bn,vn,so,re,t2,nd,h5,h7,h8,h10]
            ·linarith only[ii,bn,eu,dlo,re,A,g0,nd,zd,h7,h10]
           ·linarith only[ii,bn,eu,so,re,t2,A,g0,nd,h7,h8,h9]
        ·obtain h7|h7:=lt_or_ge zh 0
         ·linarith only[t2,t4,h6,h7]
         ·linarith only[ii,bn,eu,re,A,g0,wi,nd,h1,zd,t4,h7]
  ·obtain zd|zd:=zd
   ·obtain t4|t4:=t4
    ·obtain zv|zv:=zv
     ·linarith only[ii,bn,rn,so,A,g0,nd,zd,t4,zv]
     ·linarith only[ii,bn,iv,so,A,g0,nd,zd,t4,zv]
    ·obtain zv|zv:=zv
     ·linarith only[ii,bn,rn,A,g0,wi,nd,zd,zv]
     ·linarith only[ii,bn,iv,A,g0,nd,zd,zv]
   ·obtain t4|t4:=t4
    ·obtain zw|zw:=zw
     ·linarith only[ii,bn,rn,so,A,g0,nd,zd,t4,zw]
     ·obtain zv|zv:=zv
      ·linarith only[ii,bn,so,A,g0,nd,zd,zw,zv]
      ·linarith only[ii,bn,iv,so,A,g0,nd,t4,zw,zv]
    ·obtain zw|zw:=zw
     ·obtain zv|zv:=zv
      ·linarith only[bn,ki,so,A,g0,nd,zd,zw,zv]
      ·linarith only[bn,ki,so,dlo,A,g0,nd,zd,zw,zv]
     ·obtain zv|zv:=zv
      ·linarith only[ii,bn,so,A,g0,nd,zd,zw,zv]
      ·obtain zk|zk|zk:=zk
       ·linarith only[ii,bn,so,dlo,A,g0,nd,zw,zv,zk]
       ·linarith only[ii,bn,so,dlo,A,g0,nd,zd,zv,zk]
       ·linarith only[ii,bn,iv,so,A,g0,nd,zd,zk]
 have gp:16≤g:=by clear * - ge gd; omega
 have ve:v≤e:=by clear * - ve iv ii en; omega
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·have rv:v=0∨2≤r:=by clear * - vr vn iv ii; omega
  obtain h0|h0:=lt_or_ge rh 0
  ·linarith only[eu,rn,re,h0]
  ·obtain h1|h1:=lt_or_ge e 1
   ·linarith only[ii,bn,rn,so,A,gp,ve,kn,lg,h1]
   ·obtain h2|h2:=lt_or_ge D 8
    ·obtain h3|h3:=lt_or_ge k 0
     ·linarith only[bn,vn,iv,so,re,kn,h0,h1,h3]
     ·obtain rv|rv:=rv
      ·obtain h5|h5:=lt_or_ge i 1
       ·obtain h6|h6:=lt_or_ge rh 1
        ·linarith only[eu,re,gp,lg,h2,h5,h6]
        ·obtain h7|h7:=lt_or_ge D 7
         ·linarith only[ii,bn,eu,so,A,gp,kn,lg,rv,h7]
         ·obtain h8|h8:=lt_or_ge gh 2
          ·linarith only[ii,bn,eu,so,re,gt,A,kn,rv,h6,h7,h8]
          ·linarith only[ii,bn,eu,so,gt,A,kn,lg,h2,rv,h8]
       ·linarith only[bn,eu,so,A,gp,lg,h3,rv,h5]
      ·obtain h5|h5:=lt_or_ge i 1
       ·obtain h6|h6:=lt_or_ge rh 1
        ·linarith only[eu,re,rv,h6]
        ·obtain h7|h7:=lt_or_ge D 7
         ·obtain h8|h8:=lt_or_ge v 1
          ·linarith only[ii,bn,eu,so,A,gp,kn,lg,h7,h8]
          ·obtain h9|h9:=lt_or_ge rh 2
           ·linarith only[eu,re,gp,lg,h5,h7,h9]
           ·obtain h10|h10:=lt_or_ge D 6
            ·obtain h11|h11:=lt_or_ge rh 3
             ·linarith only[eu,re,gp,lg,h5,h10,h11]
             ·obtain h12|h12:=lt_or_ge D 5
              ·obtain h13|h13:=lt_or_ge rh 4
               ·linarith only[eu,re,gp,lg,h5,h12,h13]
               ·linarith only[ii,bn,iv,eu,so,re,A,gp,kn,lg,h13]
              ·obtain h13|h13:=lt_or_ge gh 2
               ·linarith only[ii,bn,eu,so,re,gt,A,ve,kn,h11,h12,h13]
               ·linarith only[ii,bn,eu,so,gt,A,ve,kn,lg,h10,h13]
            ·obtain h11|h11:=lt_or_ge gh 2
             ·linarith only[ii,bn,eu,so,re,gt,A,ve,kn,h9,h10,h11]
             ·linarith only[ii,bn,eu,so,gt,A,ve,kn,lg,h7,h11]
         ·obtain h8|h8:=lt_or_ge gh 2
          ·obtain h9|h9:=lt_or_ge v 1
           ·linarith only[ii,bn,eu,so,re,gt,A,kn,h6,h7,h8,h9]
           ·obtain h10|h10:=lt_or_ge k 3
            ·linarith only[bn,so,re,kn,h1,h5,h6,h9,h10]
            ·linarith only[ii,bn,iv,eu,re,gt,A,kn,h6,h7,h8,h10]
          ·linarith only[ii,bn,eu,so,gt,A,ve,kn,lg,h2,h8]
       ·linarith only[bn,iv,eu,so,A,gp,lg,h3,h5]
    ·obtain h3|h3:=lt_or_ge gh 2
     ·obtain rv|rv:=rv
      ·linarith only[ii,bn,eu,so,re,gt,A,kn,h0,h2,h3,rv]
      ·linarith only[ii,bn,iv,eu,so,gt,A,kn,h2,h3,rv]
     ·obtain rv|rv:=rv
      ·linarith only[ii,bn,eu,so,re,gt,A,kn,lg,h0,h3,rv]
      ·obtain h5|h5:=lt_or_ge i 1
       ·obtain h6|h6:=lt_or_ge v 1
        ·linarith only[ii,bn,eu,so,gt,A,kn,lg,h3,rv,h6]
        ·obtain h7|h7:=lt_or_ge rh 1
         ·linarith only[eu,re,rv,h7]
         ·linarith only[ii,bn,eu,so,re,gt,A,ve,kn,lg,h3,h7]
       ·linarith only[bn,iv,eu,so,gt,A,kn,lg,h3,rv,h5]
 ·have va:v=0∨a=1:=by clear * - va vn iv ii; omega
  obtain t4|t4:=t4
  ·linarith only[ii,bn,eu,so,an,A,gp,wm,wv,wp,t4]
  ·obtain h1|h1:=lt_or_ge rh 5
   ·linarith only[vn,iv,eu,an,re,gp,wm,wv,h1]
   ·obtain h2|h2:=lt_or_ge i 1
    ·obtain h3|h3:=lt_or_ge e 1
     ·linarith only[ii,bn,vn,so,an,dlo,A,gp,wm,wv,h3]
     ·obtain h4|h4:=lt_or_ge th 11
      ·obtain h5|h5:=lt_or_ge rh 6
       ·linarith only[bn,vn,eu,so,an,re,t2,gp,wm,h2,h4,h5]
       ·obtain va|va:=va
        ·obtain h7|h7:=lt_or_ge th 10
         ·linarith only[ii,bn,eu,so,an,dlo,re,t2,A,wm,h5,va,h7]
         ·obtain h8|h8:=lt_or_ge zh 5
          ·linarith only[t2,t4,h7,h8]
          ·linarith only[t2,t4,h4,h8]
        ·linarith only[ii,bn,iv,eu,so,dlo,re,t2,A,wm,h4,h5,va]
      ·obtain va|va:=va
       ·obtain h6|h6:=lt_or_ge gh 2
        ·obtain h7|h7:=lt_or_ge D 0
         ·obtain h8|h8:=lt_or_ge k 12
          ·linarith only[re,gt,t2,wp,h1,h2,h3,h4,h6,h8]
          ·linarith only[ii,bn,eu,dlo,re,gt,A,wp,h1,va,h6,h8]
         ·linarith only[ii,bn,eu,so,an,t2,A,wm,wv,wp,h4,h7]
        ·linarith only[ii,bn,eu,so,an,dlo,gt,A,wm,wv,wp,h6]
       ·obtain h6|h6:=lt_or_ge v 1
        ·obtain h7|h7:=lt_or_ge rh 6
         ·linarith only[eu,re,gp,wm,wp,h2,va,h7]
         ·obtain h8|h8:=lt_or_ge th 13
          ·linarith only[ii,bn,eu,so,dlo,re,t2,A,wm,va,h6,h7,h8]
          ·linarith only[ii,bn,eu,so,dlo,t2,A,wm,wp,va,h6,h8]
        ·obtain h7|h7:=lt_or_ge rh 6
         ·linarith only[eu,re,gp,wm,wv,h2,va,h6,h7]
         ·obtain h8|h8:=lt_or_ge gh 2
          ·linarith only[ii,bn,eu,dlo,re,gt,t2,A,ve,wm,h4,va,h7,h8]
          ·linarith only[ii,bn,eu,so,dlo,gt,A,wm,wv,va,h6,h8]
    ·obtain h3|h3:=lt_or_ge th 10
     ·linarith only[bn,iv,eu,so,an,dlo,t2,A,gp,wm,h2,h3]
     ·obtain h4|h4:=lt_or_ge e 1
      ·linarith only[bn,vn,so,an,dlo,A,gp,wm,wv,h2,h4]
      ·obtain h5|h5:=lt_or_ge zh 5
       ·linarith only[t2,t4,h3,h5]
       ·obtain h6|h6:=lt_or_ge gh 2
        ·linarith only[bn,eu,so,dlo,re,gt,A,wv,t4,h1,h2,h5,h6]
        ·linarith only[bn,eu,so,an,dlo,gt,A,wm,wv,wp,h2,h6]

def T75L664 : ueU := ⟨4245,6441,-3179,-130,-6426,10005,2,6429,0⟩
theorem T75gL664 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=1) : T75L664.Good75 1094 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor bonus
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:2∣(2:ℤ)^l:=show (2:ℤ)^1∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣2) pd
 have gd:16∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=2:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L664,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have O:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have B:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have s:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have U:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have P:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have V:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have K:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have Q:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have L:2 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 2:=by clear * - lh ii iv vn eu en;omega
  have S:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have F:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w:=by clear * - stp ii iv vn eu en;omega
  have G:g ≤ 0 ∧ 0 ≤ g:=by clear * - g0 ii iv vn eu en;omega
  have N:w ≤ r+i:=by clear * - wi ii iv vn eu en;omega
  have T:0 ≤ w ∨ -w ≤ k:=by clear * - zero ii iv vn eu en;omega
  have f:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0:=by clear * - z3 ii iv vn eu en;omega
  have E:i+v ≤ 0 ∨ e ≤ 0:=by clear * - nd ii iv vn eu en;omega
  have M:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w ∨ k ≤ 1:=by clear * - sh ii iv vn eu en;omega
  have C:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D):=by clear * - zl ii iv vn eu en;omega
  have A:k ≤ 1 ∨ 1 ≤ r ∨ w ≤ -1 ∨ 1 ≤ w ∨ 1 ≤ i ∨ 1 ≤ v ∨ 4 ≤ cash:=by clear * - bonus rn g0 ii iv vn eu en;omega
  have W:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-2 ≤ 2*2*((k-r+w-2)/4) ∧ 2*2*((k-r+w-2)/4) ≤ k-r+w-2:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have H:1+(4245)*k+(6441)*r+(-3179)*e+(-130)*w+(-6426)*g+(10005)*i+(2)*v+(6429)*((2:ℤ)^l*D)+(1094)*cash ≤ 0:=by clear * - hn g0;omega
  obtain T|T:=T
  ·obtain W|W:=W
   ·obtain E|E:=E
    ·obtain c|c:=lt_or_ge ((r-e)/2) 0
     ·linarith only[c,S,U,P]
     ·linarith only[H,c,O,B,S,G,N,W,P,V,K]
    ·linarith only[H,O,B,G,N,E,W,P,V,K]
   ·obtain E|E:=E
    ·obtain C|C:=C
     ·obtain m|m:=lt_or_ge ((r-e)/2) 0
      ·linarith only[m,S,U,P]
      ·obtain F|F|F:=F
       ·linarith only[H,B,L,F,G,T,E,C,U,V,K]
       ·obtain A|A|A|A|A|A|A:=A
        ·linarith only[B,L,F,N,E,A]
        ·obtain M|M|M|M|M:=M
         ·linarith only[M,A]
         ·linarith only[H,O,B,Q,L,G,N,M,C,U,K]
         ·linarith only[H,O,B,Q,L,G,M,C,A,U,K]
         ·linarith only[H,B,Q,L,G,N,E,M,C,U,K]
         ·linarith only[B,L,F,N,E,M]
        ·linarith only[T,A]
        ·obtain M|M|M|M|M:=M
         ·linarith only[B,N,E,M,A]
         ·linarith only[H,O,B,Q,L,G,N,M,C,U,K]
         ·linarith only[M,A]
         ·linarith only[H,B,Q,L,G,N,E,M,C,U,K]
         ·linarith only[B,L,F,N,E,M]
        ·linarith only[B,E,A]
        ·linarith only[O,E,A]
        ·linarith only[H,m,O,B,Q,L,S,G,N,T,C,A]
       ·linarith only[H,m,O,B,S,F,G,N,T,C,K]
     ·obtain m|m:=lt_or_ge ((r-e)/2) 0
      ·linarith only[m,S,U,P]
      ·obtain F|F|F:=F
       ·obtain o|o:=lt_or_ge ((r-e)/2) 1
        ·linarith only[o,B,L,S,F,T,E,U,V]
        ·linarith only[H,o,O,B,Q,L,S,G,T,C,V,K]
       ·linarith only[H,m,O,B,L,S,F,G,N,C,P,K]
       ·linarith only[H,m,O,B,S,F,G,T,C,V,K]
    ·obtain C|C:=C
     ·obtain F|F|F:=F
      ·linarith only[H,B,L,F,G,T,E,C,P,V,K]
      ·obtain A|A|A|A|A|A|A:=A
       ·linarith only[H,B,L,F,G,N,E,C,A,P,K]
       ·linarith only[H,O,B,Q,L,G,N,E,C,A,K]
       ·linarith only[T,A]
       ·linarith only[H,B,Q,L,G,N,E,C,A,P,K]
       ·linarith only[H,B,Q,L,G,N,E,C,A,P,K]
       ·obtain f|f:=f
        ·linarith only[f,A]
        ·linarith only[H,O,Q,L,G,f,E,C,A,K]
       ·linarith only[H,O,B,Q,L,G,N,E,C,A,P]
      ·linarith only[H,O,B,F,G,N,E,C,P,K]
     ·obtain F|F|F:=F
      ·obtain q|q:=lt_or_ge ((r-e)/2) 1
       ·linarith only[q,B,L,S,F,s,T,E,V]
       ·linarith only[H,q,B,Q,L,S,G,T,E,C,V,K]
      ·linarith only[H,O,B,L,F,G,N,E,C,P,K]
      ·linarith only[H,B,F,G,T,E,C,P,V,K]
  ·obtain C|C:=C
   ·obtain E|E:=E
    ·obtain c|c:=lt_or_ge ((r-e)/2) 0
     ·linarith only[c,S,U,P]
     ·obtain W|W:=W
      ·linarith only[H,c,O,B,S,G,N,C,W,P,K]
      ·obtain F|F|F:=F
       ·linarith only[H,O,B,L,F,G,T,C,U,V,K]
       ·obtain A|A|A|A|A|A|A:=A
        ·linarith only[B,L,F,N,E,A]
        ·obtain M|M|M|M|M:=M
         ·linarith only[M,A]
         ·linarith only[H,O,B,Q,L,G,N,M,C,U,K]
         ·linarith only[H,O,B,Q,L,G,M,C,A,U,K]
         ·linarith only[H,B,Q,L,G,N,E,M,C,U,K]
         ·linarith only[B,L,F,N,E,M]
        ·linarith only[H,c,O,B,Q,L,S,G,C,A,P,K]
        ·obtain M|M|M|M|M:=M
         ·linarith only[B,N,E,M,A]
         ·linarith only[H,O,B,Q,L,G,N,M,C,U,K]
         ·linarith only[M,A]
         ·linarith only[H,B,Q,L,G,N,E,M,C,U,K]
         ·linarith only[B,L,F,N,E,M]
        ·linarith only[B,E,A]
        ·linarith only[O,E,A]
        ·linarith only[H,c,O,B,Q,L,S,G,N,C,A,P]
       ·linarith only[H,c,O,B,S,F,G,N,C,P,K]
    ·obtain W|W:=W
     ·linarith only[H,O,B,G,N,E,W,P,V,K]
     ·obtain F|F|F:=F
      ·linarith only[H,O,B,L,F,G,T,E,C,V,K]
      ·obtain A|A|A|A|A|A|A:=A
       ·linarith only[H,B,L,F,G,N,E,C,A,P,K]
       ·linarith only[H,O,B,Q,L,G,N,E,C,A,K]
       ·linarith only[H,O,B,Q,L,G,E,C,A,P,K]
       ·linarith only[H,B,Q,L,G,N,E,C,A,P,K]
       ·linarith only[H,B,Q,L,G,N,E,C,A,P,K]
       ·obtain f|f:=f
        ·linarith only[f,A]
        ·linarith only[H,O,Q,L,G,f,E,C,A,K]
       ·linarith only[H,O,B,Q,L,G,N,E,C,A,P]
      ·linarith only[H,O,B,F,G,N,E,C,P,K]
   ·obtain E|E:=E
    ·obtain c|c:=lt_or_ge ((r-e)/2) 0
     ·linarith only[c,S,U,P]
     ·obtain W|W:=W
      ·linarith only[H,c,O,B,S,G,T,C,W,V,K]
      ·obtain F|F|F:=F
       ·obtain o|o:=lt_or_ge ((r-e)/2) 1
        ·linarith only[o,L,S,F,T,U]
        ·linarith only[H,o,O,B,Q,L,S,G,T,C,V,K]
       ·linarith only[H,c,O,B,L,S,F,G,N,C,P,K]
       ·linarith only[H,c,O,B,S,F,G,T,C,V,K]
    ·linarith only[H,O,B,G,N,T,E,C,V,K]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have C:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have E:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have N:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have F:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have G:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have H:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have K:2 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 2:=by clear * - lh ii iv vn eu en;omega
  have L:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have O:g ≤ r:=by clear * - gr ii iv vn eu en;omega
  have A:5*g ≤ 4*r ∨ 2*g ≤ w+r:=by clear * - fd ii iv vn eu en;omega
  by_contra! hn
  have M:1+(4245)*k+(6441)*r+(-3179)*e+(-130)*w+(-6426)*g+(10005)*i+(2)*v+(6429)*((2:ℤ)^l*D)+(1094)*cash ≤ 0:=by clear * - hn;omega
  obtain A|A:=A
  ·linarith only[M,B,C,H,K,L,A,E,N,F,G]
  ·linarith only[M,B,C,H,K,L,O,A,E,F,G]
 ·have V:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have B:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have W:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have G:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have c:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have f:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have C:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have H:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have K:2 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 2:=by clear * - lh ii iv vn eu en;omega
  have L:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have M:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have N:k ≤ r-w ∧ r-w ≤ k:=by clear * - kn ii iv vn eu en;omega
  have A:g-((2:ℤ)^l*D) ≤ r+i:=by clear * - lg ii iv vn eu en;omega
  have O:g-((2:ℤ)^l*D) ≤ 2*((g-(2:ℤ)^l*D)/2) ∧ 2*((g-(2:ℤ)^l*D)/2) ≤ g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have P:1+(4245)*k+(6441)*r+(-3179)*e+(-130)*w+(-6426)*g+(10005)*i+(2)*v+(6429)*((2:ℤ)^l*D)+(1094)*cash ≤ 0:=by clear * - hn;omega
  obtain Q|Q:=lt_or_ge ((r-e)/2) 0
  ·linarith only[Q,L,G,c]
  ·obtain E|E:=lt_or_ge ((g-(2:ℤ)^l*D)/2) 1
   ·linarith only[P,Q,E,V,B,K,L,M,A,O,f,C,H]
   ·obtain S|S:=lt_or_ge k 0
    ·linarith only[E,S,B,W,N,A,O,C]
    ·obtain F|F:=lt_or_ge i 1
     ·obtain U|U:=lt_or_ge e 1
      ·linarith only[P,E,F,U,B,K,M,N,A,O,C,H]
      ·obtain T|T:=lt_or_ge ((r-e)/2) 1
       ·linarith only[E,F,T,L,A,O,G]
       ·linarith only[P,F,T,B,K,L,M,N,A,G,C,H]
     ·linarith only[P,S,F,B,K,M,N,A,G,C,H]
 ·have U:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have E:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have s:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have x:0 ≤ e:=by clear * - en ii iv vn eu en;omega
  have K:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have M:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have N:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have F:0 ≤ a:=by clear * - an ii iv vn eu en;omega
  have S:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have G:2 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 2:=by clear * - lh ii iv vn eu en;omega
  have L:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have f:k-r+w ≤ 2*((k-r+w)/2) ∧ 2*((k-r+w)/2) ≤ k-r+w:=by clear * - td ii iv vn eu en;omega
  have O:g ≤ 8*2*(g/16) ∧ 8*2*(g/16) ≤ g:=by clear * - gd ii iv vn eu en;omega
  have W:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have H:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w:=by clear * - wm ii iv vn eu en;omega
  have q:w ≤ 2*r+i-4*v:=by clear * - wv ii iv vn eu en;omega
  have V:5*w ≤ 4*g+4*r-2*e+5*i+2:=by clear * - wp ii iv vn eu en;omega
  have P:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-2 ≤ 2*2*((k-r+w-2)/4) ∧ 2*2*((k-r+w-2)/4) ≤ k-r+w-2:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have Q:1+(4245)*k+(6441)*r+(-3179)*e+(-130)*w+(-6426)*g+(10005)*i+(2)*v+(6429)*((2:ℤ)^l*D)+(1094)*cash ≤ 0:=by clear * - hn;omega
  obtain P|P:=P
  ·linarith only[Q,U,E,F,G,W,H,V,P,K,M,N]
  ·obtain c|c:=lt_or_ge ((k-r+w)/2) 11
   ·obtain A|A:=lt_or_ge ((k-r+w-2)/4) 5
    ·obtain B|B:=lt_or_ge e 1
     ·linarith only[Q,A,B,U,E,F,S,G,W,H,P,M,N]
     ·obtain C|C:=lt_or_ge ((r-e)/2) 6
      ·linarith only[A,C,E,F,G,L,W,s,H,P,K,M]
      ·linarith only[Q,A,C,U,E,F,S,G,L,H,P,K,M,N]
    ·linarith only[c,A,f,P]
   ·obtain A|A:=lt_or_ge i 1
    ·obtain B|B:=lt_or_ge ((r-e)/2) 6
     ·obtain C|C:=lt_or_ge e 1
      ·linarith only[A,B,C,E,F,G,L,W,H,q]
      ·obtain m|m:=lt_or_ge ((r-e)/2) 5
       ·linarith only[A,m,F,G,L,W,H,V,K]
       ·obtain o|o:=lt_or_ge k 12
        ·obtain T|T:=lt_or_ge (g/16) 2
         ·linarith only[c,A,C,m,o,T,L,f,O,V]
         ·linarith only[A,B,o,T,E,F,L,O,H,K,M]
        ·obtain T|T:=lt_or_ge (g/16) 2
         ·linarith only[Q,C,m,o,T,U,E,S,G,L,O,V,N]
         ·linarith only[A,B,T,F,L,O,H,V,K]
     ·obtain C|C:=lt_or_ge (g/16) 2
      ·linarith only[Q,c,B,C,U,E,S,G,L,f,O,x,M,N]
      ·linarith only[Q,C,U,E,F,S,G,O,H,V,K,M,N]
    ·obtain B|B:=lt_or_ge (g/16) 2
     ·linarith only[Q,c,A,B,E,F,S,G,f,O,H,q,K,N]
     ·linarith only[Q,A,B,E,F,S,G,O,H,q,K,M,N]

set_option maxHeartbeats 14000000
def T75Q76 : ueU := ⟨21,104,-99,20,-99,102,-99,100,100⟩
theorem T75gQ76 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=7) : T75Q76.Good75 11 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor _bonus
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:128∣(2:ℤ)^l:=show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣128) pd
 have gd:1024∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=128:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75Q76,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have N:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have m:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have Q:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have S:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have K:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have f:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have L:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have V:8*k-4*w-34-31*i ≤ cash:=by clear * - floor ii iv vn eu en;omega
  have F:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have O:128 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 128:=by clear * - lh ii iv vn eu en;omega
  have T:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have A:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w:=by clear * - stp ii iv vn eu en;omega
  have C:g ≤ 0 ∧ 0 ≤ g:=by clear * - g0 ii iv vn eu en;omega
  have W:w ≤ r+i:=by clear * - wi ii iv vn eu en;omega
  have H:0 ≤ w ∨ -w ≤ k:=by clear * - zero ii iv vn eu en;omega
  have M:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0:=by clear * - z3 ii iv vn eu en;omega
  have B:i+v ≤ 0 ∨ e ≤ 0:=by clear * - nd ii iv vn eu en;omega
  have G:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D):=by clear * - zl ii iv vn eu en;omega
  have U:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-128 ≤ 2*128*((k-r+w-128)/256) ∧ 2*128*((k-r+w-128)/256) ≤ k-r+w-128:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have E:1+(21)*k+(104)*r+(-99)*e+(20)*w+(-99)*g+(102)*i+(-99)*v+(100)*((2:ℤ)^l*D)+(100)*0+(11)*cash ≤ 0:=by clear * - hn g0;omega
  obtain U|U:=U
  ·obtain H|H:=H
   ·obtain B|B:=B
    ·obtain P|P:=lt_or_ge ((r-e)/2) 0
     ·linarith only[P,T,S,K]
     ·linarith only[E,P,N,T,C,W,H,B,U,L,F]
    ·obtain A|A|A:=A
     ·linarith only[E,O,A,C,Q,H,B,U,f,L,F]
     ·linarith only[E,O,A,C,Q,W,B,U,K,V,F]
     ·linarith only[E,N,A,C,H,B,U,K,L,F]
   ·obtain B|B:=B
    ·obtain P|P:=lt_or_ge ((r-e)/2) 0
     ·linarith only[P,T,S,K]
     ·linarith only[E,P,N,T,C,H,B,U,K,L,F]
    ·obtain M|M:=M
     ·linarith only[E,N,C,H,M,B,U,K,L,F]
     ·linarith only[E,N,C,Q,H,M,B,U,L,F]
  ·obtain G|G:=G
   ·obtain B|B:=B
    ·obtain P|P:=lt_or_ge ((r-e)/2) 0
     ·linarith only[P,T,S,K]
     ·obtain A|A|A:=A
      ·linarith only[E,O,A,C,B,G,S,K,f,V,F]
      ·linarith only[E,P,m,O,T,A,C,W,B,G,S,V]
      ·linarith only[E,P,N,T,A,C,B,G,K,L,F]
    ·obtain A|A|A:=A
     ·linarith only[E,O,A,C,Q,B,G,K,f,V,F]
     ·linarith only[E,m,O,A,C,Q,W,B,G,K,V]
     ·obtain M|M:=M
      ·linarith only[E,N,A,C,W,M,B,G,K,F]
      ·linarith only[E,N,A,C,Q,M,B,G,L,F]
   ·obtain H|H:=H
    ·obtain B|B:=B
     ·obtain c|c:=lt_or_ge ((r-e)/2) 0
      ·linarith only[c,T,S,K]
      ·obtain A|A|A:=A
       ·linarith only[E,O,A,C,H,B,G,S,f,L,F]
       ·linarith only[E,O,A,C,W,B,G,S,K,V,F]
       ·linarith only[E,c,N,T,A,C,H,B,G,L,F]
     ·obtain A|A|A:=A
      ·linarith only[E,O,A,C,Q,H,B,G,f,L,F]
      ·linarith only[E,O,A,C,Q,W,B,G,K,V,F]
      ·linarith only[E,A,C,H,B,G,K,f,L,F]
    ·obtain B|B:=B
     ·obtain c|c:=lt_or_ge ((r-e)/2) 0
      ·linarith only[c,T,S,K]
      ·obtain A|A|A:=A
       ·linarith only[E,N,O,A,C,H,B,G,S,L,F]
       ·linarith only[E,O,A,C,W,B,G,S,K,V,F]
       ·linarith only[E,c,N,T,A,C,H,B,G,L,F]
     ·obtain M|M:=M
      ·linarith only[E,N,C,H,M,B,G,K,L,F]
      ·obtain A|A|A:=A
       ·linarith only[E,N,O,A,C,Q,H,B,G,L,F]
       ·linarith only[E,O,A,C,Q,W,M,B,G,V,F]
       ·linarith only[E,N,A,C,Q,M,B,G,L,F]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have S:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have L:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have B:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have M:0 ≤ e:=by clear * - en ii iv vn eu en;omega
  have N:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have O:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have C:8*k-4*w-34-31*i ≤ cash:=by clear * - floor ii iv vn eu en;omega
  have E:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have F:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have G:128 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 128:=by clear * - lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have P:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have Q:g ≤ r:=by clear * - gr ii iv vn eu en;omega
  have A:5*g ≤ 4*r ∨ 2*g ≤ w+r:=by clear * - fd ii iv vn eu en;omega
  by_contra! hn
  have K:1+(21)*k+(104)*r+(-99)*e+(20)*w+(-99)*g+(102)*i+(-99)*v+(100)*((2:ℤ)^l*D)+(100)*e+(11)*cash ≤ 0:=by clear * - hn;omega
  obtain A|A:=A
  ·linarith only[K,L,F,G,H,B,A,M,N,C,E]
  ·linarith only[K,F,G,H,B,P,Q,A,O,C,E]
 ·have O:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have A:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have B:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have C:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have E:8*k-4*w-34-31*i ≤ cash:=by clear * - floor ii iv vn eu en;omega
  have F:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have G:128 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 128:=by clear * - lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have K:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have L:k ≤ r-w ∧ r-w ≤ k:=by clear * - kn ii iv vn eu en;omega
  have M:g-((2:ℤ)^l*D) ≤ r+i:=by clear * - lg ii iv vn eu en;omega
  by_contra! hn
  have N:1+(21)*k+(104)*r+(-99)*e+(20)*w+(-99)*g+(102)*i+(-99)*v+(100)*((2:ℤ)^l*D)+(100)*e+(11)*cash ≤ 0:=by clear * - hn;omega
  linarith only[N,G,H,A,K,L,M,B,C,E,F]
 ·have E:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have S:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have W:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have F:0 ≤ e:=by clear * - en ii iv vn eu en;omega
  have G:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have c:8*k-4*w-34-31*i ≤ cash:=by clear * - floor ii iv vn eu en;omega
  have H:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have K:0 ≤ a:=by clear * - an ii iv vn eu en;omega
  have L:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have A:128 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 128:=by clear * - lh ii iv vn eu en;omega
  have T:k-r+w ≤ 128*((k-r+w)/128) ∧ 128*((k-r+w)/128) ≤ k-r+w:=by clear * - td ii iv vn eu en;omega
  have U:g ≤ 8*128*(g/1024) ∧ 8*128*(g/1024) ≤ g:=by clear * - gd ii iv vn eu en;omega
  have V:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have f:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have M:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w:=by clear * - wm ii iv vn eu en;omega
  have N:w ≤ 2*r+i-4*v:=by clear * - wv ii iv vn eu en;omega
  have O:5*w ≤ 4*g+4*r-2*e+5*i+2:=by clear * - wp ii iv vn eu en;omega
  have B:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-128 ≤ 2*128*((k-r+w-128)/256) ∧ 2*128*((k-r+w-128)/256) ≤ k-r+w-128:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have C:1+(21)*k+(104)*r+(-99)*e+(20)*w+(-99)*g+(102)*i+(-99)*v+(100)*((2:ℤ)^l*D)+(100)*e+(11)*cash ≤ 0:=by clear * - hn;omega
  obtain B|B:=B
  ·linarith only[C,E,K,A,V,f,M,N,O,B,G,H]
  ·obtain P|P:=lt_or_ge ((k-r+w)/128) 11
   ·linarith only[C,P,E,S,K,L,A,T,V,M,F,G,H]
   ·obtain Q|Q:=lt_or_ge (g/1024) 2
    ·linarith only[C,P,Q,S,L,A,T,U,W,N,O,F,c]
    ·linarith only[C,Q,E,K,L,A,U,M,N,O,F,G,H]

def T75R76 : ueU := ⟨762,3469,-4224,761,-3464,10002,-3459,3464,0⟩
theorem T75gR76 {j l:ℕ} (lj:l+3 ≤ j) (hl:4 ≤ l) : T75R76.Good75 652 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor _bonus
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣16) pd
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(16:ℤ) ≤ 2^l:=show (2:ℤ)^4 ≤ 2^l from pow_le_pow_right₀ (by decide) hl
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75R76,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have K:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have o:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have y:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have N:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have S:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have s:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have L:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have V:8*k-4*w-34-31*i ≤ cash:=by clear * - floor ii iv vn eu en;omega
  have G:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have xb:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have M:16 ≤ ((2:ℤ)^l):=by clear * - lh ii iv vn eu en;omega
  have P:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have A:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w:=by clear * - stp ii iv vn eu en;omega
  have O:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ -3*((2:ℤ)^l) ∨ 3*((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ -((2:ℤ)^l) ∧ -((2:ℤ)^l) ≤ k-r+w:=by clear * - mov ii iv vn eu en;omega
  have F:g ≤ 0 ∧ 0 ≤ g:=by clear * - g0 ii iv vn eu en;omega
  have q:w ≤ r+i:=by clear * - wi ii iv vn eu en;omega
  have H:0 ≤ w ∨ -w ≤ k:=by clear * - zero ii iv vn eu en;omega
  have T:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0:=by clear * - z3 ii iv vn eu en;omega
  have x:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k:=by clear * - z3 ii iv vn eu en;omega
  have B:i+v ≤ 0 ∨ e ≤ 0:=by clear * - nd ii iv vn eu en;omega
  have E:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D):=by clear * - zl ii iv vn eu en;omega
  have xc:g-((2:ℤ)^l*D) ≤ 16*((g-(2:ℤ)^l*D)/16) ∧ 16*((g-(2:ℤ)^l*D)/16) ≤ g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  have xa:r-((2:ℤ)^l)-e ≤ 2*((r-(2:ℤ)^l-e)/2) ∧ 2*((r-(2:ℤ)^l-e)/2) ≤ r-((2:ℤ)^l)-e:=by clear * - er hh75 ii iv vn eu en;omega
  by_contra! hn
  have C:1+(762)*k+(3469)*r+(-4224)*e+(761)*w+(-3464)*g+(10002)*i+(-3459)*v+(3464)*((2:ℤ)^l*D)+(652)*cash ≤ 0:=by clear * - hn g0;omega
  obtain H|H:=H
  ·obtain E|E:=E
   ·obtain B|B:=B
    ·obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     ·linarith only[Q,P,N,S]
     ·obtain A|A|A:=A
      ·linarith only[C,K,M,A,F,H,E,N,s,L,G]
      ·linarith only[C,Q,o,M,P,A,F,q,B,E,N,V]
      ·linarith only[C,Q,K,P,A,F,H,B,E,L,G]
    ·obtain A|A|A:=A
     ·linarith only[C,K,M,A,F,H,B,E,s,L,G]
     ·linarith only[C,o,M,A,F,y,q,B,E,S,V]
     ·linarith only[C,K,A,F,H,B,E,S,L,G]
   ·obtain B|B:=B
    ·obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     ·linarith only[Q,P,N,S]
     ·obtain A|A|A:=A
      ·obtain W|W:=lt_or_ge ((r-e)/2) 8
       ·linarith only[W,o,M,P,A,H,B,N,s]
       ·obtain U|U:=lt_or_ge e 1
        ·linarith only[C,U,K,M,A,F,H,E,s,L,G]
        ·obtain O|O|O|O|O:=O
         ·linarith only[C,W,K,M,P,A,O,F,H,N,L,G]
         ·linarith only[C,K,xb,M,O,F,H,N,s,L,G]
         ·linarith only[M,A,O]
         ·linarith only[M,A,O]
         ·obtain f|f:=lt_or_ge k 1
          ·obtain m|m:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
           ·linarith only[C,W,f,m,K,P,H,xc,N,L,G]
           ·obtain c|c:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
            ·linarith only[c,o,A,H,B,xa,N,s]
            ·linarith only[c,U,f,o,O,B,xa,L]
          ·linarith only[C,W,f,K,P,F,H,B,E,N,G]
      ·linarith only[C,M,A,F,q,B,E,N,S,V,G]
      ·linarith only[C,Q,K,P,A,F,H,B,E,L,G]
    ·linarith only[C,K,F,H,B,E,S,s,L,G]
  ·obtain E|E:=E
   ·obtain B|B:=B
    ·obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     ·linarith only[Q,P,N,S]
     ·obtain A|A|A:=A
      ·linarith only[C,K,M,A,F,H,E,N,L,V,G]
      ·linarith only[C,Q,o,M,P,A,F,q,B,E,N,V]
      ·linarith only[C,Q,K,P,A,F,B,E,S,L,G]
    ·obtain A|A|A:=A
     ·linarith only[C,K,M,A,F,H,B,E,L,V,G]
     ·linarith only[C,o,M,A,F,y,q,B,E,S,V]
     ·obtain T|T:=T
      ·linarith only[C,K,A,F,q,T,B,E,S,G]
      ·linarith only[C,K,A,F,y,T,B,E,L,G]
   ·obtain B|B:=B
    ·obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     ·linarith only[Q,P,N,S]
     ·obtain A|A|A:=A
      ·obtain W|W:=lt_or_ge e 1
       ·linarith only[C,W,K,M,A,F,H,B,E,L,G]
       ·obtain U|U:=lt_or_ge ((r-e)/2) 8
        ·linarith only[U,M,P,A,H,N]
        ·obtain O|O|O|O|O:=O
         ·linarith only[C,U,K,P,O,F,H,B,N,L,G]
         ·linarith only[C,K,xb,M,O,F,H,N,L,V,G]
         ·linarith only[M,A,O]
         ·linarith only[M,A,O]
         ·obtain f|f:=lt_or_ge k 1
          ·obtain m|m:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
           ·linarith only[C,U,f,m,K,P,H,xc,N,L,G]
           ·obtain c|c:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
            ·linarith only[c,A,H,xa,N]
            ·linarith only[c,W,f,o,O,B,xa,L]
          ·obtain m|m:=lt_or_ge w 0
           ·obtain c|c:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
            ·linarith only[C,c,U,K,P,H,B,xc,N,L,G]
            ·obtain xd|xd:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
             ·linarith only[xd,A,H,xa,N]
             ·linarith only[C,xd,W,U,m,K,xb,P,O,F,B,xa,G]
           ·linarith only[C,U,f,m,K,P,F,B,E,N,G]
      ·linarith only[C,M,A,F,q,B,E,N,S,V,G]
      ·linarith only[C,Q,K,P,A,F,H,B,E,L,G]
    ·obtain T|T:=T
     ·linarith only[C,K,F,H,T,B,E,S,L,G]
     ·obtain A|A|A:=A
      ·obtain x|x|x:=x
       ·linarith only[C,K,M,A,F,H,x,B,E,L,G]
       ·linarith only[C,K,M,A,F,H,x,B,E,L,G]
       ·linarith only[C,K,M,A,F,y,x,B,E,L,G]
      ·linarith only[C,M,A,F,y,q,T,B,E,V,G]
      ·linarith only[C,K,A,F,y,T,B,E,L,G]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have M:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have N:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have B:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have O:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have C:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have E:8*k-4*w-34-31*i ≤ cash:=by clear * - floor ii iv vn eu en;omega
  have F:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have G:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have H:16 ≤ ((2:ℤ)^l):=by clear * - lh ii iv vn eu en;omega
  have K:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have P:g ≤ r:=by clear * - gr ii iv vn eu en;omega
  have A:5*g ≤ 4*r ∨ 2*g ≤ w+r:=by clear * - fd ii iv vn eu en;omega
  by_contra! hn
  have L:1+(762)*k+(3469)*r+(-4224)*e+(761)*w+(-3464)*g+(10002)*i+(-3459)*v+(3464)*((2:ℤ)^l*D)+(652)*cash ≤ 0:=by clear * - hn;omega
  obtain A|A:=A
  ·linarith only[L,G,H,K,N,A,B,O,C,E,F]
  ·linarith only[L,M,G,H,K,P,A,B,C,E,F]
 ·have K:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have c:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have U:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have O:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have V:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have E:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have F:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have M:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have W:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have A:k ≤ r-w ∧ r-w ≤ k:=by clear * - kn ii iv vn eu en;omega
  have P:g-((2:ℤ)^l*D) ≤ r+i:=by clear * - lg ii iv vn eu en;omega
  have L:v ≤ 0 ∨ 2 ≤ r:=by clear * - vr ii iv vn eu en;omega
  have Q:g-((2:ℤ)^l*D) ≤ 16*((g-(2:ℤ)^l*D)/16) ∧ 16*((g-(2:ℤ)^l*D)/16) ≤ g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have G:1+(762)*k+(3469)*r+(-4224)*e+(761)*w+(-3464)*g+(10002)*i+(-3459)*v+(3464)*((2:ℤ)^l*D)+(652)*cash ≤ 0:=by clear * - hn;omega
  obtain S|S:=lt_or_ge i 1
  ·obtain T|T:=lt_or_ge ((r-e)/2) 0
   ·linarith only[T,M,O,V]
   ·obtain L|L:=L
    ·obtain C|C:=lt_or_ge e 1
     ·linarith only[G,C,K,A,P,L,V,E,F]
     ·obtain H|H:=lt_or_ge k 1
      ·linarith only[S,T,C,H,c,M,A,E]
      ·obtain B|B:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
       ·linarith only[G,T,C,H,B,K,M,A,L,Q,F]
       ·linarith only[G,B,K,A,P,L,Q,O,E,F]
    ·obtain C|C:=lt_or_ge ((r-e)/2) 1
     ·linarith only[C,M,L,O]
     ·obtain H|H:=lt_or_ge v 1
      ·obtain B|B:=lt_or_ge e 1
       ·linarith only[G,H,B,K,A,P,L,E,F]
       ·obtain N|N:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
        ·linarith only[G,C,H,B,N,K,M,A,Q,E,F]
        ·linarith only[G,H,N,K,A,P,Q,O,E,F]
      ·obtain B|B:=lt_or_ge k 3
       ·linarith only[S,C,H,B,M,W,A,E]
       ·obtain N|N:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
        ·linarith only[G,C,B,N,K,M,U,W,A,Q,F]
        ·linarith only[G,N,K,U,A,P,Q,O,E,F]
  ·linarith only[G,S,U,A,P,O,V,E,F]
 ·have step2:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 1*(2:ℤ)^l ∨ 3*(2:ℤ)^l ≤ k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 1 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p ≤ 0 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step4:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 3*(2:ℤ)^l ∨ 5*(2:ℤ)^l ≤ k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 2 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p ≤ 1 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step6:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 5*(2:ℤ)^l ∨ 7*(2:ℤ)^l ≤ k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 3 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p ≤ 2 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step8:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 7*(2:ℤ)^l ∨ 9*(2:ℤ)^l ≤ k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 4 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p ≤ 3 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step10:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 9*(2:ℤ)^l ∨ 11*(2:ℤ)^l ≤ k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 5 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p ≤ 4 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step12:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 11*(2:ℤ)^l ∨ 13*(2:ℤ)^l ≤ k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 6 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p ≤ 5 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step14:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 13*(2:ℤ)^l ∨ 15*(2:ℤ)^l ≤ k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 7 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p ≤ 6 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step16:0 ≤ (2:ℤ)^l*D ∨ k-r+w ≤ 15*(2:ℤ)^l ∨ 17*(2:ℤ)^l ≤ k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 8 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p ≤ 7 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have gap75:g ≤ 8*(2:ℤ)^l ∨ 16*(2:ℤ)^l ≤ g:=by
    rcases le_or_gt g (8*(2:ℤ)^l) with e0|e0
    ·exact Or.inl e0
    right
    have v75:=Int.le_of_dvd (sub_pos.mpr e0) (dvd_sub gg dvd_rfl)
    omega
  have W:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have o:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have q:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have x:0 ≤ e:=by clear * - en ii iv vn eu en;omega
  have E:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have U:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have Q:8*k-4*w-34-31*i ≤ cash:=by clear * - floor ii iv vn eu en;omega
  have S:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have L:0 ≤ a:=by clear * - an ii iv vn eu en;omega
  have F:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have T:16 ≤ ((2:ℤ)^l):=by clear * - lh ii iv vn eu en;omega
  have c:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have O:g ≤ 8*16*(g/128) ∧ 8*16*(g/128) ≤ g:=by clear * - gd ii iv vn eu en;omega
  have f:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have s:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have G:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w:=by clear * - wm ii iv vn eu en;omega
  have M:w ≤ 2*r+i-4*v:=by clear * - wv ii iv vn eu en;omega
  have H:5*w ≤ 4*g+4*r-2*e+5*i+2:=by clear * - wp ii iv vn eu en;omega
  have P:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a:=by clear * - va ii iv vn eu en;omega
  have B:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ 9*((2:ℤ)^l) ∨ 11*((2:ℤ)^l) ≤ k-r+w:=by clear * - step10 ii iv vn eu en;omega
  have A:g ≤ 8*((2:ℤ)^l) ∨ 16*((2:ℤ)^l) ≤ g:=by clear * - gap75 ii iv vn eu en;omega
  by_contra! hn
  have C:1+(762)*k+(3469)*r+(-4224)*e+(761)*w+(-3464)*g+(10002)*i+(-3459)*v+(3464)*((2:ℤ)^l*D)+(652)*cash ≤ 0:=by clear * - hn;omega
  obtain B|B|B:=B
  ·linarith only[C,W,L,T,f,G,M,H,B,E,U,S]
  ·linarith only[C,W,L,F,T,f,q,G,B,E,U,S]
  ·obtain K|K:=lt_or_ge i 1
   ·obtain V|V:=lt_or_ge ((r-e)/2) 43
    ·linarith only[K,V,L,T,c,f,G,H,E]
    ·obtain A|A:=A
     ·obtain P|P:=P
      ·obtain N|N:=lt_or_ge (g/128) 2
       ·linarith only[C,K,V,N,F,c,O,s,H,P,B,A,Q]
       ·linarith only[C,K,N,L,F,O,G,M,H,B,A,E,Q]
      ·obtain N|N:=lt_or_ge (g/128) 2
       ·linarith only[C,K,V,N,F,c,O,s,G,P,x,B,A,Q]
       ·linarith only[C,K,N,F,O,G,M,H,P,B,A,E,Q]
     ·linarith only[C,W,L,F,T,G,M,H,A,E,U,S]
   ·obtain A|A:=A
    ·obtain m|m:=lt_or_ge (g/128) 2
     ·linarith only[C,K,m,o,L,F,O,G,M,B,A,E,S]
     ·linarith only[C,m,o,F,O,q,M,H,B,A,E,Q]
    ·linarith only[C,K,L,F,T,G,M,H,A,E,U,S]

def T75L76 : ueU := ⟨363,520,-263,-26,-514,1002,-999,515,0⟩
theorem T75gL76 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=2) : T75L76.Good75 22 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor bonus
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣4) pd
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=4:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L76,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have K:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have c:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have o:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have U:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have V:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have s:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have W:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have q:8*k-4*w-34-31*i ≤ cash:=by clear * - floor ii iv vn eu en;omega
  have O:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have Q:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have E:4 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 4:=by clear * - lh ii iv vn eu en;omega
  have m:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have C:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w:=by clear * - stp ii iv vn eu en;omega
  have F:g ≤ 0 ∧ 0 ≤ g:=by clear * - g0 ii iv vn eu en;omega
  have M:w ≤ r+i:=by clear * - wi ii iv vn eu en;omega
  have S:0 ≤ w ∨ -w ≤ k:=by clear * - zero ii iv vn eu en;omega
  have P:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0:=by clear * - z3 ii iv vn eu en;omega
  have x:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k:=by clear * - z3 ii iv vn eu en;omega
  have B:i+v ≤ 0 ∨ e ≤ 0:=by clear * - nd ii iv vn eu en;omega
  have A:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w ∨ k ≤ 1:=by clear * - sh ii iv vn eu en;omega
  have H:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D):=by clear * - zl ii iv vn eu en;omega
  have L:k ≤ 1 ∨ 1 ≤ r ∨ w ≤ -1 ∨ 1 ≤ w ∨ 1 ≤ i ∨ 1 ≤ v ∨ 4 ≤ cash:=by clear * - bonus rn g0 ii iv vn eu en;omega
  have N:k ≤ 1 ∨ 1 ≤ r ∨ w ≤ -1 ∨ 1 ≤ w ∨ 1 ≤ i ∨ 1 ≤ v ∨ 20*k-43 ≤ cash:=by clear * - bonus rn g0 ii iv vn eu en;omega
  have T:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-4 ≤ 2*4*((k-r+w-4)/8) ∧ 2*4*((k-r+w-4)/8) ≤ k-r+w-4:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have G:1+(363)*k+(520)*r+(-263)*e+(-26)*w+(-514)*g+(1002)*i+(-999)*v+(515)*((2:ℤ)^l*D)+(22)*cash ≤ 0:=by clear * - hn g0;omega
  obtain H|H:=H
  ·obtain B|B:=B
   ·obtain S|S:=S
    ·obtain f|f:=lt_or_ge ((r-e)/2) 0
     ·linarith only[f,m,U,V]
     ·obtain T|T:=T
      ·linarith only[G,f,K,m,F,S,B,T,V,W,O]
      ·obtain C|C|C:=C
       ·linarith only[G,E,C,F,S,B,H,U,s,W,O]
       ·obtain L|L|L|L|L|L|L:=L
        ·linarith only[c,E,C,M,B,L]
        ·obtain A|A|A|A|A:=A
         ·linarith only[A,L]
         ·linarith only[G,K,Q,E,F,M,B,A,H,U,O]
         ·linarith only[G,K,E,C,F,B,A,H,L,U,q]
         ·linarith only[G,K,Q,E,F,M,B,A,H,U,O]
         ·linarith only[c,E,C,M,B,A]
        ·linarith only[S,L]
        ·obtain A|A|A|A|A:=A
         ·linarith only[c,M,B,A,L]
         ·linarith only[G,K,Q,E,F,M,B,A,H,U,O]
         ·linarith only[A,L]
         ·linarith only[G,K,Q,E,F,M,B,A,H,U,O]
         ·linarith only[c,E,C,M,B,A]
        ·linarith only[c,B,L]
        ·linarith only[K,B,L]
        ·obtain N|N|N|N|N|N|N:=N
         ·linarith only[c,E,C,M,B,N]
         ·obtain A|A|A|A|A:=A
          ·linarith only[A,N]
          ·linarith only[G,K,Q,E,F,M,B,A,H,L,U]
          ·linarith only[G,K,E,C,F,B,A,H,N,U,q]
          ·linarith only[G,K,Q,E,F,M,B,A,H,L,U]
          ·linarith only[c,E,C,M,B,A]
         ·linarith only[S,N]
         ·obtain A|A|A|A|A:=A
          ·linarith only[c,M,B,A,N]
          ·linarith only[G,K,Q,E,F,M,B,A,H,L,U]
          ·linarith only[A,N]
          ·linarith only[G,K,Q,E,F,M,B,A,H,L,U]
          ·linarith only[c,E,C,M,B,A]
         ·linarith only[c,B,N]
         ·linarith only[K,B,N]
         ·linarith only[G,f,K,E,m,C,F,M,B,H,N,V]
       ·linarith only[G,f,K,m,C,F,S,H,V,W,O]
    ·obtain f|f:=lt_or_ge ((r-e)/2) 0
     ·linarith only[f,m,U,V]
     ·obtain T|T:=T
      ·linarith only[G,f,K,m,F,S,B,T,V,W,O]
      ·obtain C|C|C:=C
       ·linarith only[G,K,E,C,F,S,B,H,U,W,O]
       ·obtain L|L|L|L|L|L|L:=L
        ·linarith only[c,E,C,M,B,L]
        ·obtain A|A|A|A|A:=A
         ·linarith only[A,L]
         ·linarith only[G,K,Q,E,F,M,B,A,H,U,O]
         ·linarith only[G,K,E,C,F,B,A,H,L,U,q]
         ·linarith only[G,K,Q,E,F,M,B,A,H,U,O]
         ·linarith only[c,E,C,M,B,A]
        ·linarith only[G,f,K,E,m,C,F,B,H,L,V,q]
        ·obtain A|A|A|A|A:=A
         ·linarith only[c,M,B,A,L]
         ·linarith only[G,K,Q,E,F,M,B,A,H,U,O]
         ·linarith only[A,L]
         ·linarith only[G,K,Q,E,F,M,B,A,H,U,O]
         ·linarith only[c,E,C,M,B,A]
        ·linarith only[c,B,L]
        ·linarith only[K,B,L]
        ·obtain N|N|N|N|N|N|N:=N
         ·linarith only[c,E,C,M,B,N]
         ·obtain A|A|A|A|A:=A
          ·linarith only[A,N]
          ·linarith only[G,K,Q,E,F,M,B,A,H,L,U]
          ·linarith only[G,K,E,C,F,B,A,H,N,U,q]
          ·linarith only[G,K,Q,E,F,M,B,A,H,L,U]
          ·linarith only[c,E,C,M,B,A]
         ·linarith only[G,f,K,E,m,C,F,B,H,N,V,q]
         ·obtain A|A|A|A|A:=A
          ·linarith only[c,M,B,A,N]
          ·linarith only[G,K,Q,E,F,M,B,A,H,L,U]
          ·linarith only[A,N]
          ·linarith only[G,K,Q,E,F,M,B,A,H,L,U]
          ·linarith only[c,E,C,M,B,A]
         ·linarith only[c,B,N]
         ·linarith only[K,B,N]
         ·linarith only[G,f,K,E,m,C,F,M,B,H,N,V]
       ·linarith only[G,f,K,m,C,F,B,H,V,W,O]
   ·obtain T|T:=T
    ·obtain P|P:=P
     ·linarith only[G,K,F,P,B,H,T,V,W,O]
     ·linarith only[G,K,F,o,P,B,H,T,W,O]
    ·obtain C|C|C:=C
     ·linarith only[G,K,E,C,F,o,B,H,V,W,O]
     ·obtain P|P:=P
      ·obtain L|L|L|L|L|L|L:=L
       ·linarith only[c,E,C,o,M,L]
       ·obtain A|A|A|A|A:=A
        ·linarith only[A,L]
        ·linarith only[G,K,Q,E,F,M,P,B,A,H,O]
        ·linarith only[G,K,E,C,F,P,B,A,H,L,q]
        ·linarith only[G,K,Q,E,F,M,P,B,A,H,O]
        ·linarith only[G,E,C,F,o,M,B,A,H,L,O]
       ·linarith only[G,K,E,C,F,P,B,H,L,V,q]
       ·obtain A|A|A|A|A:=A
        ·linarith only[G,Q,E,F,M,P,B,A,H,L,O]
        ·linarith only[G,K,Q,E,F,M,P,B,A,H,O]
        ·linarith only[A,L]
        ·linarith only[G,K,Q,E,F,M,P,B,A,H,O]
        ·linarith only[c,E,C,o,M,A]
       ·linarith only[G,Q,E,F,M,P,B,H,L,V,O]
       ·linarith only[P,L]
       ·obtain N|N|N|N|N|N|N:=N
        ·linarith only[c,E,C,o,M,N]
        ·obtain A|A|A|A|A:=A
         ·linarith only[A,N]
         ·linarith only[G,K,Q,E,F,M,P,B,A,H,L]
         ·linarith only[G,K,F,P,B,A,H,L,N,q]
         ·linarith only[G,K,Q,E,F,M,P,B,A,H,L]
         ·linarith only[G,E,C,F,o,M,B,A,H,L,N]
        ·linarith only[G,K,E,C,F,P,B,H,N,V,q]
        ·obtain A|A|A|A|A:=A
         ·linarith only[G,Q,E,F,M,P,B,A,H,L,N]
         ·linarith only[G,K,Q,E,F,M,P,B,A,H,L]
         ·linarith only[A,N]
         ·linarith only[G,K,Q,E,F,M,P,B,A,H,L]
         ·linarith only[c,E,C,o,M,A]
        ·linarith only[G,Q,E,F,M,P,B,H,L,N,V]
        ·linarith only[P,N]
        ·linarith only[G,K,E,C,F,M,P,B,H,N,V]
      ·linarith only[G,K,E,C,F,o,P,B,H,q]
     ·obtain P|P:=P
      ·linarith only[G,K,C,F,M,P,B,H,V,O]
      ·linarith only[G,K,C,F,o,P,B,H,W,O]
  ·obtain S|S:=S
   ·obtain B|B:=B
    ·obtain f|f:=lt_or_ge ((r-e)/2) 0
     ·linarith only[f,m,U,V]
     ·obtain T|T:=T
      ·linarith only[G,f,K,m,F,S,H,T,V,W,O]
      ·obtain C|C|C:=C
       ·obtain y|y:=lt_or_ge ((r-e)/2) 2
        ·linarith only[y,c,E,m,C,S,B,U,s]
        ·linarith only[G,y,K,Q,E,m,F,S,H,s,W,O]
       ·linarith only[G,f,K,E,m,C,F,M,B,H,V,O]
       ·linarith only[G,f,K,m,C,F,S,H,s,W,O]
    ·obtain T|T:=T
     ·linarith only[G,K,F,S,B,H,T,V,W,O]
     ·obtain C|C|C:=C
      ·obtain xa|xa:=lt_or_ge i 1
       ·linarith only[G,xa,E,C,F,S,B,H,s,W,O]
       ·linarith only[G,xa,E,C,F,o,S,B,H,s,O]
      ·linarith only[G,K,E,C,F,o,M,S,B,H,O]
      ·linarith only[G,C,F,S,B,H,V,s,W,O]
   ·obtain B|B:=B
    ·obtain f|f:=lt_or_ge ((r-e)/2) 0
     ·linarith only[f,m,U,V]
     ·obtain T|T:=T
      ·linarith only[G,f,K,m,F,S,B,T,V,W,O]
      ·obtain C|C|C:=C
       ·obtain y|y:=lt_or_ge ((r-e)/2) 2
        ·linarith only[y,E,m,C,S,U]
        ·linarith only[G,y,K,Q,E,m,F,S,B,H,W,O]
       ·linarith only[G,f,K,E,m,C,F,M,B,H,V,O]
       ·linarith only[G,f,K,m,C,F,S,B,H,W,O]
    ·obtain P|P:=P
     ·linarith only[G,K,F,S,P,B,H,V,W,O]
     ·obtain T|T:=T
      ·linarith only[G,K,F,o,S,P,B,T,W,O]
      ·obtain C|C|C:=C
       ·obtain x|x|x:=x
        ·linarith only[G,K,E,C,F,S,x,B,H,W,O]
        ·linarith only[G,K,E,C,F,S,x,B,H,W,O]
        ·linarith only[G,K,E,C,F,o,x,B,H,W,O]
       ·linarith only[G,K,E,C,F,o,P,B,H,W,O]
       ·linarith only[G,K,C,F,o,P,B,H,W,O]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have L:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have M:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have B:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have N:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have C:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have O:8*k-4*w-34-31*i ≤ cash:=by clear * - floor ii iv vn eu en;omega
  have E:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have F:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have G:4 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 4:=by clear * - lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have P:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have Q:g ≤ r:=by clear * - gr ii iv vn eu en;omega
  have A:2*g ≤ w+r ∨ 2*g-i ≤ r:=by clear * - far ii iv vn eu en;omega
  by_contra! hn
  have K:1+(363)*k+(520)*r+(-263)*e+(-26)*w+(-514)*g+(1002)*i+(-999)*v+(515)*((2:ℤ)^l*D)+(22)*cash ≤ 0:=by clear * - hn;omega
  obtain A|A:=A
  ·linarith only[K,L,F,G,H,P,Q,A,B,C,E]
  ·linarith only[K,F,G,H,M,A,B,N,C,O,E]
 ·have S:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have o:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have T:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have C:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have q:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have B:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have H:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have K:4 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 4:=by clear * - lh ii iv vn eu en;omega
  have E:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have L:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have W:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have A:k ≤ r-w ∧ r-w ≤ k:=by clear * - kn ii iv vn eu en;omega
  have O:g-((2:ℤ)^l*D) ≤ r+i:=by clear * - lg ii iv vn eu en;omega
  have M:v ≤ 0 ∨ 2 ≤ r:=by clear * - vr ii iv vn eu en;omega
  have U:g-((2:ℤ)^l*D) ≤ 4*((g-(2:ℤ)^l*D)/4) ∧ 4*((g-(2:ℤ)^l*D)/4) ≤ g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have N:1+(363)*k+(520)*r+(-263)*e+(-26)*w+(-514)*g+(1002)*i+(-999)*v+(515)*((2:ℤ)^l*D)+(22)*cash ≤ 0:=by clear * - hn;omega
  obtain V|V:=lt_or_ge ((r-e)/2) 0
  ·linarith only[V,E,C,q]
  ·obtain M|M:=M
   ·obtain F|F:=lt_or_ge e 1
    ·linarith only[N,F,S,K,L,A,O,M,q,B,H]
    ·obtain G|G:=lt_or_ge k 0
     ·linarith only[V,F,G,o,E,T,A,B]
     ·obtain P|P:=lt_or_ge i 1
      ·obtain Q|Q:=lt_or_ge k 1
       ·linarith only[V,F,P,Q,o,E,A,B]
       ·linarith only[N,Q,S,K,L,A,O,M,C,B,H]
      ·linarith only[N,G,P,K,L,A,O,M,C,B,H]
   ·obtain F|F:=lt_or_ge i 1
    ·obtain G|G:=lt_or_ge ((r-e)/2) 1
     ·linarith only[G,E,M,C]
     ·obtain P|P:=lt_or_ge v 1
      ·linarith only[N,G,P,S,K,E,L,A,O,C,B,H]
      ·obtain Q|Q:=lt_or_ge k 3
       ·linarith only[F,G,P,Q,E,W,A,B]
       ·obtain c|c:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 1
        ·linarith only[N,G,Q,c,S,K,E,L,W,A,U,C,H]
        ·obtain f|f:=lt_or_ge ((r-e)/2) 2
         ·linarith only[F,c,f,E,O,U,C]
         ·obtain m|m:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 2
          ·linarith only[N,f,m,S,K,E,L,T,W,A,U,B,H]
          ·linarith only[N,m,S,K,L,T,A,O,U,C,B,H]
    ·linarith only[N,F,K,L,T,A,O,M,C,B,H]
 ·have N:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have c:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have y:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have xa:0 ≤ e:=by clear * - en ii iv vn eu en;omega
  have K:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have M:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have E:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have O:0 ≤ a:=by clear * - an ii iv vn eu en;omega
  have L:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have B:4 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 4:=by clear * - lh ii iv vn eu en;omega
  have V:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have s:k-r+w ≤ 4*((k-r+w)/4) ∧ 4*((k-r+w)/4) ≤ k-r+w:=by clear * - td ii iv vn eu en;omega
  have P:g ≤ 8*4*(g/32) ∧ 8*4*(g/32) ≤ g:=by clear * - gd ii iv vn eu en;omega
  have f:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have x:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have A:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w:=by clear * - wm ii iv vn eu en;omega
  have m:w ≤ 2*r+i-4*v:=by clear * - wv ii iv vn eu en;omega
  have o:5*w ≤ 4*g+4*r-2*e+5*i+2:=by clear * - wp ii iv vn eu en;omega
  have F:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a:=by clear * - va ii iv vn eu en;omega
  have Q:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-4 ≤ 2*4*((k-r+w-4)/8) ∧ 2*4*((k-r+w-4)/8) ≤ k-r+w-4:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have G:1+(363)*k+(520)*r+(-263)*e+(-26)*w+(-514)*g+(1002)*i+(-999)*v+(515)*((2:ℤ)^l*D)+(22)*cash ≤ 0:=by clear * - hn;omega
  obtain Q|Q:=Q
  ·linarith only[G,N,O,B,f,A,m,o,Q,K,M,E]
  ·obtain q|q:=lt_or_ge ((k-r+w)/4) 11
   ·obtain C|C:=lt_or_ge ((k-r+w-4)/8) 5
    ·obtain H|H:=lt_or_ge i 1
     ·obtain T|T:=lt_or_ge e 1
      ·linarith only[G,C,T,N,c,O,L,B,f,A,Q,M,E]
      ·obtain U|U:=lt_or_ge ((r-e)/2) 12
       ·linarith only[C,H,U,c,O,B,V,f,A,Q,K,M]
       ·obtain F|F:=F
        ·linarith only[G,C,U,N,O,L,B,V,A,F,Q,K,M,E]
        ·linarith only[G,C,U,N,L,V,f,y,A,F,Q,K,M,E]
     ·linarith only[G,C,H,c,O,L,B,f,A,Q,K,M,E]
    ·linarith only[q,C,s,Q]
   ·obtain C|C:=lt_or_ge i 1
    ·obtain H|H:=lt_or_ge ((r-e)/2) 11
     ·linarith only[C,H,O,B,V,f,A,o,K]
     ·obtain T|T:=lt_or_ge k 23
      ·obtain U|U:=lt_or_ge (g/32) 2
       ·linarith only[q,C,H,T,U,V,s,P,o,xa]
       ·linarith only[q,C,T,U,c,O,s,P,A,M]
      ·obtain F|F:=F
       ·obtain S|S:=lt_or_ge (g/32) 2
        ·linarith only[G,H,T,S,N,L,B,V,P,x,o,F,E]
        ·linarith only[G,S,N,O,L,B,P,A,m,o,K,M,E]
       ·obtain S|S:=lt_or_ge v 1
        ·obtain W|W:=lt_or_ge (g/32) 2
         ·linarith only[G,H,T,S,W,N,L,B,V,P,x,A,F,E]
         ·linarith only[G,S,W,N,L,B,P,A,o,F,K,M,E]
        ·obtain W|W:=lt_or_ge (g/32) 2
         ·linarith only[G,q,S,W,N,L,B,s,P,A,m,F,K,E]
         ·linarith only[G,S,W,N,L,B,P,A,m,F,K,M,E]
    ·obtain H|H:=lt_or_ge (g/32) 2
     ·linarith only[G,q,C,H,c,O,L,B,s,P,A,m,K,E]
     ·linarith only[G,C,H,c,O,L,B,P,A,m,K,M,E]

def T75M76 : ueU := ⟨34946,42568,-23215,-4117,-42562,100002,-95795,42563,0⟩
theorem T75gM76 {j l:ℕ} (lj:l+3 ≤ j) (hl:l=3) : T75M76.Good75 521 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor bonus
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:8∣(2:ℤ)^l:=show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣8) pd
 have gd:64∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l ≤ g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=8:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75M76,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have K:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have o:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have q:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have c:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have U:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have s:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have V:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have S:8*k-4*w-34-31*i ≤ cash:=by clear * - floor ii iv vn eu en;omega
  have P:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have O:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have H:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8:=by clear * - lh ii iv vn eu en;omega
  have f:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have C:k-r+w ≤ -((2:ℤ)^l) ∨ ((2:ℤ)^l) ≤ k-r+w ∨ k-r+w ≤ 0 ∧ 0 ≤ k-r+w:=by clear * - stp ii iv vn eu en;omega
  have F:g ≤ 0 ∧ 0 ≤ g:=by clear * - g0 ii iv vn eu en;omega
  have M:w ≤ r+i:=by clear * - wi ii iv vn eu en;omega
  have T:0 ≤ w ∨ -w ≤ k:=by clear * - zero ii iv vn eu en;omega
  have N:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0:=by clear * - z3 ii iv vn eu en;omega
  have x:v ≤ 0 ∨ 0 ≤ w ∨ 1-w ≤ k:=by clear * - z3 ii iv vn eu en;omega
  have B:i+v ≤ 0 ∨ e ≤ 0:=by clear * - nd ii iv vn eu en;omega
  have A:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w ∨ k ≤ 1:=by clear * - sh ii iv vn eu en;omega
  have E:r-k-w ≤ ((2:ℤ)^l*D) ∨ k-r+w ≤ ((2:ℤ)^l*D):=by clear * - zl ii iv vn eu en;omega
  have m:k ≤ 1 ∨ 1 ≤ r ∨ w ≤ -1 ∨ 1 ≤ w ∨ 1 ≤ i ∨ 1 ≤ v ∨ 4 ≤ cash:=by clear * - bonus rn g0 ii iv vn eu en;omega
  have L:k ≤ 1 ∨ 1 ≤ r ∨ w ≤ -1 ∨ 1 ≤ w ∨ 1 ≤ i ∨ 1 ≤ v ∨ 20*k-43 ≤ cash:=by clear * - bonus rn g0 ii iv vn eu en;omega
  have Q:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-8 ≤ 2*8*((k-r+w-8)/16) ∧ 2*8*((k-r+w-8)/16) ≤ k-r+w-8:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have G:1+(34946)*k+(42568)*r+(-23215)*e+(-4117)*w+(-42562)*g+(100002)*i+(-95795)*v+(42563)*((2:ℤ)^l*D)+(521)*cash ≤ 0:=by clear * - hn g0;omega
  obtain E|E:=E
  ·obtain B|B:=B
   ·obtain T|T:=T
    ·obtain W|W:=lt_or_ge ((r-e)/2) 0
     ·linarith only[W,f,c,U]
     ·obtain Q|Q:=Q
      ·linarith only[G,W,K,f,F,T,B,Q,U,V,P]
      ·obtain C|C|C:=C
       ·linarith only[G,H,C,F,T,B,E,c,s,V,P]
       ·obtain L|L|L|L|L|L|L:=L
        ·linarith only[o,H,C,M,B,L]
        ·obtain A|A|A|A|A:=A
         ·linarith only[A,L]
         ·linarith only[G,K,O,H,F,M,B,A,E,c,S]
         ·linarith only[G,K,O,H,F,B,A,E,L,c,S]
         ·linarith only[G,K,O,H,F,M,B,A,E,c,S]
         ·linarith only[o,H,C,M,B,A]
        ·linarith only[T,L]
        ·obtain A|A|A|A|A:=A
         ·linarith only[o,M,B,A,L]
         ·linarith only[G,K,O,H,F,M,B,A,E,c,S]
         ·linarith only[A,L]
         ·linarith only[G,K,O,H,F,M,B,A,E,c,S]
         ·linarith only[o,H,C,M,B,A]
        ·linarith only[o,B,L]
        ·linarith only[K,B,L]
        ·linarith only[G,W,K,H,f,C,F,M,B,E,L,U]
       ·linarith only[G,W,K,f,C,F,T,E,U,V,P]
    ·obtain W|W:=lt_or_ge ((r-e)/2) 0
     ·linarith only[W,f,c,U]
     ·obtain Q|Q:=Q
      ·linarith only[G,W,K,f,F,B,E,Q,U,V,P]
      ·obtain C|C|C:=C
       ·linarith only[G,K,H,C,F,T,B,E,c,V,P]
       ·obtain L|L|L|L|L|L|L:=L
        ·linarith only[o,H,C,M,B,L]
        ·obtain A|A|A|A|A:=A
         ·linarith only[A,L]
         ·linarith only[G,K,O,H,F,M,B,A,E,c,S]
         ·linarith only[G,K,O,H,F,B,A,E,L,c,S]
         ·linarith only[G,K,O,H,F,M,B,A,E,c,S]
         ·linarith only[o,H,C,M,B,A]
        ·linarith only[G,W,K,O,H,f,F,B,E,L,U,S]
        ·obtain A|A|A|A|A:=A
         ·linarith only[o,M,B,A,L]
         ·linarith only[G,K,O,H,F,M,B,A,E,c,S]
         ·linarith only[A,L]
         ·linarith only[G,K,O,H,F,M,B,A,E,c,S]
         ·linarith only[o,H,C,M,B,A]
        ·linarith only[o,B,L]
        ·linarith only[K,B,L]
        ·linarith only[G,W,K,H,f,C,F,M,B,E,L,U]
       ·linarith only[G,W,K,f,C,F,B,E,U,V,P]
   ·obtain Q|Q:=Q
    ·obtain N|N:=N
     ·linarith only[G,K,F,N,B,E,Q,U,V,P]
     ·linarith only[G,K,F,q,N,B,E,Q,V,P]
    ·obtain C|C|C:=C
     ·linarith only[G,K,H,C,F,q,B,E,U,s,P]
     ·obtain N|N:=N
      ·obtain m|m|m|m|m|m|m:=m
       ·linarith only[o,H,C,q,M,m]
       ·obtain A|A|A|A|A:=A
        ·linarith only[A,m]
        ·linarith only[G,K,O,H,F,M,N,B,A,E,S]
        ·linarith only[G,K,O,H,F,N,B,A,E,m,S]
        ·linarith only[G,K,O,H,F,M,N,B,A,E,S]
        ·linarith only[o,H,C,q,M,A]
       ·linarith only[G,K,O,H,F,N,B,E,m,U,S]
       ·obtain A|A|A|A|A:=A
        ·linarith only[G,O,H,F,M,N,B,A,E,m,P]
        ·linarith only[G,K,O,H,F,M,N,B,A,E,S]
        ·linarith only[A,m]
        ·linarith only[G,K,O,H,F,M,N,B,A,E,S]
        ·linarith only[o,H,C,q,M,A]
       ·linarith only[G,O,H,F,M,N,B,E,m,U,P]
       ·linarith only[N,m]
       ·obtain L|L|L|L|L|L|L:=L
        ·linarith only[o,H,C,q,M,L]
        ·obtain A|A|A|A|A:=A
         ·linarith only[A,L]
         ·linarith only[G,K,O,H,F,M,N,B,A,E,S]
         ·linarith only[G,K,O,H,F,N,B,A,E,L,S]
         ·linarith only[G,K,O,H,F,M,N,B,A,E,S]
         ·linarith only[o,H,C,q,M,A]
        ·linarith only[G,K,O,H,F,N,B,E,L,U,S]
        ·obtain A|A|A|A|A:=A
         ·linarith only[G,O,H,F,M,N,B,A,E,m,L]
         ·linarith only[G,K,O,H,F,M,N,B,A,E,S]
         ·linarith only[A,L]
         ·linarith only[G,K,O,H,F,M,N,B,A,E,S]
         ·linarith only[o,H,C,q,M,A]
        ·linarith only[G,O,H,F,M,N,B,E,m,L,U]
        ·linarith only[N,L]
        ·linarith only[G,K,H,C,F,M,N,B,E,L,U]
      ·linarith only[G,K,O,H,F,q,N,B,E,S]
     ·obtain N|N:=N
      ·linarith only[G,K,C,F,M,N,B,E,U,P]
      ·linarith only[G,K,C,F,q,N,B,E,V,P]
  ·obtain T|T:=T
   ·obtain B|B:=B
    ·obtain W|W:=lt_or_ge ((r-e)/2) 0
     ·linarith only[W,f,c,U]
     ·obtain Q|Q:=Q
      ·linarith only[G,W,K,f,F,T,E,Q,s,V,P]
      ·obtain C|C|C:=C
       ·obtain y|y:=lt_or_ge ((r-e)/2) 4
        ·linarith only[y,o,H,f,C,T,B,c,s]
        ·linarith only[G,y,K,O,H,f,F,T,E,s,V,P]
       ·linarith only[G,K,H,C,F,M,B,E,c,U,S]
       ·linarith only[G,W,K,f,C,F,T,E,s,V,P]
    ·obtain Q|Q:=Q
     ·linarith only[G,F,T,B,E,Q,U,s,V,P]
     ·obtain C|C|C:=C
      ·obtain xa|xa:=lt_or_ge i 1
       ·linarith only[G,xa,H,C,F,T,B,E,s,V,P]
       ·linarith only[G,xa,H,C,F,q,T,B,E,s,P]
      ·linarith only[G,K,H,C,F,q,M,T,B,E,S]
      ·linarith only[G,C,F,T,B,E,U,s,V,P]
   ·obtain B|B:=B
    ·obtain W|W:=lt_or_ge ((r-e)/2) 0
     ·linarith only[W,f,c,U]
     ·obtain Q|Q:=Q
      ·linarith only[G,W,K,f,F,T,B,E,Q,V,P]
      ·obtain C|C|C:=C
       ·obtain y|y:=lt_or_ge ((r-e)/2) 4
        ·linarith only[y,H,f,C,T,c]
        ·linarith only[G,y,K,O,H,f,F,T,B,E,V,P]
       ·linarith only[G,K,H,C,F,M,B,E,c,U,S]
       ·linarith only[G,W,K,f,C,F,T,B,E,V,P]
    ·obtain N|N:=N
     ·linarith only[G,K,F,T,N,B,E,U,V,P]
     ·obtain Q|Q:=Q
      ·linarith only[G,K,F,q,T,N,B,Q,V,P]
      ·obtain C|C|C:=C
       ·obtain x|x|x:=x
        ·linarith only[G,K,H,C,F,T,x,B,E,V,P]
        ·linarith only[G,K,H,C,F,T,x,B,E,V,P]
        ·linarith only[G,K,H,C,F,q,x,B,E,V,P]
       ·linarith only[G,K,H,C,F,q,N,B,E,S]
       ·linarith only[G,K,C,F,q,N,B,E,V,P]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have M:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have N:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have B:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have O:0 ≤ k+i:=by clear * - ki ii iv vn eu en;omega
  have C:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have E:8*k-4*w-34-31*i ≤ cash:=by clear * - floor ii iv vn eu en;omega
  have F:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have G:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8:=by clear * - lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have K:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have P:g ≤ r:=by clear * - gr ii iv vn eu en;omega
  have A:2*g ≤ w+r ∨ 2*g-i ≤ r:=by clear * - far ii iv vn eu en;omega
  by_contra! hn
  have L:1+(34946)*k+(42568)*r+(-23215)*e+(-4117)*w+(-42562)*g+(100002)*i+(-95795)*v+(42563)*((2:ℤ)^l*D)+(521)*cash ≤ 0:=by clear * - hn;omega
  obtain A|A:=A
  ·linarith only[L,M,F,G,H,K,P,A,B,C,E]
  ·linarith only[L,F,G,H,N,K,A,B,O,C,E]
 ·have Q:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have m:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have T:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have F:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have W:0 ≤ r:=by clear * - rn ii iv vn eu en;omega
  have C:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have G:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have H:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8:=by clear * - lh ii iv vn eu en;omega
  have K:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have L:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have c:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have A:k ≤ r-w ∧ r-w ≤ k:=by clear * - kn ii iv vn eu en;omega
  have P:g-((2:ℤ)^l*D) ≤ r+i:=by clear * - lg ii iv vn eu en;omega
  have E:v ≤ 0 ∨ 2 ≤ r:=by clear * - vr ii iv vn eu en;omega
  have f:g-((2:ℤ)^l*D) ≤ 8*((g-(2:ℤ)^l*D)/8) ∧ 8*((g-(2:ℤ)^l*D)/8) ≤ g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have M:1+(34946)*k+(42568)*r+(-23215)*e+(-4117)*w+(-42562)*g+(100002)*i+(-95795)*v+(42563)*((2:ℤ)^l*D)+(521)*cash ≤ 0:=by clear * - hn;omega
  obtain S|S:=lt_or_ge ((r-e)/2) 0
  ·linarith only[S,K,F,W]
  ·obtain E|E:=E
   ·obtain N|N:=lt_or_ge e 1
    ·linarith only[M,N,Q,H,L,A,P,E,W,C,G]
    ·obtain B|B:=lt_or_ge i 1
     ·obtain O|O:=lt_or_ge k 1
      ·linarith only[S,N,B,O,m,K,A,C]
      ·linarith only[M,O,Q,H,L,A,P,E,F,C,G]
     ·linarith only[M,S,B,H,K,L,A,P,E,F,C,G]
   ·obtain N|N:=lt_or_ge i 1
    ·obtain B|B:=lt_or_ge ((r-e)/2) 1
     ·linarith only[B,K,E,F]
     ·obtain O|O:=lt_or_ge v 1
      ·linarith only[M,B,O,Q,H,K,L,A,P,F,C,G]
      ·obtain U|U:=lt_or_ge k 3
       ·linarith only[N,B,O,U,K,c,A,C]
       ·obtain V|V:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 1
        ·linarith only[M,B,U,V,Q,H,K,L,T,c,A,f,G]
        ·linarith only[M,V,Q,H,L,T,A,P,f,F,C,G]
    ·linarith only[M,N,H,L,T,A,P,E,F,C,G]
 ·have S:0 ≤ i:=by clear * - ii ii iv vn eu en;omega
  have x:0 ≤ v:=by clear * - vn ii iv vn eu en;omega
  have xb:i+v ≤ 1:=by clear * - iv ii iv vn eu en;omega
  have F:e ≤ 1:=by clear * - eu ii iv vn eu en;omega
  have c:4*v-3*i ≤ 2*k-w:=by clear * - so bn ii iv vn eu en;omega
  have y:8*k-4*w-34-31*i ≤ cash:=by clear * - floor ii iv vn eu en;omega
  have L:0 ≤ cash:=by clear * - pos ii iv vn eu en;omega
  have N:0 ≤ a:=by clear * - an ii iv vn eu en;omega
  have O:-((2:ℤ)^l) ≤ ((2:ℤ)^l*D):=by clear * - lo ii iv vn eu en;omega
  have A:8 ≤ ((2:ℤ)^l) ∧ ((2:ℤ)^l) ≤ 8:=by clear * - lh ii iv vn eu en;omega
  have P:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er ii iv vn eu en;omega
  have T:k-r+w ≤ 8*((k-r+w)/8) ∧ 8*((k-r+w)/8) ≤ k-r+w:=by clear * - td ii iv vn eu en;omega
  have Q:g ≤ 8*8*(g/64) ∧ 8*8*(g/64) ≤ g:=by clear * - gd ii iv vn eu en;omega
  have f:8*((2:ℤ)^l) ≤ g:=by clear * - upp ii iv vn eu en;omega
  have xa:v ≤ e:=by clear * - ve ii iv vn eu en;omega
  have B:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w:=by clear * - wm ii iv vn eu en;omega
  have U:w ≤ 2*r+i-4*v:=by clear * - wv ii iv vn eu en;omega
  have G:5*w ≤ 4*g+4*r-2*e+5*i+2:=by clear * - wp ii iv vn eu en;omega
  have H:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a:=by clear * - va ii iv vn eu en;omega
  have V:0 ≤ ((2:ℤ)^l*D) ∨ k-r+w-8 ≤ 2*8*((k-r+w-8)/16) ∧ 2*8*((k-r+w-8)/16) ≤ k-r+w-8:=by clear * - parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have M:1+(34946)*k+(42568)*r+(-23215)*e+(-4117)*w+(-42562)*g+(100002)*i+(-95795)*v+(42563)*((2:ℤ)^l*D)+(521)*cash ≤ 0:=by clear * - hn;omega
  obtain V|V:=V
  ·linarith only[M,S,N,A,f,B,U,G,V,F,c,L]
  ·obtain W|W:=lt_or_ge ((k-r+w)/8) 11
   ·obtain C|C:=lt_or_ge ((k-r+w-8)/16) 5
    ·linarith only[M,C,S,N,O,A,f,xb,B,V,F,c,L]
    ·linarith only[W,C,T,V]
   ·obtain C|C:=lt_or_ge i 1
    ·obtain E|E:=lt_or_ge ((r-e)/2) 22
     ·obtain m|m:=lt_or_ge e 1
      ·linarith only[C,E,m,x,N,A,P,f,B,U]
      ·obtain K|K:=lt_or_ge ((r-e)/2) 21
       ·linarith only[C,K,N,A,P,f,B,G,F]
       ·obtain o|o:=lt_or_ge k 46
        ·obtain q|q:=lt_or_ge (g/64) 2
         ·linarith only[W,C,m,K,o,q,P,T,Q,G]
         ·linarith only[C,E,q,N,P,Q,B,G,F]
        ·obtain H|H:=H
         ·obtain s|s:=lt_or_ge ((k-r+w)/8) 12
          ·linarith only[M,E,o,s,S,N,O,A,P,T,B,H,F,L]
          ·linarith only[M,E,s,N,O,A,P,T,B,U,G,F,y,L]
         ·linarith only[C,E,A,P,f,B,G,H,F]
     ·obtain H|H:=H
      ·obtain K|K:=lt_or_ge (g/64) 2
       ·linarith only[M,W,E,K,S,O,A,P,T,Q,xa,G,H,L]
       ·linarith only[M,K,S,N,O,A,Q,B,U,G,F,c,L]
      ·obtain K|K:=lt_or_ge (g/64) 2
       ·linarith only[M,W,E,K,S,O,A,P,T,Q,xa,B,H,y,L]
       ·linarith only[M,K,S,O,A,Q,B,U,G,H,F,c,L]
    ·obtain E|E:=lt_or_ge (g/64) 2
     ·linarith only[M,W,C,E,x,O,A,T,Q,U,G,F,L]
     ·linarith only[M,C,E,N,O,A,Q,B,U,G,F,c,L]

end ProximityPrize.SubmissionBinaryLower.T60

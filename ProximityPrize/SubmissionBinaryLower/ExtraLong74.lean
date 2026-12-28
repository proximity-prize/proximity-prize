import ProximityPrize.SubmissionBinaryLower.TShiftPoint70
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6400
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
private theorem u4V {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
 (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3<=j) :
 let h:ℤ:=2^l
 let d:=h*D
 let t:=k-r+w
 0<h /\ -h<=d /\ 8*h∣g /\ h∣d /\ h∣t /\
 (t<= -h \/ h<=t \/ t=0) /\ (d<0 -> (t<= -3*h \/ 3*h<=t \/ t=h \/ t= -h) /\ 2*h∣t-h) := by
 let h:ℤ:=2^l
 have hp:0<h:=by unfold h;positivity
 have hd:8*h∣(2:ℤ)^j:=by
   change (2:ℤ)^3*2^l ∣ _
   rw [mul_comm,←pow_add];exact pow_dvd_pow _ lj
 have zz:h∣z:=(show h∣8*h from dvd_mul_left _ _).trans (hd.trans ft.zd)
 obtain ⟨v₀,hz⟩:=zz
 have hc:h*(u-v₀)=k-r+w:=by rw[mul_sub,←hz];have ho:=ft.ord;change h*u=_ at ho;omega
 have lo : -h <= h*D := by
  have h₁:D>= -1:=by have:=ft.lo;omega
  simpa only[mul_neg_one] using mul_le_mul_of_nonneg_left h₁ hp.le
 refine ⟨hp,lo,hd.trans ft.gd,dvd_mul_right _ _,⟨u-v₀,hc.symm⟩,?_,?_⟩
 ·rw [←hc]
  rcases lt_trichotomy (u-v₀) 0 with h0|h0|h0
  ·left; simpa only[mul_neg_one] using mul_le_mul_of_nonneg_left (show u-v₀<= -1 by omega) hp.le
  ·right;right;rw[h0,mul_zero]
  ·right;left;simpa only[mul_one] using mul_le_mul_of_nonneg_left (show 1<=u-v₀ by omega) hp.le
 ·intro neg
  have nd:D<0:=lt_of_not_ge (fun dn=>not_lt.mpr (mul_nonneg hp.le dn) neg)
  have hmod:u%2=1:=by have:=ft.lo;omega
  obtain ⟨b₀,hb⟩:=hd.trans ft.zd
  have ev:v₀=8*b₀:=by apply mul_left_cancel₀ hp.ne';rw [←hz,hb,mul_assoc, mul_left_comm]
  rw [←hc]
  constructor
  ·rcases (show u-v₀<= -3 \/ 3<=u-v₀ \/ u-v₀=1 \/ u-v₀= -1 by omega) with h0|h0|h0|h0
   ·left;simpa only[mul_comm h (-3)] using mul_le_mul_of_nonneg_left h0 hp.le
   ·right;left;simpa only[mul_comm h 3] using mul_le_mul_of_nonneg_left h0 hp.le
   ·right;right;left;rw[h0,mul_one]
   ·right;right;right;rw[h0,mul_neg_one]
  ·have he:2∣u-v₀-1:=by omega
   rw[mul_comm 2]
   simpa only[mul_sub,mul_one] using mul_dvd_mul_left h he
def uAUr : ueU := ⟨3,10,0,2,-10,14,0,10,0⟩
theorem uCVQ {j l:ℕ} (lj:l+3<=j) (hl:l=6) : uAUr.Good72 1 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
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
theorem uA8S {j l:ℕ} (lj:l+3<=j) (hl:l=2 \/ l=3) : uAA9.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=4 \/ (2:ℤ)^l=8:=by rcases hl with rfl|rfl <;> decide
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
 ·have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 \/ e=1 := by clear * - en eu; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | grind -ring (liaSteps := 2400)
 ·omega
def uABA : ueU := ⟨14,14,-15,-3,-13,17,-56,14,0⟩
theorem uA8T {j l:ℕ} (lj:l+3<=j) (hl:l=2 \/ l=3) : uABA.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=4 \/ (2:ℤ)^l=8:=by rcases hl with rfl|rfl <;> decide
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
  have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 \/ e=1 := by clear * - en eu; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | (have hw : w<=0 \/ 1<=w:=(by omega); rcases hw with hw|hw <;> by_cases ht:r<=3 <;> omega)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 \/ e=1 := by clear * - en eu; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | grind -ring (liaSteps := 2400)
 ·have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 \/ e=1 := by clear * - en eu; omega
  have hgg : g=32 \/ g=64 \/ g>=96:=(by clear * - gd ge;omega)
  have pp : (2:ℤ)^l=8 -> 8∣k-r+w:=by intro h8; rw[←h8];exact tt
  clear * - hb74 he74 hgg an so wm wv wp va ve bn bi er td lo lh upp floor pos pp
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> rcases hgg with gg|gg|gg
  ·by_cases h3:r<=20
   ·omega
   ·omega
  ·rcases lh with hl4|hl8
   ·omega
   ·specialize pp hl8
    by_cases h4:r<=42
    ·omega
    ·omega
  ·omega
  ·by_cases h3:r<=21
   ·omega
   ·by_cases h4:k-r+w<=36
    ·omega
    ·omega
  ·rcases lh with hl4|hl8
   ·omega
   ·specialize pp hl8
    by_cases h4:r<=41
    ·omega
    ·by_cases h5:k-r+w<=80
     ·omega
     ·omega
  ·omega
  ·omega
  ·omega
  ·omega
  ·by_cases h3:k-r+w<=40
   ·by_cases h4:r<=23
    ·omega
    ·by_cases h5:k-r+w<=36
     ·by_cases h6:r<=25
      ·omega
      ·omega
     ·omega
   ·omega
  ·rcases lh with hl4|hl8
   ·omega
   ·specialize pp hl8
    by_cases h4:r<=43
    ·omega
    ·by_cases h5:k-r+w<=80
     ·by_cases h6:r<=45
      ·omega
      ·by_cases h7:k-r+w<=72
       ·omega
       ·omega
     ·omega
  ·omega
  ·by_cases h3:r<=20
   ·omega
   ·omega
  ·rcases lh with hl4|hl8
   ·omega
   ·specialize pp hl8
    by_cases h4:r<=42
    ·omega
    ·omega
  ·omega
  ·by_cases h3:k-r+w<=40
   ·by_cases h4:r<=21
    ·omega
    ·by_cases h5:k-r+w<=36
     ·by_cases h6:r<=23
      ·omega
      ·omega
     ·omega
   ·omega
  ·rcases lh with hl4|hl8
   ·omega
   ·specialize pp hl8
    by_cases h4:r<=41
    ·omega
    ·by_cases h5:k-r+w<=80
     ·by_cases h6:r<=43
      ·omega
      ·by_cases h7:k-r+w<=72
       ·omega
       ·omega
     ·omega
  ·omega
def uAUs : ueU := ⟨5,5,-6,-1,-5,14,-2,5,0⟩
theorem uCVR {j l:ℕ} (lj:l+3<=j) (hl:l=2) : uAUs.Good72 1 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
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
 ·have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 \/ e=1 := by clear * - en eu; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | grind -ring (liaSteps := 2400)
 ·have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 \/ e=1 := by clear * - en eu; omega
  have hgg : g=32 \/ g=64 \/ g>=96:=(by clear * - gd ge;omega)
  have pp:(2:ℤ)^l*D<0 -> 8∣k-r+w-4 := by intro hn; specialize parity hn; rw[lh] at parity; exact parity
  clear * - hb74 he74 hgg an so wm wv wp va ve bn bi er td lo lh upp floor pos pp
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> rcases hgg with gg|gg|gg
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    by_cases h4:r<=20
    ·omega
    ·by_cases h5:k-r+w<=36
     ·omega
     ·by_cases h6:r<=22
      ·by_cases h7:a<=1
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
    by_cases h4:r<=21
    ·omega
    ·by_cases h5:k-r+w<=36
     ·by_cases h6:r<=23
      ·omega
      ·by_cases h7:k-r+w<=28
       ·omega
       ·omega
     ·omega
   ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    by_cases h4:r<=41
    ·omega
    ·by_cases h5:k-r+w<=84
     ·by_cases h6:r<=43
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
    by_cases h4:r<=20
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
    by_cases h4:k-r+w<=36
    ·by_cases h5:r<=23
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
theorem uCVS {j l:ℕ} (lj:l+3<=j) (hl:l=4) : uAUt.Good72 2 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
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
theorem uCVT {j l:ℕ} (lj:l+3<=j) (hl:l=6) : uAUu.Good72 4 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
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
  have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 \/ e=1 := by clear * - en eu; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | grind -ring (liaSteps := 2400)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
def uAUv : ueU := ⟨7,7,-7,-1,-7,8,-28,7,0⟩
theorem uCVU {j l:ℕ} (lj:l+3<=j) (hl:4<=l) : uAUv.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(16:ℤ)<=2^l:=show (2:ℤ)^4<=2^l from pow_le_pow_right₀ (by decide) hl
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
  have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 \/ e=1 := by clear * - en eu; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | (have hw : w<=0 \/ 1<=w:=(by omega); rcases hw with hw|hw <;> by_cases ht:r<=3 <;> omega)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
def uAUw : ueU := ⟨7,7,-6,-1,-7,8,-28,7,0⟩
theorem uCVV {j l:ℕ} (lj:l+3<=j) (hl:4<=l) : uAUw.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(16:ℤ)<=2^l:=show (2:ℤ)^4<=2^l from pow_le_pow_right₀ (by decide) hl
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
  have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 \/ e=1 := by clear * - en eu; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | (have hw : w<=0 \/ 1<=w:=(by omega); rcases hw with hw|hw <;> by_cases ht:r<=3 <;> omega)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
end ProximityPrize.SubmissionBinaryLower.T60

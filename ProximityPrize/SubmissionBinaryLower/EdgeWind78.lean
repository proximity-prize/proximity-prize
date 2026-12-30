import ProximityPrize.SubmissionBinaryLower.TMoveAt69
import ProximityPrize.SubmissionBinaryLower.TEdgeLedger70
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8400
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def windQ4 : EdgeRate70 :=⟨4,12,-8,-10,24,-12,7,0,5,1⟩
theorem windG4 {h:ℤ} (hh:h=4) : windQ4.GoodW78 0 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D val gi δ delta1 fund pos fee pay
 rcases val with ⟨co,br|br|br|br⟩
 ·have hg:g=0:=by have :=br.t13;omega
  simp only [windQ4,EdgeRate70.value,if_neg (show ¬0<g by omega)]
  have b1:=br.t22
  have b2:=br.t20
  have b3:=br.t15
  have b4:=br.t13
  have b5:=co.t12
  have b6:=br.t14
  have b7:=br.t16
  have b8:=co.t11
  have b9:=co.t10
  have b10:=co.t9
  have b11:=co.t6
  have b12:=co.t5
  have b13:=co.t4
  have b14:=co.t2
  have b15:=co.t0
  clear * - hg hh b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
  omega
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ4,EdgeRate70.value,if_pos hg]
  have b0:=br.t24
  have b1:=co.t9
  have b2:=co.t11
  have b3:=br.t13
  have b4:=co.t7
  have b5:=co.t10
  have b7:=co.t6
  have b8:=co.t0
  have b9:=co.t2
  have b10:=co.t4
  have b11:=br.t26
  clear * - hg b0 b1 b2 b3 b4 b5 hh b7 b8 b9 b10 b11
  omega
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ4,EdgeRate70.value,if_pos hg]
  have b0:=br.t25
  have b1:=co.t7
  have b2:=br.t17
  have b3:=br.t16
  have b4:=co.t10
  have b5:=br.t30
  have b6:=co.t8
  have b7:=br.t24
  have b8:=br.t14
  have b9:=co.t5
  have b10:=co.t12
  have b11:=br.t13
  have b12:=co.t0
  have b13:=co.t2
  have b14:=br.t29
  have b16:=co.t4
  clear * - hg b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 hh b16
  omega
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ4,EdgeRate70.value,if_pos hg]
  have b0:=br.t25
  have b1:=br.t13
  have b2:=co.t1
  have b3:=co.t0
  have b4:=br.t27
  have b5:=br.t16
  have b6:=co.t7
  have b7:=co.t10
  have b9:=br.t23
  have b10:=co.t11
  have b11:=co.t12
  have b12:=br.t24
  have b13:=co.t8
  have b14:=co.t4
  have b15:=br.t18
  have b16:=br.t15
  clear * - hg b0 b1 b2 b3 b4 b5 b6 b7 hh b9 b10 b11 b12 b13 b14 b15 b16
  lia
def windQ8 : EdgeRate70 :=⟨4,29,-23,-24,40,-23,16,0,12,1⟩
theorem windG8 {h:ℤ} (hh:h=8) : windQ8.GoodW78 1 4 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D val gi δ delta1 fund pos fee pay
 rcases val with ⟨co,br|br|br|br⟩
 ·have hg:g=0:=by have :=br.t13;omega
  simp only [windQ8,EdgeRate70.value,if_neg (show ¬0<g by omega)]
  have b0:=br.t20
  have b1:=co.t2
  have b2:=co.t6
  have b3:=co.t4
  have b4:=br.t15
  have b5:=br.t13
  have b8:=co.t10
  have b9:=br.t14
  have b10:=co.t5
  have b11:=co.t11
  have b12:=br.t22
  have b13:=br.t16
  have b15:=co.t9
  have b16:=co.t0
  have b17:=co.t12
  clear * - hg b0 b1 b2 b3 b4 b5 hh pay b8 b9 b10 b11 b12 b13 pos b15 b16 b17
  lia
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ8,EdgeRate70.value,if_pos hg]
  have b0:=br.t25
  have b1:=co.t10
  have b2:=br.t13
  have b3:=co.t4
  have b4:=co.t11
  have b6:=co.t6
  have b8:=co.t9
  have b9:=co.t2
  have b10:=co.t7
  have b11:=br.t24
  clear * - hg b0 b1 b2 b3 b4 fee b6 hh b8 b9 b10 b11
  omega
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ8,EdgeRate70.value,if_pos hg]
  have b1:=br.t16
  have b2:=br.t17
  have b3:=co.t4
  have b4:=co.t5
  have b5:=br.t26
  have b6:=br.t27
  have b7:=br.t14
  have b9:=br.t30
  have b10:=br.t25
  have b11:=co.t2
  have b12:=br.t24
  have b13:=co.t10
  have b14:=br.t29
  have b15:=co.t6
  have b16:=co.t12
  have b17:=co.t0
  have b18:=co.t8
  have b19:=br.t13
  clear * - hg pos b1 b2 b3 b4 b5 b6 b7 hh b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19
  lia
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ8,EdgeRate70.value,if_pos hg]
  have b0:=co.t4
  have b1:=br.t13
  have b2:=co.t8
  have b3:=br.t24
  have b4:=br.t25
  have b5:=br.t27
  have b6:=br.t23
  have b9:=co.t7
  have b10:=co.t0
  have b11:=co.t10
  have b12:=br.t18
  have b13:=co.t9
  have b14:=co.t1
  have b15:=co.t11
  clear * - hg b0 b1 b2 b3 b4 b5 b6 hh pos b9 b10 b11 b12 b13 b14 b15
  lia
def windQ15 : EdgeRate70 :=⟨46,294,-336,-207,88,-412,138,630,104,23⟩
theorem windG15 {h:ℤ} (hh:h=16) : windQ15.GoodW78 0 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D val gi δ delta1 fund pos fee pay
 rcases val with ⟨co,br|br|br|br⟩
 ·have hg:g=0:=by have :=br.t13;omega
  simp only [windQ15,EdgeRate70.value,if_neg (show ¬0<g by omega)]
  have b0:=br.t15
  have b1:=co.t0
  have b2:=co.t12
  have b3:=co.t11
  have b4:=br.t22
  have b5:=br.t21
  have b6:=co.t2
  have b7:=br.t14
  have b8:=co.t4
  have b9:=co.t5
  have b10:=co.t6
  have b11:=br.t16
  have b12:=co.t9
  have b13:=co.t10
  have b14:=br.t13
  have b15:=br.t19
  have b16:=br.t20
  clear * - hg b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 hh
  omega
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ15,EdgeRate70.value,if_pos hg]
  have b0:=br.t13
  have b1:=co.t6
  have b2:=co.t0
  have b3:=co.t2
  have b4:=co.t9
  have b5:=co.t10
  have b6:=co.t11
  have b7:=co.t3
  have b8:=br.t24
  clear * - hg b0 b1 b2 b3 b4 b5 b6 b7 b8 hh
  omega
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ15,EdgeRate70.value,if_pos hg]
  have b0:=co.t5
  have b1:=co.t10
  have b3:=br.t27
  have b4:=br.t25
  have b6:=co.t8
  have b7:=co.t2
  have b8:=co.t0
  have b9:=br.t17
  have b10:=br.t26
  have b11:=br.t30
  have b12:=br.t13
  have b13:=co.t6
  have b14:=br.t16
  have b15:=br.t24
  clear * - hg b0 b1 hh b3 b4 gi b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
  omega
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ15,EdgeRate70.value,if_pos hg]
  have b0:=br.t25
  have b2:=br.t13
  have b3:=co.t7
  have b4:=br.t23
  have b5:=br.t27
  have b6:=co.t1
  have b7:=co.t11
  have b8:=co.t2
  have b9:=br.t24
  have b10:=br.t15
  have b11:=br.t16
  have b13:=co.t0
  have b14:=co.t12
  have b15:=co.t10
  have b16:=co.t8
  have b17:=br.t18
  have et:e=0 ∨ e=1:=by have :=co.t3;have :=co.t4;omega
  have it:i=0 ∧ v=0 ∨ i=1 ∧ v=0 ∨ i=0 ∧ v=1:=by have :=co.t0;have :=co.t1;have :=co.t2;omega
  have gt:g=4*h ∨ 8*h<=g:=by have :=br.t15;have :=br.t13;omega
  have ib:=gi hg
  have ef:=br.t26
  clear * - hg b0 gi b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 hh b13 b14 b15 b16 b17 et it gt ib ef
  rcases gt with hgt|hgt <;> rcases it with ⟨hi,hv⟩|⟨hi,hv⟩|⟨hi,hv⟩ <;> rcases et with he|he <;> first | omega | lia
def windQ16 : EdgeRate70 :=⟨12,88,-99,-72,56,-123,48,15,36,0⟩
theorem windG16 {h:ℤ} (hh:h=16) : windQ16.GoodW78 3 12 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D val gi δ delta1 fund pos fee pay
 rcases val with ⟨co,br|br|br|br⟩
 ·have hg:g=0:=by have :=br.t13;omega
  simp only [windQ16,EdgeRate70.value,if_neg (show ¬0<g by omega)]
  have b0:=br.t14
  have b1:=co.t5
  have b2:=br.t13
  have b3:=co.t11
  have b4:=br.t16
  have b6:=co.t2
  have b7:=co.t9
  have b8:=co.t6
  have b9:=br.t15
  have b10:=br.t22
  have b11:=co.t0
  have b13:=br.t21
  have b14:=co.t12
  have b15:=co.t4
  clear * - hg b0 b1 b2 b3 b4 pos b6 b7 b8 b9 b10 b11 pay b13 b14 b15 hh
  omega
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ16,EdgeRate70.value,if_pos hg]
  have b0:=co.t2
  have b1:=br.t13
  have b3:=br.t24
  have b5:=co.t6
  have b6:=co.t11
  have b7:=br.t25
  have b9:=co.t4
  have b10:=co.t9
  have b11:=co.t0
  clear * - hg b0 b1 fee b3 hh b5 b6 b7 pos b9 b10 b11
  omega
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ16,EdgeRate70.value,if_pos hg]
  have b0:=br.t24
  have b1:=co.t4
  have b2:=co.t8
  have b4:=br.t13
  have b5:=co.t0
  have b6:=br.t27
  have b7:=br.t25
  have b8:=co.t12
  have b9:=co.t7
  have b10:=br.t26
  have b11:=co.t5
  have b13:=co.t2
  have b14:=br.t17
  have b15:=br.t30
  have b16:=br.t16
  have b17:=br.t29
  clear * - hg b0 b1 b2 hh b4 b5 b6 b7 b8 b9 b10 b11 pos b13 b14 b15 b16 b17
  lia
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ16,EdgeRate70.value,if_pos hg]
  have b1:=co.t8
  have b2:=br.t24
  have b3:=br.t27
  have b4:=co.t4
  have b5:=co.t2
  have b6:=co.t0
  have b7:=br.t13
  have b8:=co.t9
  have b10:=co.t11
  have b11:=br.t25
  have b12:=co.t7
  have b13:=br.t18
  have et:e=0 ∨ e=1:=by have :=co.t3;have :=co.t4;omega
  have it:i=0 ∧ v=0 ∨ i=1 ∧ v=0 ∨ i=0 ∧ v=1:=by have :=co.t0;have :=co.t1;have :=co.t2;omega
  have gt:g=4*h ∨ 8*h<=g:=by have :=br.t15;have :=br.t13;omega
  have ib:=gi hg
  have ef:=br.t26
  clear * - hg hh b1 b2 b3 b4 b5 b6 b7 b8 pos b10 b11 b12 b13 et it gt ib ef
  rcases gt with hgt|hgt <;> rcases it with ⟨hi,hv⟩|⟨hi,hv⟩|⟨hi,hv⟩ <;> rcases et with he|he <;> first | omega | lia
def windQ64 : EdgeRate70 :=⟨4,34,-32,-27,14,-44,18,0,14,0⟩
theorem windG64 {h:ℤ} (hh:h=64 ∨ h=128 ∨ 256<=h) : windQ64.GoodW78 1 4 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D val gi δ delta1 fund pos fee pay
 rcases val with ⟨co,br|br|br|br⟩
 ·have hg:g=0:=by have :=br.t13;omega
  simp only [windQ64,EdgeRate70.value,if_neg (show ¬0<g by omega)]
  have b0:=br.t13
  have b1:=co.t4
  have b2:=co.t12
  have b3:=br.t15
  have b4:=co.t2
  have b5:=co.t0
  have b6:=br.t22
  have b7:=co.t11
  have b8:=br.t16
  have b9:=co.t5
  have b11:=co.t6
  have b13:=br.t14
  have b14:=co.t9
  clear * - hg b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 pos b11 hh b13 b14 pay
  omega
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ64,EdgeRate70.value,if_pos hg]
  have b0:=co.t6
  have b2:=co.t11
  have b3:=co.t9
  have b4:=co.t0
  have b5:=co.t4
  have b7:=br.t24
  have b8:=co.t2
  have b9:=br.t13
  clear * - hg b0 fee b2 b3 b4 b5 hh b7 b8 b9
  omega
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ64,EdgeRate70.value,if_pos hg]
  have b0:=co.t8
  have b1:=co.t12
  have b2:=br.t25
  have b3:=co.t4
  have b4:=co.t5
  have b5:=br.t24
  have b6:=co.t0
  have b7:=br.t16
  have b8:=co.t2
  have b9:=br.t13
  have b11:=br.t30
  have b12:=br.t27
  have b14:=co.t6
  have b15:=br.t17
  clear * - hg b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 pos b11 b12 hh b14 b15
  omega
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ64,EdgeRate70.value,if_pos hg]
  have b0:=co.t2
  have b2:=co.t4
  have b3:=br.t13
  have b4:=br.t25
  have b5:=co.t8
  have b6:=br.t24
  have b7:=co.t1
  have b8:=co.t11
  have b9:=br.t23
  have b10:=co.t9
  have b11:=co.t0
  have b12:=co.t7
  have b14:=co.t12
  have b15:=br.t18
  have et:e=0 ∨ e=1:=by have :=co.t3;have :=co.t4;omega
  have it:i=0 ∧ v=0 ∨ i=1 ∧ v=0 ∨ i=0 ∧ v=1:=by have :=co.t0;have :=co.t1;have :=co.t2;omega
  have gt:g=4*h ∨ 8*h<=g:=by have :=br.t15;have :=br.t13;omega
  have ib:=gi hg
  have ef:=br.t26
  clear * - hg b0 hh b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 pos b14 b15 et it gt ib ef
  rcases gt with hgt|hgt <;> rcases it with ⟨hi,hv⟩|⟨hi,hv⟩|⟨hi,hv⟩ <;> rcases et with he|he <;> first | omega | lia
def windQ32 : EdgeRate70 :=⟨4,29,-25,-24,32,-33,16,0,12,0⟩
theorem windG32 {h:ℤ} (hh:h=32) : windQ32.GoodW78 1 4 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D val gi δ delta1 fund pos fee pay
 rcases val with ⟨co,br|br|br|br⟩
 ·have hg:g=0:=by have :=br.t13;omega
  simp only [windQ32,EdgeRate70.value,if_neg (show ¬0<g by omega)]
  have b3:=br.t22
  have b4:=br.t16
  have b5:=br.t15
  have b6:=br.t14
  have b7:=br.t13
  have b8:=co.t12
  have b9:=co.t11
  have b10:=co.t9
  have b11:=co.t6
  have b12:=co.t5
  have b13:=co.t4
  have b14:=co.t2
  have b15:=co.t0
  clear * - hg pos hh pay b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
  lia
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ32,EdgeRate70.value,if_pos hg]
  have b0:=co.t6
  have b1:=co.t11
  have b2:=co.t9
  have b4:=br.t24
  have b5:=co.t0
  have b6:=br.t13
  have b7:=co.t2
  have b8:=co.t4
  clear * - hg b0 b1 b2 hh b4 b5 b6 b7 b8 fee
  omega
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ32,EdgeRate70.value,if_pos hg]
  have b0:=br.t26
  have b1:=br.t16
  have b2:=br.t24
  have b3:=br.t13
  have b4:=co.t5
  have b5:=br.t17
  have b6:=co.t8
  have b7:=br.t27
  have b9:=br.t30
  have b10:=co.t7
  have b11:=co.t12
  have b12:=br.t25
  have b13:=co.t2
  have b15:=co.t4
  have b16:=co.t0
  clear * - hg b0 b1 b2 b3 b4 b5 b6 b7 hh b9 b10 b11 b12 b13 pos b15 b16
  lia
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ32,EdgeRate70.value,if_pos hg]
  have b0:=br.t13
  have b1:=co.t7
  have b2:=br.t24
  have b3:=co.t11
  have b4:=co.t8
  have b5:=co.t4
  have b7:=br.t23
  have b8:=br.t26
  have b9:=co.t9
  have b10:=br.t27
  have b11:=br.t18
  have b14:=co.t2
  have et:e=0 ∨ e=1:=by have :=co.t3;have :=co.t4;omega
  have it:i=0 ∧ v=0 ∨ i=1 ∧ v=0 ∨ i=0 ∧ v=1:=by have :=co.t0;have :=co.t1;have :=co.t2;omega
  have gt:g=4*h ∨ 8*h<=g:=by have :=br.t15;have :=br.t13;omega
  have ib:=gi hg
  have ef:=br.t26
  clear * - hg b0 b1 b2 b3 b4 b5 hh b7 b8 b9 b10 b11 pos fee b14 et it gt ib ef
  rcases gt with hgt|hgt <;> rcases it with ⟨hi,hv⟩|⟨hi,hv⟩|⟨hi,hv⟩ <;> rcases et with he|he <;> first | omega | lia
def windQ33 : EdgeRate70 :=⟨3,32,-34,-24,23,-43,16,0,12,0⟩
theorem windG33 {h:ℤ} (hh:h=32) : windQ33.GoodW78 1 3 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D val gi δ delta1 fund pos fee pay
 rcases val with ⟨co,br|br|br|br⟩
 ·have hg:g=0:=by have :=br.t13;omega
  simp only [windQ33,EdgeRate70.value,if_neg (show ¬0<g by omega)]
  have b2:=co.t5
  have b3:=br.t21
  have b4:=br.t22
  have b5:=br.t13
  have b6:=co.t12
  have b7:=co.t6
  have b8:=co.t9
  have b9:=co.t2
  have b10:=br.t15
  have b11:=co.t11
  have b12:=co.t4
  have b13:=co.t0
  have b14:=br.t14
  have b16:=br.t16
  clear * - hg hh pos b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 pay b16
  omega
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ33,EdgeRate70.value,if_pos hg]
  have b0:=co.t4
  have b1:=co.t0
  have b3:=co.t6
  have b4:=br.t13
  have b7:=co.t11
  have b8:=co.t9
  have b9:=co.t2
  have b10:=br.t24
  clear * - hg b0 b1 fee b3 b4 pos hh b7 b8 b9 b10
  omega
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ33,EdgeRate70.value,if_pos hg]
  have b0:=br.t13
  have b1:=co.t7
  have b2:=co.t4
  have b4:=br.t26
  have b6:=co.t0
  have b7:=co.t12
  have b8:=co.t8
  have b9:=co.t2
  have b10:=br.t25
  have b11:=br.t24
  have b12:=br.t17
  have b13:=br.t16
  have b14:=br.t30
  have b15:=co.t5
  have b16:=br.t27
  clear * - hg b0 b1 b2 hh b4 pos b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16
  omega
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ33,EdgeRate70.value,if_pos hg]
  have b0:=br.t24
  have b1:=co.t1
  have b2:=co.t7
  have b3:=br.t16
  have b4:=br.t13
  have b5:=co.t4
  have b6:=co.t0
  have b7:=co.t11
  have b8:=co.t2
  have b9:=br.t18
  have b11:=br.t25
  have b13:=co.t8
  have et:e=0 ∨ e=1:=by have :=co.t3;have :=co.t4;omega
  have it:i=0 ∧ v=0 ∨ i=1 ∧ v=0 ∨ i=0 ∧ v=1:=by have :=co.t0;have :=co.t1;have :=co.t2;omega
  have gt:g=4*h ∨ 8*h<=g:=by have :=br.t15;have :=br.t13;omega
  have ib:=gi hg
  have ef:=br.t26
  clear * - hg b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 pos b11 hh b13 et it gt ib ef
  rcases gt with hgt|hgt <;> rcases it with ⟨hi,hv⟩|⟨hi,hv⟩|⟨hi,hv⟩ <;> rcases et with he|he <;> first | omega | lia
def windQ17 : EdgeRate70 :=⟨3,21,-12,-18,0,-30,12,36,9,0⟩
theorem windG17 {h:ℤ} (hh:h=16) : windQ17.GoodW78 1 3 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D val gi δ delta1 fund pos fee pay
 rcases val with ⟨co,br|br|br|br⟩
 ·have hg:g=0:=by have :=br.t13;omega
  simp only [windQ17,EdgeRate70.value,if_neg (show ¬0<g by omega)]
  have b0:=co.t12
  have b1:=br.t22
  have b2:=br.t21
  have b3:=br.t13
  have b4:=co.t2
  have b5:=br.t15
  have b6:=co.t11
  have b8:=co.t6
  have b10:=co.t4
  have b12:=co.t5
  have b13:=br.t16
  have b15:=co.t9
  have b16:=br.t14
  have b17:=co.t1
  clear * - hg b0 b1 b2 b3 b4 b5 b6 hh b8 fee b10 pos b12 b13 pay b15 b16 b17
  omega
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ17,EdgeRate70.value,if_pos hg]
  have b0:=br.t24
  have b2:=br.t14
  have b3:=co.t11
  have b4:=br.t13
  have b5:=br.t26
  have b7:=co.t9
  have b10:=co.t4
  have b11:=co.t6
  clear * - hg b0 hh b2 b3 b4 b5 gi b7 pos fee b10 b11
  omega
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ17,EdgeRate70.value,if_pos hg]
  have b0:=co.t7
  have b1:=co.t12
  have b2:=br.t13
  have b3:=br.t17
  have b4:=br.t24
  have b5:=br.t16
  have b7:=co.t5
  have b9:=co.t2
  have b10:=co.t8
  have b12:=br.t30
  have b13:=co.t0
  have b14:=br.t14
  have b15:=br.t25
  clear * - hg b0 b1 b2 b3 b4 b5 hh b7 gi b9 b10 pos b12 b13 b14 b15
  lia
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ17,EdgeRate70.value,if_pos hg]
  have b0:=br.t24
  have b1:=co.t8
  have b2:=co.t9
  have b3:=br.t18
  have b4:=br.t25
  have b6:=br.t27
  have b7:=br.t15
  have b8:=co.t7
  have b10:=br.t14
  have b11:=co.t12
  have b12:=br.t23
  have b13:=co.t4
  have b14:=br.t13
  have b15:=co.t1
  have b16:=co.t11
  have et:e=0 ∨ e=1:=by have :=co.t3;have :=co.t4;omega
  have it:i=0 ∧ v=0 ∨ i=1 ∧ v=0 ∨ i=0 ∧ v=1:=by have :=co.t0;have :=co.t1;have :=co.t2;omega
  have gt:g=4*h ∨ 8*h<=g:=by have :=br.t15;have :=br.t13;omega
  have ib:=gi hg
  have ef:=br.t26
  clear * - hg b0 b1 b2 b3 b4 hh b6 b7 b8 gi b10 b11 b12 b13 b14 b15 b16 pos et it gt ib ef
  rcases gt with hgt|hgt <;> rcases it with ⟨hi,hv⟩|⟨hi,hv⟩|⟨hi,hv⟩ <;> rcases et with he|he <;> first | omega | lia
def windQ128 : EdgeRate70 :=⟨5,33,-38,-27,1,-6,18,0,14,0⟩
theorem windG128 {h:ℤ} (hh:h=128) : windQ128.GoodW78 1 4 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D val gi δ delta1 fund pos fee pay
 rcases val with ⟨co,br|br|br|br⟩
 ·have hg:g=0:=by have :=br.t13;omega
  simp only [windQ128,EdgeRate70.value,if_neg (show ¬0<g by omega)]
  have b1:=co.t5
  have b2:=co.t2
  have b3:=co.t4
  have b4:=co.t12
  have b5:=br.t16
  have b6:=co.t9
  have b7:=br.t21
  have b8:=br.t13
  have b9:=co.t1
  have b10:=br.t15
  have b11:=co.t11
  have b14:=br.t14
  have b15:=co.t7
  have b16:=br.t22
  clear * - hg pay b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 pos hh b14 b15 b16
  omega
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ128,EdgeRate70.value,if_pos hg]
  have b0:=br.t24
  have b1:=co.t1
  have b2:=co.t6
  have b3:=br.t13
  have b4:=co.t9
  have b5:=co.t2
  have b6:=co.t11
  have b7:=co.t4
  clear * - hg b0 b1 b2 b3 b4 b5 b6 b7 fee hh
  omega
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ128,EdgeRate70.value,if_pos hg]
  have b0:=co.t0
  have b2:=co.t4
  have b3:=br.t16
  have b4:=br.t17
  have b5:=co.t7
  have b6:=br.t27
  have b7:=co.t12
  have b8:=br.t24
  have b9:=co.t2
  have b10:=br.t30
  have b11:=co.t8
  have b12:=co.t5
  have b13:=br.t13
  have b15:=br.t25
  have b16:=co.t1
  clear * - hg b0 pos b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 hh b15 b16
  omega
 ·have hg:0<g:=by have :=br.t13;omega
  simp only [windQ128,EdgeRate70.value,if_pos hg]
  have b0:=br.t24
  have b1:=br.t18
  have b3:=co.t12
  have b4:=co.t4
  have b5:=co.t7
  have b6:=co.t8
  have b7:=co.t11
  have b8:=br.t16
  have b10:=co.t1
  have b11:=br.t23
  have b12:=br.t25
  have b13:=br.t13
  have b14:=br.t15
  have b15:=co.t2
  clear * - hg b0 b1 pos b3 b4 b5 b6 b7 b8 hh b10 b11 b12 b13 b14 b15
  omega

structure WindLedger78 (x:ℕ->ℚ) (h m:ℤ) (db dp:ℕ) (fund:ℚ) : Prop where
 tri:TriK78 x
 due: ∀ (q:EdgeRate70) (p wc:ℤ),q.GoodW78 p wc h ->
   ∃ i b v k r e w g a z0 c d bn cash:ℤ,∃ z:ℚ,
   Account x z i b v k r e w g a z0 c /\
   4*(c:ℚ)+8*h<=2*(x 18-x 19)+yDegree x /\
   d<= -h /\
   8*(bn:ℚ)<=6*(x 18-x 19)+yDegree x /\
   (cash:ℚ)<=fund /\
   q.due db dp<=q.k*k+q.r*(2*r+e)+q.e*e+q.g*g+q.i*i+q.v*v+q.d*d+q.m*m+q.c*c+q.x*bn+p*cash+wc*(g-w+db)
variable {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
theorem wind4 (ac:EdgeLedger70 x h H y m db dp fund) (o:WindLedger78 x h m db dp fund)
 (hh:h=4) : EdgeWind4 x db dp fund:=by
 refine ⟨o.tri,?_⟩
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,cash,z,acc,bc,ld,bb,cap,pay⟩:=o.due windQ4 0 0 (windG4 hh)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=acc
 simp only[EdgeRate70.due,windQ4] at pay
 have pp:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr ld
 have hl:=Int.cast_le (R:=ℚ).mpr (show (4:ℤ)<=h by omega)
 push_cast at pp dd hl
 linarith only[pp,dd,hl,bc,bb,cap,ii,iv,ik,ir,ie,iw,ig]
theorem wind8 (ac:EdgeLedger70 x h H y m db dp fund) (o:WindLedger78 x h m db dp fund)
 (hh:h=8) : EdgeWind8 x db dp fund:=by
 refine ⟨o.tri,?_⟩
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,cash,z,acc,bc,ld,bb,cap,pay⟩:=o.due windQ8 1 4 (windG8 hh)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=acc
 simp only[EdgeRate70.due,windQ8] at pay
 have pp:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr ld
 have hl:=Int.cast_le (R:=ℚ).mpr (show (8:ℤ)<=h by omega)
 push_cast at pp dd hl
 linarith only[pp,dd,hl,bc,bb,cap,ii,iv,ik,ir,ie,iw,ig]
theorem wind15 (ac:EdgeLedger70 x h H y m db dp fund) (o:WindLedger78 x h m db dp fund)
 (hh:h=16) (hm:20*m<=40+11*y): EdgeWind15 x db dp fund:=by
 refine ⟨o.tri,?_⟩
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,cash,z,acc,bc,ld,bb,cap,pay⟩:=o.due windQ15 0 0 (windG15 hh)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=acc
 simp only[EdgeRate70.due,windQ15] at pay
 have pp:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr ld
 have hl:=Int.cast_le (R:=ℚ).mpr (show (16:ℤ)<=h by omega)
 push_cast at pp dd hl
 have hmq:=Int.cast_le (R:=ℚ).mpr hm
 push_cast at hmq
 linarith only[pp,dd,hl,bc,bb,cap,ii,iv,ik,ir,ie,iw,ig,hmq,ac.yd]
theorem wind16 (ac:EdgeLedger70 x h H y m db dp fund) (o:WindLedger78 x h m db dp fund)
 (hh:h=16) (hm:3*m<=4550+y): EdgeWind16 x db dp fund:=by
 refine ⟨o.tri,?_⟩
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,cash,z,acc,bc,ld,bb,cap,pay⟩:=o.due windQ16 3 12 (windG16 hh)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=acc
 simp only[EdgeRate70.due,windQ16] at pay
 have pp:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr ld
 have hl:=Int.cast_le (R:=ℚ).mpr (show (16:ℤ)<=h by omega)
 push_cast at pp dd hl
 have hmq:=Int.cast_le (R:=ℚ).mpr hm
 push_cast at hmq
 linarith only[pp,dd,hl,bc,bb,cap,ii,iv,ik,ir,ie,iw,ig,hmq,ac.yd]
theorem wind64 (ac:EdgeLedger70 x h H y m db dp fund) (o:WindLedger78 x h m db dp fund)
 (hh:h=64 ∨ h=128 ∨ 256<=h) : EdgeWind64 x db dp fund:=by
 refine ⟨o.tri,?_⟩
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,cash,z,acc,bc,ld,bb,cap,pay⟩:=o.due windQ64 1 4 (windG64 hh)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=acc
 simp only[EdgeRate70.due,windQ64] at pay
 have pp:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr ld
 have hl:=Int.cast_le (R:=ℚ).mpr (show (64:ℤ)<=h by omega)
 push_cast at pp dd hl
 linarith only[pp,dd,hl,bc,bb,cap,ii,iv,ik,ir,ie,iw,ig]
theorem wind32 (ac:EdgeLedger70 x h H y m db dp fund) (o:WindLedger78 x h m db dp fund)
 (hh:h=32) : EdgeWind32 x db dp fund:=by
 refine ⟨o.tri,?_⟩
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,cash,z,acc,bc,ld,bb,cap,pay⟩:=o.due windQ32 1 4 (windG32 hh)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=acc
 simp only[EdgeRate70.due,windQ32] at pay
 have pp:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr ld
 have hl:=Int.cast_le (R:=ℚ).mpr (show (32:ℤ)<=h by omega)
 push_cast at pp dd hl
 linarith only[pp,dd,hl,bc,bb,cap,ii,iv,ik,ir,ie,iw,ig]
theorem wind33 (ac:EdgeLedger70 x h H y m db dp fund) (o:WindLedger78 x h m db dp fund)
 (hh:h=32) : EdgeWind33 x db dp fund:=by
 refine ⟨o.tri,?_⟩
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,cash,z,acc,bc,ld,bb,cap,pay⟩:=o.due windQ33 1 3 (windG33 hh)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=acc
 simp only[EdgeRate70.due,windQ33] at pay
 have pp:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr ld
 have hl:=Int.cast_le (R:=ℚ).mpr (show (32:ℤ)<=h by omega)
 push_cast at pp dd hl
 linarith only[pp,dd,hl,bc,bb,cap,ii,iv,ik,ir,ie,iw,ig]
theorem wind17 (ac:EdgeLedger70 x h H y m db dp fund) (o:WindLedger78 x h m db dp fund)
 (hh:h=16) (hm:20*m<=0+11*y): EdgeWind17 x db dp fund:=by
 refine ⟨o.tri,?_⟩
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,cash,z,acc,bc,ld,bb,cap,pay⟩:=o.due windQ17 1 3 (windG17 hh)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=acc
 simp only[EdgeRate70.due,windQ17] at pay
 have pp:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr ld
 have hl:=Int.cast_le (R:=ℚ).mpr (show (16:ℤ)<=h by omega)
 push_cast at pp dd hl
 have hmq:=Int.cast_le (R:=ℚ).mpr hm
 push_cast at hmq
 linarith only[pp,dd,hl,bc,bb,cap,ii,iv,ik,ir,ie,iw,ig,hmq,ac.yd]
theorem wind128 (ac:EdgeLedger70 x h H y m db dp fund) (o:WindLedger78 x h m db dp fund)
 (hh:h=128) : EdgeWind128 x db dp fund:=by
 refine ⟨o.tri,?_⟩
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,cash,z,acc,bc,ld,bb,cap,pay⟩:=o.due windQ128 1 4 (windG128 hh)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=acc
 simp only[EdgeRate70.due,windQ128] at pay
 have pp:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr ld
 have hl:=Int.cast_le (R:=ℚ).mpr (show (128:ℤ)<=h by omega)
 push_cast at pp dd hl
 linarith only[pp,dd,hl,bc,bb,cap,ii,iv,ik,ir,ie,iw,ig]
end ProximityPrize.SubmissionBinaryLower.T60

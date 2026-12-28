import ProximityPrize.SubmissionBinaryLower.IntSum75
import ProximityPrize.SubmissionBinaryLower.TEdgeLedger70
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 15500000
set_option maxRecDepth 16000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def u6w:EdgeRate70:=⟨1,4,0,-3,4,-7,2,0,2,1⟩
theorem z6N {h:ℤ} (hh:h=8): u6w.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,am,ak,ao,ai,al,aj⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6w,if_neg hg]
  clear * - t0 t2 t5 t6 t7 t9 a7 t11 t13 t14 t15 a8 ai al aj
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,am,ak,ao,ai,al,aj,ap,a9,ab,av,t27,aq⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6w,if_pos hg]
  clear * - t0 t2 t6 t9 a7 t11 t13 a9
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,am,ak,ao,ai,al,aj,ap,a9,ab,av,t27,aq,t29,aw⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6w,if_pos hg]
  clear * - t0 t1 t2 t5 t7 t8 t9 a7 t13 t15 a8 am a9 ab t27 aq aw
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,am,ak,ao,ai,al,aj,ap,a9,ab,av,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6w,if_pos hg]
  clear * - t0 t1 t2 t4 t7 t8 t9 a7 t11 t13 t14 t15 a8 ak a9 ab t27
  grind -ring
def u6x:EdgeRate70:=⟨1,4,-1,-3,4,-8,2,0,2,1⟩
theorem z6O {h:ℤ} (hh:h=8): u6x.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,aq,aj,ap,ai,ao,al⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6x,if_neg hg]
  clear * - t0 t2 t4 t5 t6 t7 t9 a7 t11 t12 t13 t14 t15 a8 ai
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,aq,aj,ap,ai,ao,al,ak,a9,ab,am,t27,av⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6x,if_pos hg]
  clear * - t0 t2 t4 t6 t9 a7 t11 t13 a9
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,aq,aj,ap,ai,ao,al,ak,a9,ab,am,t27,av,t29,aw⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6x,if_pos hg]
  clear * - t0 t1 t2 t4 t5 t7 t8 t9 a7 t12 t13 t14 t15 a8 a9 ab am t27 av aw
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,aq,aj,ap,ai,ao,al,ak,a9,ab,am,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6x,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 a7 t11 t12 t13 t14 t15 a8 aj ak a9 ab t27
  grind -ring
def u6y:EdgeRate70:=⟨1,4,-1,-3,4,-7,2,0,2,1⟩
theorem z6P {h:ℤ} (hh:h=8): u6y.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,al,aj,aq,ai,ak,ao⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6y,if_neg hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t9 a7 t11 t12 t13 t14 t15 a8 ai ak
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,al,aj,aq,ai,ak,ao,am,a9,ab,ap,t27,av⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6y,if_pos hg]
  clear * - t0 t2 t4 t6 t9 a7 t11 t13 a9
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,al,aj,aq,ai,ak,ao,am,a9,ab,ap,t27,av,aw,aA⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6y,if_pos hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t8 t9 a7 t12 t13 t15 a8 al a9 ab ap t27 av aw aA
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,al,aj,aq,ai,ak,ao,am,a9,ab,ap,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6y,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 a7 t11 t12 t13 t15 a8 aj am a9 ab t27
  grind -ring
def u6z:EdgeRate70:=⟨1,4,-1,-3,4,-7,2,0,2,1⟩
theorem z6Q {h:ℤ} (hh:h=8): u6z.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,aq,ak,ap,ai,am,aj⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6z,if_neg hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t9 a7 t11 t12 t13 t14 t15 a8 ai am aj
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,aq,ak,ap,ai,am,aj,ao,a9,ab,al,t27,av⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6z,if_pos hg]
  clear * - t0 t2 t4 t6 t9 a7 t11 t13 a9
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,aq,ak,ap,ai,am,aj,ao,a9,ab,al,t27,av,t29,aw⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6z,if_pos hg]
  clear * - t0 t2 t4 t5 t7 t8 a7 t12 t13 t14 t15 a8 a9 ab al t27 av aw
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,aq,ak,ap,ai,am,aj,ao,a9,ab,al,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6z,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 a7 t11 t12 t13 t15 a8 ak ao a9 ab al t27
  grind -ring
def u60:EdgeRate70:=⟨1,4,-4,-3,4,-8,2,3,2,1⟩
theorem z6R {h:ℤ} (hh:h=8): u60.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,ak,aj,aq,ai,ap,am⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u60,if_neg hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t9 a7 t11 t12 t13 t14 t15 a8 ak ai
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,ak,aj,aq,ai,ap,am,al,a9,ab,ao,t27,av⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u60,if_pos hg]
  clear * - t0 t2 t4 t6 t9 a7 t11 t13 a9
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,ak,aj,aq,ai,ap,am,al,a9,ab,ao,t27,av,t29,aw⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u60,if_pos hg]
  clear * - t0 t2 t3 t4 t5 t6 t7 t8 a7 t12 t13 t14 t15 a8 a9 ab ao t27 aw
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,ak,aj,aq,ai,ap,am,al,a9,ab,ao,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u60,if_pos hg]
  clear * - t0 t1 t2 t4 t7 t8 t9 a7 t11 t12 t13 t14 t15 a8 aj al a9 ab t27
  grind -ring
def u61:EdgeRate70:=⟨0,30,-18,-18,12,-38,12,0,9,3⟩
theorem z6S {h:ℤ} (hh:h=8): u61.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,al,ak,ap,ai,ao,aj⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u61,if_neg hg]
  clear * - t0 t2 t4 t5 t6 t7 t9 a7 t11 t12 t13 t14 t15 a8 ai aj pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,al,ak,ap,ai,ao,aj,am,a9,ab,aq,t27,av⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u61,if_pos hg]
  clear * - t0 t2 t4 t9 a7 t11 t13 a9 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,al,ak,ap,ai,ao,aj,am,a9,ab,aq,t27,av,t29,aB⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u61,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 a7 t12 t13 t15 a8 al a9 ab aq t27 av aB pos floor
  have aw:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear * - t0 t1 t2;omega
  have aA:e=0\/e=1:=by clear * - t3 t4;omega
  rcases aw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases aA with rfl|rfl <;> omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,al,ak,ap,ai,ao,aj,am,a9,ab,aq,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u61,if_pos hg]
  clear * - t0 t1 t2 t4 t7 t8 t9 a7 t11 t12 t13 t15 a8 ak am a9 ab t27 pos floor
  grind -ring
def u62:EdgeRate70:=⟨1,4,0,-3,1,-9,2,2,2,1⟩
theorem z6T {h:ℤ} (hh:h=16): u62.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,am,ak,ap,ai,al,aj⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u62,if_neg hg]
  clear * - t0 t2 t5 t6 t7 t9 a7 t11 t13 t14 t15 a8 ai al aj
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,am,ak,ap,ai,al,aj,ao,a9,ab,aq,t27,av⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u62,if_pos hg]
  clear * - t0 t2 t3 t6 t9 a7 t11 t13 a9
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,am,ak,ap,ai,al,aj,ao,a9,ab,aq,t27,av,t29,aw⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u62,if_pos hg]
  clear * - t0 t2 t5 t7 t8 t9 a7 t13 t14 a8 am a9 ab t27 aw
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,am,ak,ap,ai,al,aj,ao,a9,ab,aq,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u62,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t7 t8 t9 a7 t11 t12 t13 t14 t15 a8 ak ao a9 ab t27
  grind -ring
def u63:EdgeRate70:=⟨0,39,-38,-24,0,-44,16,75,12,2⟩
theorem z6U {h:ℤ} (hh:h=16): u63.Good72 4 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,al,ak,ao,ai,am,aj⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u63,if_neg hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t9 a7 t11 t12 t13 t14 t15 a8 ai aj pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,al,ak,ao,ai,am,aj,aq,a9,ab,ap,t27,aA⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u63,if_pos hg]
  clear * - t0 t2 t3 t9 a7 t11 t13 a9 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,al,ak,ao,ai,am,aj,aq,a9,ab,ap,t27,aA,t29,aB⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u63,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 a7 t13 t14 t15 a8 al a9 ab ap t27 aB pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,al,ak,ao,ai,am,aj,aq,a9,ab,ap,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u63,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 a7 t11 t12 t13 t14 t15 a8 ak a9 ab t27 pos floor
  have av:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear * - t0 t1 t2;omega
  have aw:e=0\/e=1:=by clear * - t3 t4;omega
  rcases av with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases aw with rfl|rfl <;> omega
def u66:EdgeRate70:=⟨0,39,-36,-24,0,-47,16,73,12,4⟩
theorem z6V {h:ℤ} (hh:h=16): u66.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,al,ak,ao,ai,am,aj⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u66,if_neg hg]
  clear * - t0 t2 t4 t5 t6 t9 a7 t11 t12 t13 t14 t15 a8 ai aj pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,al,ak,ao,ai,am,aj,aq,a9,ab,ap,t27,aA⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u66,if_pos hg]
  clear * - t0 t2 t3 t9 a7 t11 t13 a9 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,al,ak,ao,ai,am,aj,aq,a9,ab,ap,t27,aA,t29,aB⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u66,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 a7 t13 t14 a8 al a9 ab ap t27 aB pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,al,ak,ao,ai,am,aj,aq,a9,ab,ap,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u66,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 a7 t11 t12 t13 t14 t15 a8 ak a9 ab t27 pos floor
  have av:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear * - t0 t1 t2;omega
  have aw:e=0\/e=1:=by clear * - t3 t4;omega
  rcases av with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases aw with rfl|rfl <;> omega
def u67:EdgeRate70:=⟨0,50,-50,-30,17,-61,20,40,15,4⟩
theorem z6W {h:ℤ} (hh:h=16): u67.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,ao,ak,am,ai,al,aj⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u67,if_neg hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t9 a7 t11 t12 t13 t14 t15 a8 am ai al aj pos floor
  grind -ring
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,ao,ak,am,ai,al,aj,aq,a9,ab,ap,t27,av⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u67,if_pos hg]
  clear * - t0 t2 t4 t9 a7 t11 t13 a9 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,ao,ak,am,ai,al,aj,aq,a9,ab,ap,t27,av,t29,aB⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u67,if_pos hg]
  clear * - t0 t2 t4 t5 t7 t8 a7 t12 t13 t15 a8 ao a9 ab ap t27 av aB pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,ao,ak,am,ai,al,aj,aq,a9,ab,ap,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u67,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 a7 t11 t13 t15 a8 ak a9 ab t27 pos floor
  have aw:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear * - t0 t1 t2;omega
  have aA:e=0\/e=1:=by clear * - t3 t4;omega
  rcases aw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases aA with rfl|rfl <;> omega
def u68:EdgeRate70:=⟨0,107,-107,-63,66,-129,42,0,32,8⟩
theorem z6X {h:ℤ} (hh:h=16): u68.Good72 2 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,ab,al,ao,aj,am,ak⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u68,if_neg hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t9 a7 t11 t12 t13 t14 t15 a8 ab aj ak pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,ab,al,ao,aj,am,ak,ap,a9,ai,av,t27,aq⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u68,if_pos hg]
  clear * - t0 t2 t4 t9 a7 t11 t13 a9 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,ab,al,ao,aj,am,ak,ap,a9,ai,av,t27,aq,t29,aw⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u68,if_pos hg]
  clear * - t0 t2 t4 t5 t7 t8 t9 a7 t12 t13 t15 a8 ab a9 ai t27 aq aw pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,ab,al,ao,aj,am,ak,ap,a9,ai,av,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u68,if_pos hg]
  clear * - t0 t1 t2 t4 t7 t8 t9 a7 t11 t13 t15 a8 al a9 ai t27 pos floor
  grind -ring
def u69:EdgeRate70:=⟨1,54,-51,-33,44,-67,22,47,17,4⟩
theorem z6Y {h:ℤ} (hh:h=32): u69.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,am,ak,ao,ai,al,aj⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u69,if_neg hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t9 a7 t11 t12 t13 t14 t15 a8 ai al aj pos floor
  grind -ring
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,am,ak,ao,ai,al,aj,ap,a9,ab,av,t27,aq⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u69,if_pos hg]
  clear * - t0 t2 t4 t6 t9 a7 t11 t13 a9 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,am,ak,ao,ai,al,aj,ap,a9,ab,av,t27,aq,t29,aw⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u69,if_pos hg]
  clear * - t0 t2 t3 t4 t5 t6 t7 t8 t9 a7 t12 t13 t15 a8 am a9 ab t27 aq aw pos floor
  grind -ring
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,am,ak,ao,ai,al,aj,ap,a9,ab,av,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u69,if_pos hg]
  clear * - t0 t1 t2 t4 t7 t8 t9 a7 t11 t12 t13 t15 a8 ak a9 ab t27 pos floor
  grind -ring
def u6q:EdgeRate70:=⟨1,49,-43,-30,40,-61,20,26,15,3⟩
theorem z6Z {h:ℤ} (hh:h=64): u6q.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,aj,ao,av,al,aq,am⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6q,if_neg hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t9 a7 t11 t12 t13 t14 t15 a8 aj al am pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,aj,ao,av,al,aq,am,ap,a9,ak,aw,t27,aA⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6q,if_pos hg]
  clear * - t0 t2 t4 t6 t9 a7 t11 t13 a9 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,aj,ao,av,al,aq,am,ap,a9,ak,aw,t27,aA,t29,aB⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6q,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t8 a7 t12 t13 a8 aj a9 ak aw t27 aB pos floor
  have ab:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear * - t0 t1 t2;omega
  have ai:e=0\/e=1:=by clear * - t3 t4;omega
  rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases ai with rfl|rfl <;> omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,aj,ao,av,al,aq,am,ap,a9,ak,aw,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6q,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 a7 t11 t13 t15 a8 ao ap a9 ak t27 pos floor
  have ab:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear * - t0 t1 t2;omega
  have ai:e=0\/e=1:=by clear * - t3 t4;omega
  rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases ai with rfl|rfl <;> first|omega|(by_cases hk74:k<=166 <;> omega)|grind -ring
def u6t:EdgeRate70:=⟨0,45,-36,-27,18,-55,18,9,14,3⟩
theorem z70 {h:ℤ} (hh:h=128): u6t.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,al,ak,ap,ai,ao,aj⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6t,if_neg hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t9 a7 t11 t12 t13 t14 t15 a8 ai aj pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,al,ak,ap,ai,ao,aj,am,a9,ab,av,t27,aA⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6t,if_pos hg]
  clear * - t0 t2 t4 t9 a7 t11 t13 a9 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,al,ak,ap,ai,ao,aj,am,a9,ab,av,t27,aA,t29,aB⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6t,if_pos hg]
  clear * - t0 t2 t3 t4 t5 t7 t8 t9 a7 t12 t13 t15 a8 al a9 ab t27 aB pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,al,ak,ap,ai,ao,aj,am,a9,ab,av,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6t,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 a7 t11 t12 t13 t14 t15 a8 ak am a9 ab t27 pos floor
  have aq:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear * - t0 t1 t2;omega
  have aw:e=0\/e=1:=by clear * - t3 t4;omega
  rcases aq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases aw with rfl|rfl <;> omega
def u6u:EdgeRate70:=⟨0,50,-30,-30,20,-56,20,0,15,4⟩
theorem z71 {h:ℤ} (hh:h=128): u6u.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,aj,ao,av,al,aq,am⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6u,if_neg hg]
  clear * - t0 t2 t4 t5 t6 t7 t9 a7 t11 t12 t13 t14 t15 a8 aj al am pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,aj,ao,av,al,aq,am,ap,a9,ak,aw,t27,aA⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6u,if_pos hg]
  clear * - t0 t2 t4 t9 a7 t11 t13 a9 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,aj,ao,av,al,aq,am,ap,a9,ak,aw,t27,aA,t29,aB⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6u,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 a7 t12 t13 t15 a8 aj a9 ak aw t27 aB pos floor
  have ab:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear * - t0 t1 t2;omega
  have ai:e=0\/e=1:=by clear * - t3 t4;omega
  rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases ai with rfl|rfl <;> omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,aj,ao,av,al,aq,am,ap,a9,ak,aw,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6u,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 a7 t11 t12 t13 t15 a8 ao ap a9 ak t27 pos floor
  have ab:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear * - t0 t1 t2;omega
  have ai:e=0\/e=1:=by clear * - t3 t4;omega
  rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases ai with rfl|rfl <;> omega
def u6v:EdgeRate70:=⟨0,35,-33,-21,0,-43,14,26,11,2⟩
theorem z72 {h:ℤ} (hh:h=256): u6v.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,am,ak,al,ai,ao,aj⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6v,if_neg hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t9 a7 t11 t12 t13 t14 t15 a8 al ai aj pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,am,ak,al,ai,ao,aj,aq,a9,ab,ap,t27,av⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6v,if_pos hg]
  clear * - t0 t2 t4 t9 a7 t11 t13 a9 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,am,ak,al,ai,ao,aj,aq,a9,ab,ap,t27,av,t29,aB⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6v,if_pos hg]
  clear * - t0 t1 t2 t4 t5 t7 t8 t9 a7 t12 t13 t14 t15 a8 am a9 ab t27 av aB pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,am,ak,al,ai,ao,aj,aq,a9,ab,ap,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6v,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 a7 t11 t13 t15 a8 ak a9 ab ap t27 pos floor
  have aw:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear * - t0 t1 t2;omega
  have aA:e=0\/e=1:=by clear * - t3 t4;omega
  rcases aw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases aA with rfl|rfl <;> omega
def u6r:EdgeRate70:=⟨716,4708,-4708,-3222,716,-4708,2148,4708,1611,358⟩
theorem z73 {h:ℤ} (hh:h=64): u6r.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,am,ak,ap,ai,al,aj⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6r,if_neg hg]
  clear * - t0 t2 t4 t5 t6 t7 t9 a7 t11 t12 t13 t14 t15 a8 ai al aj
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,am,ak,ap,ai,al,aj,ao,a9,ab,aq,t27,aA⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6r,if_pos hg]
  clear * - t0 t2 t6 t9 a7 t11 t13 a9
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,am,ak,ap,ai,al,aj,ao,a9,ab,aq,t27,aA,t29,aB⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6r,if_pos hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t8 t9 a7 t13 t14 a8 am a9 ab aq t27 aB
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,am,ak,ap,ai,al,aj,ao,a9,ab,aq,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6r,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 a7 t11 t12 t13 t14 t15 a8 ak ao a9 ab t27
  have av:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear * - t0 t1 t2;omega
  have aw:e=0\/e=1:=by clear * - t3 t4;omega
  rcases av with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases aw with rfl|rfl <;> first|omega|grind -ring
def u6s:EdgeRate70:=⟨8188,54188,-62376,-36846,81699,-124752,24564,0,18423,4094⟩
theorem z74 {h:ℤ} (hh:h=64): u6s.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,aq,am,ap,ak,ao,al⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6s,if_neg hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t9 a7 t11 t12 t13 t14 t15 a8 ap ak ao al
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,aq,am,ap,ak,ao,al,av,a9,aj,aw,t27,aA⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6s,if_pos hg]
  clear * - t0 t2 t4 t6 t9 a7 t11 t13 a9
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,aq,am,ap,ak,ao,al,av,a9,aj,aw,t27,aA,t29,aB⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6s,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t8 a7 t12 t13 t14 t15 a8 aq a9 aj aw t27 aB
  have ab:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear * - t0 t1 t2;omega
  have ai:e=0\/e=1:=by clear * - t3 t4;omega
  rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases ai with rfl|rfl <;> first|omega|grind -ring
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,aq,am,ap,ak,ao,al,av,a9,aj,aw,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,u6s,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 a7 t11 t13 a8 am av a9 aj t27
  have ab:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear * - t0 t1 t2;omega
  have ai:e=0\/e=1:=by clear * - t3 t4;omega
  rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases ai with rfl|rfl <;> first|omega|grind -ring
theorem kCq {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=32/\y<=18560/\3*m<=17408+1*y)) :
 6*db+5*dp<=(x 10/2)+4*x_C x-3*x_B x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+xKB x/4)+((6*(x 18-x 19)+xKB x)/8)/\
 6*db+5*dp<=(x 10/2)+4*x_C x-xKB x-3*x_B x+4*(x 4+x 5)-8*x 6-16*(1)+2*((x 18-x 19)/2+xKB x/4)+((6*(x 18-x 19)+xKB x)/8)/\
 6*db+5*dp<=(x 10/2)+4*x_C x-xKB x-3*x_B x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+xKB x/4)+((6*(x 18-x 19)+xKB x)/8):=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 refine ⟨?_,?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6w 0 (z6N (by omega))
  simp only[EdgeRate70.due,u6w] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  push_cast at cap ds
  linear_combination cap+(1/2)*acct.ik+(4)*acct.ir - (3)*acct.ig+(4)*acct.ii - (7)*acct.iv+(2)*ds+(1/2)*acct.ic+(1/8)*bcap
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6x 0 (z6O (by omega))
  simp only[EdgeRate70.due,u6x] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  push_cast at cap ds
  linear_combination cap+(1/2)*acct.ik+(4)*acct.ir - acct.ie - (3)*acct.ig+(4)*acct.ii - (8)*acct.iv+(2)*ds+(1/2)*acct.ic+(1/8)*bcap
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6y 0 (z6P (by omega))
  simp only[EdgeRate70.due,u6y] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  push_cast at cap ds
  linear_combination cap+(1/2)*acct.ik+(4)*acct.ir - acct.ie - (3)*acct.ig+(4)*acct.ii - (7)*acct.iv+(2)*ds+(1/2)*acct.ic+(1/8)*bcap
theorem kCr {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=32/\18624<=y)) :
 6*db+5*dp<=(x 10/2)+4*x_C x-xKB x-3*x_B x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+xKB x/4)+((6*(x 18-x 19)+xKB x)/8)/\
 6*db+5*dp<=(x 10/2)+4*x_C x-4*xKB x-3*x_B x+4*(x 4+x 5)-8*x 6-16*(1)+3*xKB x+2*((x 18-x 19)/2+xKB x/4)+((6*(x 18-x 19)+xKB x)/8)/\
 30*db+30*dp<=30*x_C x-18*xKB x-18*x_B x+12*(x 4+x 5)-38*x 6-96*(1)+9*((x 18-x 19)/2+xKB x/4)+3*((6*(x 18-x 19)+xKB x)/8)+fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at fee
 refine ⟨?_,?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6z 0 (z6Q (by omega))
  simp only[EdgeRate70.due,u6z] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  push_cast at cap ds
  linear_combination cap+(1/2)*acct.ik+(4)*acct.ir - acct.ie - (3)*acct.ig+(4)*acct.ii - (7)*acct.iv+(2)*ds+(1/2)*acct.ic+(1/8)*bcap
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u60 0 (z6R (by omega))
  simp only[EdgeRate70.due,u60] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  push_cast at cap ds
  linear_combination cap+(1/2)*acct.ik+(4)*acct.ir - (4)*acct.ie - (3)*acct.ig+(4)*acct.ii - (8)*acct.iv+(2)*ds+(3)*fee+(3)*yd+(1/2)*acct.ic+(1/8)*bcap
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u61 1 (z6S (by omega))
  simp only[EdgeRate70.due,u61] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  push_cast at cap ds
  linear_combination cap+(30)*acct.ir - (18)*acct.ie - (18)*acct.ig+(12)*acct.ii - (38)*acct.iv+(12)*ds+(9/4)*acct.ic+(3/8)*bcap+refund
theorem kCs {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64/\2560<=y/\y<=9344/\20*m<=0+11*y)) :
 6*db+5*dp<=(x 10/2)+4*x_C x-3*x_B x+(x 4+x 5)-9*x 6-32*(1)+2*(11*xKB x/20)+2*((x 18-x 19)/2+xKB x/4)+((6*(x 18-x 19)+xKB x)/8)/\
 39*db+39*dp<=39*x_C x-38*xKB x-24*x_B x-44*x 6-256*(1)+75*(11*xKB x/20)+12*((x 18-x 19)/2+xKB x/4)+2*((6*(x 18-x 19)+xKB x)/8)+4*fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u62 0 (z6T (by omega))
  simp only[EdgeRate70.due,u62] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cap ds
  linear_combination cap+(1/2)*acct.ik+(4)*acct.ir - (3)*acct.ig+acct.ii - (9)*acct.iv+(2)*ds+(1/10)*fee+(11/10)*yd+(1/2)*acct.ic+(1/8)*bcap
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u63 4 (z6U (by omega))
  simp only[EdgeRate70.due,u63] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cap ds
  linear_combination cap+(39)*acct.ir - (38)*acct.ie - (24)*acct.ig - (44)*acct.iv+(16)*ds+(15/4)*fee+(165/4)*yd+(3)*acct.ic+(1/4)*bcap+(4)*refund
theorem kCt {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64/\9472<=y/\y<=11904/\25*m<=0+13*y)) :
 39*db+39*dp<=39*x_C x-36*xKB x-24*x_B x-47*x 6-256*(1)+73*(13*xKB x/25)+12*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8)+fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u66 1 (z6V (by omega))
  simp only[EdgeRate70.due,u66] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cap ds
  linear_combination cap+(39)*acct.ir - (36)*acct.ie - (24)*acct.ig - (47)*acct.iv+(16)*ds+(73/25)*fee+(949/25)*yd+(3)*acct.ic+(1/2)*bcap+refund
theorem kCu {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64/\12032<=y/\y<=14208/\255*m<=13056+128*y)) :
 50*db+50*dp<=50*x_C x-50*xKB x-30*x_B x+17*(x 4+x 5)-61*x 6-320*(1)+40*((13056+128*xKB x)/255)+15*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8)+fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u67 1 (z6W (by omega))
  simp only[EdgeRate70.due,u67] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cap ds
  linear_combination cap+(50)*acct.ir - (50)*acct.ie - (30)*acct.ig+(17)*acct.ii - (61)*acct.iv+(20)*ds+(8/51)*fee+(1024/51)*yd+(15/4)*acct.ic+(1/2)*bcap+refund
theorem kCv {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64/\14336<=y)) :
 107*db+107*dp<=107*x_C x-107*xKB x-63*x_B x+66*(x 4+x 5)-129*x 6-672*(1)+32*((x 18-x 19)/2+xKB x/4)+8*((6*(x 18-x 19)+xKB x)/8)+2*fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u68 2 (z6X (by omega))
  simp only[EdgeRate70.due,u68] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cap ds
  linear_combination cap+(107)*acct.ir - (107)*acct.ie - (63)*acct.ig+(66)*acct.ii - (129)*acct.iv+(42)*ds+(8)*acct.ic+bcap+(2)*refund
theorem kCw {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=128/\256<=y/\y<=8192/\5*m<=400+2*y)) :
 56*db+55*dp<=(x 10/2)+54*x_C x-51*xKB x-33*x_B x+44*(x 4+x 5)-67*x 6-704*(1)+47*((400+2*xKB x)/5)+17*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8)+fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u69 1 (z6Y (by omega))
  simp only[EdgeRate70.due,u69] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  push_cast at cap ds
  linear_combination cap+(1/2)*acct.ik+(54)*acct.ir - (51)*acct.ie - (33)*acct.ig+(44)*acct.ii - (67)*acct.iv+(22)*ds+(47/5)*fee+(94/5)*yd+(17/4)*acct.ic+(1/2)*bcap+refund
theorem kCx {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=256/\512<=y/\y<=3584/\3*m<=0+1*y)) :
 51*db+50*dp<=(x 10/2)+49*x_C x-43*xKB x-30*x_B x+40*(x 4+x 5)-61*x 6-1280*(1)+26*(xKB x/3)+15*((x 18-x 19)/2+xKB x/4)+3*((6*(x 18-x 19)+xKB x)/8)+fund/\
 6140*db+5424*dp<=716*(x 10/2)+4708*x_C x-4708*xKB x-3222*x_B x+716*(x 4+x 5)-4708*x 6-137472*(1)+4708*(xKB x/3)+1611*((x 18-x 19)/2+xKB x/4)+358*((6*(x 18-x 19)+xKB x)/8):=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6q 1 (z6Z (by omega))
  simp only[EdgeRate70.due,u6q] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at cap ds
  linear_combination cap+(1/2)*acct.ik+(49)*acct.ir - (43)*acct.ie - (30)*acct.ig+(40)*acct.ii - (61)*acct.iv+(20)*ds+(26/3)*fee+(26/3)*yd+(15/4)*acct.ic+(3/8)*bcap+refund
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6r 0 (z73 (by omega))
  simp only[EdgeRate70.due,u6r] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at cap ds
  linear_combination cap+(358)*acct.ik+(4708)*acct.ir - (4708)*acct.ie - (3222)*acct.ig+(716)*acct.ii - (4708)*acct.iv+(2148)*ds+(4708/3)*fee+(4708/3)*yd+(1611/4)*acct.ic+(179/4)*bcap
theorem kCy {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=512/\1024<=y/\y<=3072/\8*m<=y-1016)) :
 45*db+45*dp<=45*x_C x-36*xKB x-27*x_B x+18*(x 4+x 5)-55*x 6-2304*(1)+9*((xKB x-1016)/8)+14*((x 18-x 19)/2+xKB x/4)+3*((6*(x 18-x 19)+xKB x)/8)+fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6t 1 (z70 (by omega))
  simp only[EdgeRate70.due,u6t] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  push_cast at cap ds
  linear_combination cap+(45)*acct.ir - (36)*acct.ie - (27)*acct.ig+(18)*acct.ii - (55)*acct.iv+(18)*ds+(9/8)*fee+(9/8)*yd+(7/2)*acct.ic+(3/8)*bcap+refund
theorem kCz {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=512/\4096<=y)) :
 50*db+50*dp<=50*x_C x-30*xKB x-30*x_B x+20*(x 4+x 5)-56*x 6-2560*(1)+15*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8)+fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6u 1 (z71 (by omega))
  simp only[EdgeRate70.due,u6u] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  push_cast at cap ds
  linear_combination cap+(50)*acct.ir - (30)*acct.ie - (30)*acct.ig+(20)*acct.ii - (56)*acct.iv+(20)*ds+(15/4)*acct.ic+(1/2)*bcap+refund
theorem kCA {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=1024/\2048<=y/\y<=2048/\1*m<=1+0*y)) :
 35*db+35*dp<=35*x_C x-33*xKB x-21*x_B x-43*x 6-3584*(1)+26*(1)+11*((x 18-x 19)/2+xKB x/4)+2*((6*(x 18-x 19)+xKB x)/8)+fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6v 1 (z72 (by omega))
  simp only[EdgeRate70.due,u6v] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  push_cast at cap ds
  linear_combination cap+(35)*acct.ir - (33)*acct.ie - (21)*acct.ig - (43)*acct.iv+(14)*ds+(26)*fee+(11/4)*acct.ic+(1/4)*bcap+refund
theorem kCB {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=256/\4096<=y)) :
 70564*db+62376*dp<=8188*(x 10/2)+54188*x_C x-62376*xKB x-36846*x_B x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+xKB x/4)+4094*((6*(x 18-x 19)+xKB x)/8):=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6s 0 (z74 (by omega))
  simp only[EdgeRate70.due,u6s] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at cap ds
  linear_combination cap+(4094)*acct.ik+(54188)*acct.ir - (62376)*acct.ie - (36846)*acct.ig+(81699)*acct.ii - (124752)*acct.iv+(24564)*ds+(18423/4)*acct.ic+(2047/4)*bcap
namespace G75E14z03
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 6))) (.branch 2 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 6))) (.neg (.var 9))))))) (.branch 4 (.leaf (.le (.num 0) (.var 3))) (.branch 5 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 6)) (.mulL (2) (.var 7))) (.mulL (-4) (.var 9))) (.neg (.var 10))))) (.leaf (.le (.num 0) (.var 1)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 2))) (.branch 8 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.add (.num 256) (.var 0)))))) (.branch 11 (.branch 10 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 3)) (.mulL (-2) (.var 5))) (.var 8))) (.le (.num 0) (.add (.add (.var 3) (.mulL (2) (.var 5))) (.neg (.var 8)))))) (.leaf (.le (.num 0) (.add (.neg (.num 1024)) (.var 4))))) (.branch 12 (.leaf (.le (.num 0) (.add (.var 3) (.neg (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2048)) (.var 4))) (.le (.num 0) (.add (.num 1024) (.neg (.var 4)))))))))) (.branch 19 (.branch 16 (.branch 14 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2048)) (.var 4))) (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.num 1280) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.le (.num 0) (.add (.add (.add (.neg (.num 2304)) (.var 7)) (.neg (.var 8))) (.var 10))))))) (.branch 15 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2048)) (.var 4))) (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.num 256) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.le (.num 0) (.add (.add (.add (.neg (.num 1280)) (.var 7)) (.neg (.var 8))) (.var 10))))))) (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 4))) (.var 8)) (.var 10))) (.le (.num 0) (.add (.add (.add (.var 1) (.mulL (2) (.var 4))) (.neg (.var 8))) (.neg (.var 10)))))))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.var 6) (.mulL (2) (.var 8))) (.mulL (-4) (.var 9))) (.neg (.var 10))))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-337148388) (.var 0))) (.mulL (-252861291) (.var 2))) (.mulL (-737218620) (.var 3))) (.mulL (505722582) (.var 4))) (.mulL (-1075959872) (.var 6))) (.mulL (-112382796) (.var 7))) (.mulL (-737218620) (.var 8))) (.mulL (1699202832) (.var 9))) (.mulL (-56191398) (.var 11))))) (.leaf (.alt (.le (.num 0) (.add (.num 664) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 665)) (.var 7)))))))) (.branch 22 (.branch 20 (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.neg (.num 1)) (.var 1))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.num 716) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 717)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.add (.num 358) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 359)) (.var 5))))))) (.branch 24 (.branch 23 (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.le (.num 0) (.add (.neg (.num 1)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 3)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 3)))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.add (.num 1330) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 1331)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 1331) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 1332)) (.var 10))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 13 (.sum 42 12 0x43852f60010870a5ec00a073bc1b406800000008221e24b6d6032528286600057e220780186c3f11902006b2d34c038a0c3cf201021c297b00781acb4d3008) (.step 13 (.sum 42 12 0x6b2d34c0381acb4d300894a0a1980010e14bd800421c297b0078000000082221c297b00295f8881e0061b0fc464080a0c3cf201a1e24b6d60301cef06d014) (.step 13 (.step 18 (.sum 43 12 0x512f4d2c04857e2207807a38b7495001000000008222bf1103c0102830f3c8040afc440f00321d8ac3a00439bd69a20281e24b6d60300d65a6980715f8881e00a) (.step 12 (.sum 42 12 0x94a0a1980007892db580c57e220780186c3f11902006b2d34c020a0c3cf2010073bc1b4060870a5ec01e000000020881acb4d300e21c297b00290e14bd8004) (.step 19 (.step 20 (.sum 13 6 0x205081e412405103480a) (.step 14 (.sum 12 2 0x81881c) (.step 14 (.sum 43 12 0x141879e403806b2d34c038000000041101acb4d300a8df7bbc60001e24b6d60300d65a6980f0bb8f1c5018035969a6010512f4d2c0a0afc440f0032bf1103c004) (.step 14 (.sum 43 12 0x6547c7100094ad33ea000057e220780f0afc440f01c035969a601c1e24b6d603072ad6da81200000000822141879e40201b98b2cc05057e220780515f8881e006) (.step 21 (.step 22 (.sum 42 13 0x32a3e3880281e24b6d60332a3e38802c8043b08000035969a601c0d65a69807c35969a6026afc440f00a8a0c3cf20105714badc0601acb4d300e000000020895f8881e013) (.step 23 (.sum 15 10 0x1c16502a60286010c0f282e50264068404180a) (.step 24 (.sum 43 12 0x35969a601c8e46207405000000004110a0c3cf20103956b6d40606547c710078ca8f8e2005035969a601c2bf1103c05c1e24b6d6031951f1c400252b4cfa8000) (.sum 42 11 0x5e9fe8602c1e24b6d60322a1810003032a3e388020a0c3cf2010000000020885e9fe8600457e220780b8f125b6b01857e220780681acb4d300e)))) (.sum 42 12 0xd65a6980701acb4d300e72ad6da804a010ec20000000000020887892db580c0d65a69809835969a601f2830f3c8043956b6d402aca8f8e200595c52eb7018)))))) (.step 21 (.sum 44 13 0x323d30ba0106ddaa896013872c9a5a026085f881f00edbb5512c02a3b0cd59000032a3e3880080000000282232a3e388004c2fd6b9d01425ade48b80c872c9a5a01e5488b6d201a) (.step 14 (.sum 12 2 0x81c818) (.step 14 (.sum 43 13 0x1acb4d301e2897a69602406b2d34c0380d65a698132897a69602a8df7bbc600006b2d34c0215f8881e002000000008220f125b6b0182830f3c80715222db48030bb8f1c5018) (.step 14 (.sum 43 12 0x15f8881e03c2bf1103c0700d65a69807000000008220f125b6b018ca8f8e2001057e220781306e62cb3014141879e402057e2207801872ad6da81252b4cfa8000) (.step 25 (.sum 42 12 0x1e24b6d60301acb4d300e0d65a69801035969a60320000000208835969a601c8da95718000a0c3cf2010bd29e788058f125b6b018ca8f8e200a9951f1c4012) (.sum 42 11 0x1b0acda70001e24b6d60301acb4d3032afc440f00aabf1103c01606b2d34c038a0c3cf201006b2d34c020000000082257e22078048f125b6b018))))))))) (.sum 44 12 0x56cd14701a57e220780062830f3c801006b2d34c00e000000020221e24b6d601e1e24b6d600c3c496dac0049102c0be0001e24b6d600a03fc6aa88081f951d74820))))
  h (by decide +kernel)
end G75E14z03
namespace G75E14z10
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 6))) (.neg (.var 9)))))) (.branch 3 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))) (.branch 4 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.var 6) (.var 7))))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.var 1))) (.branch 7 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.add (.num 256) (.var 0)))))) (.branch 9 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 3)) (.mulL (-2) (.var 5))) (.var 8))) (.le (.num 0) (.add (.add (.var 3) (.mulL (2) (.var 5))) (.neg (.var 8)))))) (.branch 10 (.leaf (.both (.le (.num 0) (.var 4)) (.le (.num 0) (.neg (.var 4))))) (.leaf (.le (.num 0) (.add (.add (.var 6) (.var 8)) (.neg (.var 10))))))))) (.branch 16 (.branch 13 (.branch 12 (.leaf (.alt (.le (.num 0) (.var 10)) (.le (.num 0) (.add (.var 7) (.var 10))))) (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.both (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.le (.num 0) (.neg (.var 10))))))) (.branch 14 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 10))) (.le (.num 0) (.neg (.var 10))))))) (.branch 15 (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 256)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 768)) (.var 7)) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.neg (.num 1024)) (.var 11))))))) (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 256)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.le (.num 0) (.add (.add (.add (.neg (.num 256)) (.var 7)) (.neg (.var 8))) (.var 10))))))))) (.branch 19 (.branch 17 (.leaf (.le (.num 0) (.var 2))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 2)) (.mulL (31) (.var 6))) (.mulL (-8) (.var 7))) (.mulL (4) (.var 10))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-329485405) (.var 0))) (.mulL (-247114054) (.var 1))) (.mulL (-13804954) (.var 2))) (.mulL (823237212) (.var 3))) (.mulL (494228106) (.var 4))) (.mulL (-847932684) (.var 6))) (.mulL (-823237217) (.var 8))) (.mulL (1000000000) (.var 9))) (.mulL (-55219813) (.var 11))))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 5)))) (.le (.num 0) (.var 5)))) (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.num 1)) (.var 5))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 14 (.step 19 (.step 12 (.sum 41 10 0x1049dcd6500018c446698403622334b8099d75528a02794536860004e8e31740e1d75528c0280d2a59a0401a54b3280c) (.sum 42 10 0x622334c2061888cd2e0261d75528c02806952cd02006952cca031dcd6500002000000020909d1c62e81cdc4a6e18000ebaa945013)) (.step 20 (.sum 13 4 0x408a012050806) (.step 12 (.sum 42 11 0x9d1c62e81c00000002090ebaa9450131d75528c029888cd308100000000a099dcd6500018c44669840a01a54b3280c01a54b340819453686000) (.step 21 (.sum 13 4 0x40240a9030811) (.sum 42 11 0x37129b86000622334c2041dcd6500002c44669840a81a54b3280c3aeaa51404c06952cd0200000000a09875d54a300a274718ba0700000000824))))) (.step 14 (.step 11 (.sum 41 12 0x4e8e31740777359400008ebaa9460141a54b3280c034a966810000000020931119a5c008ebaa945013c44669840b622334c20231119a61039e89ce55800) (.sum 42 12 0x9586cc5c00006952cd022622334c2071dcd6500002000000020916e381fc8163aeaa51404c1a54b3280c1d75528c029888cd2e004274718ba0384efe19c008)) (.step 14 (.step 19 (.step 12 (.sum 41 12 0x34a9668115b8e07f201b1119a5c04c9d1c62e80e00000004121d75528c0286952cd00387944e17000ee6b28000c06952cca031d75528a0264efe19c014) (.sum 42 12 0x13bf8670065888cd2e02600000002092a5194b30001d75528c02834a966801c06952cca03006952cd0223aeaa51404c9d1c62e80e6f4d8e62061dcd6500002)) (.step 20 (.sum 13 4 0x8142019008811) (.step 12 (.step 13 (.sum 41 12 0x3ca270b80006952cca0300d2a59a0456e381fc81a3aeaa51805622334b8010000000104834a966801c277f0ce00a274718ba039d75528a027dcd6500018) (.step 13 (.sum 13 4 0x40d40a104c810) (.step 13 (.sum 41 12 0x4123aeaa51404f7a6c731029888cd2e004034a9668115b8e07f2068ebaa9460149d1c62e80e1a54b3400e3d3ccf9600834a9665018e7e311a818) (.sum 42 13 0x824274718ba038c842fb300006952cca03075d54a300ade9b1cc40a04efe19c01a01a54b34088ebaa9450136f4d8e62041dcd65000180d2a59aa09834a966801c)))) (.sum 42 12 0x622334b801075d54a300a77359400008000000082406952cca032a5194b300013bf867006434a966801c3aeaa51404dbd36398818274718ba03806952cd022)))) (.step 15 (.sum 42 10 0xdc4a6e18001888cd308063aeaa51404c06952cd020622334b8011dcd6500002274718ba07875d54a300a06952cca0700000000824) (.step 15 (.step 11 (.sum 41 12 0x75d54a2809f735940000b1119a5c009e89ce55800c4466984040000000209034a9665039888cd3081ec44669840b274718ba0380d2a59a04075d54a300a) (.sum 42 12 0x209075d54a300a13bf8670020ebaa94501306952cca071888cd2e004622334c207a561b317000274718ba039dcd650000201a54b340896e381fc816)) (.step 19 (.step 12 (.sum 41 12 0xd2a59940e622334b809adc703f900c34a966801e4e8e317407000000020900d2a59a0447944e17000ee6b28000c1d75528c0289dfc338028ebaa945013) (.sum 42 12 0x1a54b3408aa5194b3000773594000081a54b3281c13bf8670065bd36398818274718ba03875d54a300a00000002091888cd2e0260d2a59a0078ebaa945013)) (.step 20 (.sum 13 4 0x40340a1022804) (.step 12 (.step 13 (.sum 41 12 0x75d54a2809f73594000631119a5c00800000008241a54b3400f06952cca0709dfc3380289d1c62e80eb71c0fe40d1e51385c0000d2a59a04475d54a300a) (.step 13 (.sum 13 4 0x41340a1034810) (.step 13 (.sum 41 12 0x7a799f2c01274718ba03adc703f90340000000824034a9668110d2a59a007b7a6c731029888cd2e0043aeaa518053aeaa51404dcfc62350301a54b3281c) (.sum 42 13 0x1a54b3281c1d75528c028c842fb3000de9b1cc40a034a966a826000000020904efe19c01a3aeaa51404ddcd65000180d2a59a00789d1c62e80e01a54b34089bd36398810)))) (.sum 42 12 0x2091bd3639881801a54b34088ebaa945013622334b80104efe19c0191d75528c02834a966801e06952cca072a5194b3000274718ba039dcd6500002)))))))))
  h (by decide +kernel)
end G75E14z10
namespace G75E14z13
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.var 10))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 7))) (.neg (.var 10))))))) (.branch 4 (.leaf (.le (.num 0) (.var 4))) (.branch 5 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 7)) (.mulL (2) (.var 8))) (.mulL (-4) (.var 10))) (.neg (.var 11))))) (.leaf (.le (.num 0) (.var 1)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 2))) (.branch 8 (.leaf (.le (.num 0) (.var 12))) (.leaf (.le (.num 0) (.add (.num 256) (.var 0)))))) (.branch 11 (.branch 10 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 4)) (.mulL (-2) (.var 6))) (.var 9))) (.le (.num 0) (.add (.add (.var 4) (.mulL (2) (.var 6))) (.neg (.var 9)))))) (.leaf (.le (.num 0) (.add (.neg (.num 1024)) (.var 5))))) (.branch 12 (.leaf (.le (.num 0) (.add (.var 4) (.neg (.var 10))))) (.leaf (.le (.num 0) (.add (.add (.num 1024) (.var 2)) (.neg (.var 5))))))))) (.branch 19 (.branch 16 (.branch 14 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2048)) (.var 5))) (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.num 1280) (.neg (.var 8))) (.var 9)) (.neg (.var 11)))) (.le (.num 0) (.add (.add (.add (.neg (.num 2304)) (.var 8)) (.neg (.var 9))) (.var 11))))))) (.branch 15 (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 5))) (.var 9)) (.var 11))) (.le (.num 0) (.add (.add (.add (.var 1) (.mulL (2) (.var 5))) (.neg (.var 9))) (.neg (.var 11)))))) (.leaf (.le (.num 0) (.add (.add (.add (.var 7) (.mulL (2) (.var 9))) (.mulL (-4) (.var 10))) (.neg (.var 11))))))) (.branch 17 (.leaf (.le (.num 0) (.var 3))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 3)) (.mulL (31) (.var 7))) (.mulL (-8) (.var 8))) (.mulL (4) (.var 11))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-329485405) (.var 0))) (.mulL (-247114054) (.var 2))) (.mulL (-13804954) (.var 3))) (.mulL (-176762789) (.var 4))) (.mulL (494228106) (.var 5))) (.mulL (-847932684) (.var 7))) (.mulL (-823237217) (.var 9))) (.mulL (1000000000) (.var 10))) (.mulL (-55219813) (.var 12)))))))) (.branch 22 (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.num 665) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 666)) (.var 8))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 358) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 359)) (.var 6))))))) (.branch 24 (.branch 23 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.le (.num 0) (.add (.neg (.num 1)) (.var 10)))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.add (.num 717) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 718)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 1330) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 1331)) (.var 11))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 19 (.step 20 (.sum 43 13 0x4455cfc200213a38c5d020622334c2070c446698405006952cd020622334c204c000000020902a24be9403075d54a300c44ade238028c154c42e0a00d2a5994071888cd30808) (.step 13 (.sum 43 13 0x31119a610260ebaa94603006952cca038c44669840574ab00cd80200d2a59a04000000002090c44669840e3055310b80453688b7e03415125f4a0184e8e3174081888cd30808) (.step 13 (.sum 43 13 0x74ab00cd802622334c204c0000000209182a9885c02054497d280631119a61014274718ba068c44669840e01a54b3280e00d2a59a040895bc4700503aeaa518061888cd30808) (.step 13 (.sum 43 13 0x31119a6101acf3eda95050934a9cbc03041d3bfe4071a56f71c80600000005048cb7f10f80124cd33c8c0e020e9e0102031119a6101126699e4602a4c7c06500a3118dee8810) (.sum 15 8 0x2010a0984053004e004206840e1014))))) (.step 21 (.step 22 (.step 13 (.sum 14 9 0x804207182cc0a880a2079813406a802) (.step 13 (.sum 42 12 0x4efe19c081617fde900c75d54a2e0688bb05c2002cd1b5986001888cd3081c000000060904e19e920143f371dde0184efe19780e622334c2029888cd3081e) (.step 13 (.step 23 (.sum 41 14 0x104806952cd0203aeaa518063c4aeef8051dcd650303994536860007735940c133b9aca060693a38c5d021dcd650002e7735940c052a24be940a834a966501c54497d2813) (.sum 15 10 0x80d0808a054c050c0e18045058e0b9409980a)) (.sum 41 14 0x240749700c1a54b3280e4e8e3174081d75528a07000000010484245d870131a54b3400d1d75528c0326cee7f400475d54a280a01b7cba4003134d8fa079091761c05406952cd022)))) (.step 24 (.step 23 (.step 13 (.sum 14 7 0x804202881c207901aa009830) (.step 13 (.sum 42 12 0x13867a48050fcdc77782c622334c202b346d661800622334c2071888cd3081e585ff7a4030000000182404efe19c0804efe19780e22ec1708009d75528b81a) (.step 13 (.sum 42 13 0xa892fa502c3aeaa51803139c47d70144e8e31740400d2a59a0200d2a599403bb9aca0002e00000004091888cd3081aca29b430001888cd3080a622334c2071888cd30826) (.sum 42 13 0x11f3a06080a277f0ce00684efe19780e830d14d2079d75528b81013252792000dcf42db00c04efe19c08800000018242122ec380629a4e5d200247ce8182070fcdc77782c)))) (.step 13 (.sum 14 7 0x81ca0b880a60c0804207901a) (.step 13 (.sum 42 12 0xcd1b59860004e19e92014622334c2029888cd3081c04efe19c081d75528b81a13bf865e039888cd3081e22ec17080b8fcdc77782c00000006091617fde900c) (.step 13 (.sum 14 8 0xe0b98042022830602901ac05181c) (.sum 41 13 0xebaa94500a13867a480d034a966808ac7ae3b005ca892fa502c1091761c043aeaa514070000000204806df2e90009d1c62e8083aeaa5180324c7c06503c34a966500e))))) (.step 25 (.sum 42 12 0x622334c20c854497d282c06952cca039888cd3080a274718ba04075d54a300c00000002091888cd3081c77359400012256f11c01401a54b340837129b86000) (.step 13 (.sum 42 13 0x13bf867020b808fa3c001dcd650c00200000006091d75528b81013bf865e039617fde90187735940c072582cc2001a7735940c078fcdc7778137e6e3bbc0a9dcd650300a) (.step 13 (.sum 42 12 0x92a51fc4000d7cce3d83001a54b340803aeaa5101c274718ba06875d54a30183c4aeef0010000000082415125f4a0b01a54b3280e0ebaa9440283aeaa5101e) (.step 13 (.sum 41 13 0x12ab616f0323aeaa5180c06952cca038be6e0bf060ee6b28001a00000004121dcd65000205d6558c00006952cd0202a24be9416274718ba04075d54a20143aeaa5101c) (.sum 42 13 0x6e7a16d8320000000409075d54a200a2a24be940b034a966500e93e06c780080e3a61e8004e8e3174041824b94781e034a96680886952cd001a3aeaa51806075d54a201c))))))) (.step 13 (.sum 42 13 0x1888cd3080a622334c207013bf867022585ff7a40601cbe2eb8046be671ec0684efe19c00875d54a2e041888cd3081e3f371dde058000000182413bf865e03ae143695002) (.step 13 (.sum 41 14 0xebaa9460303aeaa5100ad7cce3d81506952cd00213a38c5d034a43d7240021f2d1e300001a54b34089af99c7b0243aeaa5101e0d2a5994070000000209075d54a20392c16610016) (.step 13 (.sum 42 14 0x44ade23a04875d54a3018274718ba0403aeaa5101c0ebaa9440683aeaa5100a0ebaa9440981a54b3280e1d75527c0120a28b2500059c04184058000000082401a54b34082256f11d02a) (.sum 42 13 0x3972ad49802000000060911f3a06081c47ce81820284c949e480004efe19c0889dfc33801a2122ec380604efe19780e75d54a2e040fcdc777816830d14d2078dcf42db00c))))))
  h (by decide +kernel)
end G75E14z13
namespace G75E14z23
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 6))) (.branch 2 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 6))) (.neg (.var 9))))))) (.branch 4 (.leaf (.le (.num 0) (.var 3))) (.branch 5 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 6)) (.mulL (2) (.var 7))) (.mulL (-4) (.var 9))) (.neg (.var 10))))) (.leaf (.le (.num 0) (.var 1)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 2))) (.branch 8 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.add (.num 256) (.var 0)))))) (.branch 11 (.branch 10 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 3)) (.mulL (-2) (.var 5))) (.var 8))) (.le (.num 0) (.add (.add (.var 3) (.mulL (2) (.var 5))) (.neg (.var 8)))))) (.leaf (.le (.num 0) (.add (.neg (.num 1024)) (.var 4))))) (.branch 12 (.leaf (.le (.num 0) (.add (.var 3) (.neg (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2048)) (.var 4))) (.le (.num 0) (.add (.num 1024) (.neg (.var 4)))))))))) (.branch 19 (.branch 16 (.branch 14 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2048)) (.var 4))) (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.num 1280) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.le (.num 0) (.add (.add (.add (.neg (.num 2304)) (.var 7)) (.neg (.var 8))) (.var 10))))))) (.branch 15 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2048)) (.var 4))) (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.num 256) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.le (.num 0) (.add (.add (.add (.neg (.num 1280)) (.var 7)) (.neg (.var 8))) (.var 10))))))) (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 4))) (.var 8)) (.var 10))) (.le (.num 0) (.add (.add (.add (.var 1) (.mulL (2) (.var 4))) (.neg (.var 8))) (.neg (.var 10)))))))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.var 6) (.mulL (2) (.var 8))) (.mulL (-4) (.var 9))) (.neg (.var 10))))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-14617044) (.var 0))) (.mulL (-10962783) (.var 2))) (.mulL (-31962060) (.var 3))) (.mulL (21925566) (.var 4))) (.mulL (-47495000) (.var 6))) (.mulL (-4872348) (.var 7))) (.mulL (-31962060) (.var 8))) (.mulL (73668816) (.var 9))) (.mulL (-2436174) (.var 11))))) (.leaf (.alt (.le (.num 0) (.add (.num 664) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 665)) (.var 7)))))))) (.branch 22 (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.num 716) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 717)) (.var 8))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.num 358) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 359)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.neg (.num 1)) (.var 1))))))) (.branch 24 (.branch 23 (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.le (.num 0) (.add (.neg (.num 1)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 3)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 3)))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.add (.num 1330) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 1331)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 1)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 1))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 13 (.sum 37 12 0x94b13807176b2f0078962d2a040bb597800429d1d7c061be13a804028243203400000082279ecf300368b7068000bb5978014129627008) (.step 13 (.sum 37 12 0x94b1380414e8ebe030962d2a040bb5978004d16e0d00004a589c038df09d4034f3d9e6006000000411176b2f0028bb597803c141219014) (.step 13 (.step 18 (.sum 38 12 0x4a589c038f3d9e60063cf6798079406c6d014000000208b0e8d360023cf67980286f84ea0105c4c81801053a3af80c3cf6798021c2877e024) (.step 12 (.sum 37 12 0x79ecf300312c5a54080bb59780140000008222ed65e00f0504864060a7475f01812962700837c2750082ed65e0010252c4e01da2dc1a000) (.step 19 (.sum 13 6 0x104881a813405103c80a) (.step 14 (.sum 12 2 0x81881c) (.step 14 (.sum 38 12 0x208812962700a04a589c02053a3af80c04a589c038821b110183cf679801b1a4d0300004a589c078e143bf02679ecf300106f84ea01c) (.step 14 (.sum 38 12 0x208879ecf301ce71a0500004c928701404a589c03879ecf300a27c65040906f84ea0108c831a001079ecf301e14e8ebe030f3d9e6006) (.step 20 (.step 21 (.step 22 (.sum 38 13 0x252c4e01f3cf679804e320c6802c000000208a320c680261be13a804053a3af80c79ecf300a0252c4e01c5a96eb0000f19ffb018094b1380a812962700e) (.step 23 (.sum 15 10 0xc05502830084068c0f382c1010a0b980a2813) (.step 24 (.sum 38 12 0x46418d002853a3af80c00000020886f84ea0103cf67980b812962700e62b1424052320c68004e71a0500013e328203046418d0078252c4e01c) (.sum 37 11 0x14e8ebe031e7b3cc05c8c831a008094b138070ecb6880b0765b44008a7475f0180000004113cf6798068df09d4021805d00030)))) (.sum 40 13 0x98682fc02822d98920103aa3b4a01a4c3417e0132afb18c0008742a890142320c6800400000028222320c680085dc47b201e5dc47b202a1a2326d80c05ceec300e)) (.step 25 (.sum 38 12 0x14e8ebe030252c4e01f4f8ca0804a320c680163c67fec0616a5bac000000000208a7c65040281be13a8040252c4e032094b13807012962700e) (.sum 37 13 0x1d51da5016094b1380714e8ebe030252c4e0086f84ea010e143bf01404a589c0c8252c4e03c821b1101870a1df80904a589c0228a5ebc000000000822))))))))) (.sum 39 12 0xcc6986c00057a1e4a080a7475f00602c3d76808094b13801c53a3af80781e1b2580d14e8ebe00a00000040446f84ea00414e8ebe0023cf6798006))))
  h (by decide +kernel)
end G75E14z23
namespace G75E2z00
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 6))) (.neg (.var 9)))))) (.branch 3 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))) (.branch 4 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.var 6) (.var 7))))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.var 1))) (.branch 7 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.add (.num 8) (.var 0)))))) (.branch 9 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 3)) (.mulL (-2) (.var 5))) (.var 8))) (.le (.num 0) (.add (.add (.var 3) (.mulL (2) (.var 5))) (.neg (.var 8)))))) (.branch 10 (.leaf (.both (.le (.num 0) (.var 4)) (.le (.num 0) (.neg (.var 4))))) (.leaf (.le (.num 0) (.add (.add (.var 6) (.var 8)) (.neg (.var 10))))))))) (.branch 16 (.branch 13 (.branch 12 (.leaf (.alt (.le (.num 0) (.var 10)) (.le (.num 0) (.add (.var 7) (.var 10))))) (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.both (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.le (.num 0) (.neg (.var 10))))))) (.branch 14 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 10))) (.le (.num 0) (.neg (.var 10))))))) (.branch 15 (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 8)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 24)) (.var 7)) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.neg (.num 32)) (.var 11))))))) (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 8)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.le (.num 0) (.add (.add (.add (.neg (.num 8)) (.var 7)) (.neg (.var 8))) (.var 10))))))))) (.branch 19 (.branch 17 (.leaf (.le (.num 0) (.var 2))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 2)) (.mulL (31) (.var 6))) (.mulL (-8) (.var 7))) (.mulL (4) (.var 10))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-347293699) (.var 0))) (.mulL (-260470275) (.var 1))) (.mulL (-17584492) (.var 2))) (.mulL (884020322) (.var 3))) (.mulL (520940547) (.var 4))) (.mulL (-826471080) (.var 6))) (.mulL (-884020327) (.var 8))) (.mulL (1000000000) (.var 9))) (.mulL (-70337965) (.var 11))))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 5)))) (.le (.num 0) (.var 5)))) (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.num 1)) (.var 5))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 14 (.step 19 (.step 12 (.sum 41 10 0x34b1146700c0000000824c50bcaa0001f0cec0602843145ad01808628b6020ee6b28000c296690060734b1146204cf867601813) (.sum 42 10 0x296690060707c33b0180ad9bb7950000f867601813773594000080000000824696228c4098218a2d680c0218a2d8081a588a33818)) (.step 20 (.sum 13 4 0x4032011023028) (.step 12 (.sum 42 11 0x7c33b0180a29669006071a588a33810773594000618a179540000000000209008628b60200000000a098f86760181308628b5a0334b11467028) (.step 21 (.sum 13 4 0x40240a9030811) (.sum 42 11 0xf8676018132966900607366ede5400008628b5a0307c33b0180a0000000a09b4b1146702a00000002091a588a338100218a2d8081dcd6500002))))) (.step 14 (.step 11 (.sum 41 12 0x52cd200c073e19d80604c43145ad019c165420800ee6b280001696228c40134b11467039a588a3381600000004121f0cec0602b4b1146701008628b6020) (.sum 42 11 0x1a588a33816296690060387c33b0180a77359400008218a2d680c00000002090f867601813696228c401008628b6020d9bb7950001a588a3381c)) (.step 14 (.step 19 (.step 12 (.sum 41 12 0x324f44400a60ff9d6e019f0cec03027dcd6500018218a2d800e000000020904314584001a588a3102652cd200c0708628b5a03010c516c0447c33b0180a) (.sum 42 12 0x296690060387c33b0180a10c516c0071dcd650000208628b5a030649e8880190000000209008628b602298bfc128001a588a310267a273f8e060f867601813)) (.step 20 (.sum 13 4 0x8142045008806) (.step 13 (.step 12 (.sum 41 12 0x218a2d800e08628b080014b3480301da588a31004043145b0111f0cec06028000000104983fe75b81a7c33b00c0988628b5a033b9aca00030649e888014) (.sum 42 12 0x98bfc128000649e88801910c516c0070218a2d680c29669006038000000082477359400009e89cfe381a696228c4010f8676018131f0cec0602808628b6022)) (.step 13 (.sum 13 4 0x40840a1034826) (.step 13 (.step 12 (.sum 41 12 0xb13a24cc01000000020908628b6003808628b60227c33b00c09fa273f8e050f86760301583fe75b81a52cd200c0708628b5a030f4c40cd031a588a31004) (.sum 12 2 0x81a819)) (.step 12 (.sum 42 13 0x649e88801af44e7f1c0a1e89cfe3810296690060388628b4a0007735940006008628b602208628b5a03043145b28263e19d80604c000000082410c516c00707c33b0180a) (.sum 42 12 0x218a2d808a62ff04a00008628b5a0307c33b0180a00000002091a588a3100410c516c0071e89cfe381877359400008a59a40180e3e19d80604c649e88801a))))))) (.step 15 (.sum 42 10 0x3e19d80604f66ede540001f0cec06028000000082477359400008218a2d681c696228c4011a588a338062966900607808628b6020) (.step 15 (.step 11 (.sum 41 12 0x3e19d80c057735940000b4b1146703dc165420800d2c4519c04696228c40134b1146702c218a2d681c00000004123e19d80604d4b3480301c08628b6020) (.sum 42 11 0x1a588a3100408628b5a071dcd65000020218a2d8080a59a40180ed9bb7950001a588a33816696228ce078f867601813000000020907c33b0180a)) (.step 19 (.step 12 (.sum 41 12 0xc1ff3adc0308628b0800043145ad039dcd6500018d2c45188130000000209010c516c044649e8880143e19d80c0529669006039f0cec0302643145b001e) (.sum 42 10 0x8628b5a07008628b6020d9bb7950001a588a33818696228c40987c33b0180a77359400008f86760181300000002090a59a40180e)) (.step 20 (.sum 13 4 0x40340a1008811) (.step 13 (.step 12 (.sum 41 10 0x1f0cec030260000000824d2c45188020218a2d808043145ad039dcd6500018c50bcaa0001f0cec0602b4b11467034a59a40180e) (.sum 42 12 0x1927a2200647c33b0180a10c516c0078f867601813696228c4010218a2d681c29669006039e89cfe381a7735940000800000008240218a2d808a62ff04a000)) (.step 13 (.sum 13 4 0x408209a05081a) (.step 13 (.step 12 (.sum 41 11 0x3e19d80604c43145ad0387c33b0180a52cd200c070000000209036e21bf005a588a3381ad2c4519c0a0218a2d80834b11462009c165420818) (.sum 12 2 0x81a819)) (.step 12 (.sum 42 13 0x82410c516c007bd139fc702829669006039e89cfe38101f0cec06029dcd6500018218a2d28000f86760181310c516ca098218a2d681c0218a2d8088649e88801a) (.sum 42 12 0x20907c33b0180a08628b5a07262ff04a00029669006039e89cfe38180218a2d8089dcd650000210c516c0079a588a310043e19d80604c649e88801a))))))))))))
  h (by decide +kernel)
end G75E2z00
namespace G75E2z02
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 7))) (.neg (.var 10)))))) (.branch 3 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 4))))) (.branch 4 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 7)) (.mulL (2) (.var 8))) (.mulL (-4) (.var 10))) (.neg (.var 11)))))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.var 1))) (.branch 7 (.leaf (.le (.num 0) (.var 12))) (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 4)) (.mulL (-2) (.var 6))) (.var 9))) (.le (.num 0) (.add (.add (.var 4) (.mulL (2) (.var 6))) (.neg (.var 9)))))))) (.branch 9 (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 5)))) (.branch 10 (.leaf (.le (.num 0) (.add (.var 4) (.neg (.var 10))))) (.leaf (.le (.num 0) (.add (.add (.num 32) (.var 2)) (.neg (.var 5))))))))) (.branch 16 (.branch 13 (.branch 12 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 96)) (.var 5))) (.alt (.le (.num 0) (.add (.num 32) (.neg (.var 5)))) (.le (.num 0) (.add (.var 2) (.neg (.var 5))))))) (.leaf (.both (.le (.num 0) (.add (.add (.var 8) (.neg (.var 9))) (.var 11))) (.le (.num 0) (.add (.add (.neg (.var 8)) (.var 9)) (.neg (.var 11))))))) (.branch 14 (.leaf (.le (.num 0) (.add (.add (.add (.var 0) (.neg (.var 5))) (.var 7)) (.var 9)))) (.branch 15 (.leaf (.alt (.le (.num 0) (.add (.var 0) (.neg (.var 5)))) (.le (.num 0) (.add (.add (.neg (.num 8)) (.var 7)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.le (.num 0) (.add (.neg (.num 2)) (.var 9)))))))) (.branch 19 (.branch 17 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 64)) (.var 5))) (.alt (.le (.num 0) (.add (.neg (.num 48)) (.var 0))) (.alt (.le (.num 0) (.add (.add (.add (.add (.num 24) (.neg (.var 1))) (.mulL (-2) (.var 5))) (.var 9)) (.var 11))) (.le (.num 0) (.add (.add (.add (.num 48) (.mulL (-2) (.var 5))) (.var 7)) (.var 9))))))) (.branch 18 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-347293699) (.var 0))) (.mulL (-260470275) (.var 2))) (.mulL (-17584492) (.var 3))) (.mulL (884020322) (.var 4))) (.mulL (520940547) (.var 5))) (.mulL (-826471080) (.var 7))) (.mulL (-884020327) (.var 9))) (.mulL (1000000000) (.var 10))) (.mulL (-70337965) (.var 12))))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 6)))) (.le (.num 0) (.var 6)))) (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 16 (.step 11 (.step 19 (.sum 42 10 0x77359400048218a2d680c391f554a00029669018161f0cec06053825ef310262966900606808628b60223ffb98c80180000000824) (.step 20 (.sum 13 4 0x402201901f028) (.step 14 (.step 15 (.sum 42 11 0x282608628b5a0300000000824296690060707c33b018146285e550001a588a3380e0218a2d8089dcd650001e0a59a40605b4b11467028) (.step 21 (.sum 13 4 0x815203d00881e) (.sum 42 11 0x2966901816d2c4519c0a808628b602229669006070218a2d680c696228ce039dcd6500002d9bb79500000000002826000000020907c33b01814))) (.sum 41 10 0x1ffdcc640380000000824ee6b2800012966900606852cd20302c7c33b01814d2c45188020218a2d808b82ca841000218a2d680c)))) (.step 11 (.sum 12 2 0x820816) (.sum 42 10 0x218a2d80887c33b018163ffb98c801ac153a52800773594000080000000824696228c4010a59a40181a08628b5a0302966901820))) (.step 16 (.step 11 (.step 19 (.sum 42 10 0xa59a406058218a2d680c1f0cec0605000000008247735940004b825ef31026391f554a000a59a40181a0218a2d8088ffee632006) (.step 20 (.sum 13 4 0x814201101e806) (.step 14 (.step 15 (.sum 42 11 0x18a179540000a59a406059dcd650001e0000000a0987c33b01814d2c4519c0a0218a2d680c0218a2d8088000000082429669006071a588a3380e) (.step 21 (.sum 13 4 0x40240a903c80f) (.sum 42 11 0x1a588a3380e0218a2d80887c33b01814d9bb7950001dcd65000020a59a406058000000082408628b5a0300000002826d2c4519c0a8a59a40181c))) (.sum 41 10 0x382ca8410002966901816ee6b280001696228c401043145ad018a59a40181a043145b0113ffb98c807000000010487c33b01814)))) (.step 11 (.step 19 (.sum 42 10 0x8628b5a03008628b60226285e5500007c33b0001629669006081dcd6500012696228ce01b825ef310261f0cec060500000000824) (.step 20 (.sum 13 4 0x403203d009028) (.step 15 (.sum 42 11 0x18a17954000696228ce038218a2d680c1f0cec0005800000028261f0cec06050a59a4018200000000209008628b60227735940007b4b11467028) (.step 21 (.sum 13 4 0x407c0a903c804) (.sum 42 11 0x366ede540000000000209000000028260218a2d8088218a2d680c773594000087c33b000161f0cec06051a588a3380ed2c4519c0a8a59a401820))))) (.sum 42 10 0x4a553cce0187c33b01816000000020902966901820696228c401008628b602208628b5a031dcd65000021f0cec0006aeaba354000))) (.step 16 (.sum 44 13 0x29ecb8e02226d027078141ffdcc64019550760380022ffcb2960200a7b2e3080c33c0340781a000000028246c71d83e8002ffcb29600a83bab2f50040ffee6320086ce97233810) (.sum 42 10 0x696228c4012294356581029669006068000000082477359400008218a2d680c0218a2d80887c33b0181470595082000ffee632020))))
  h (by decide +kernel)
end G75E2z02
namespace G75E2z03
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.var 10))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 7))) (.neg (.var 10))))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 4))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 7)) (.mulL (2) (.var 8))) (.mulL (-4) (.var 10))) (.neg (.var 11)))))) (.branch 6 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.var 2)))))) (.branch 10 (.branch 8 (.leaf (.le (.num 0) (.var 12))) (.branch 9 (.leaf (.le (.num 0) (.add (.num 8) (.var 0)))) (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 4)) (.mulL (-2) (.var 6))) (.var 9))) (.le (.num 0) (.add (.add (.var 4) (.mulL (2) (.var 6))) (.neg (.var 9)))))))) (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.num 32) (.var 2)) (.neg (.var 5)))))) (.branch 13 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 64)) (.var 5))) (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.num 40) (.neg (.var 8))) (.var 9)) (.neg (.var 11)))) (.le (.num 0) (.add (.add (.add (.neg (.num 72)) (.var 8)) (.neg (.var 9))) (.var 11))))))) (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 5))) (.var 9)) (.var 11))) (.le (.num 0) (.add (.add (.add (.var 1) (.mulL (2) (.var 5))) (.neg (.var 9))) (.neg (.var 11)))))))))) (.branch 21 (.branch 17 (.branch 15 (.leaf (.le (.num 0) (.add (.add (.add (.var 7) (.mulL (2) (.var 9))) (.mulL (-4) (.var 10))) (.neg (.var 11))))) (.branch 16 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 3)) (.mulL (31) (.var 7))) (.mulL (-8) (.var 8))) (.mulL (4) (.var 11))))))) (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-347293699) (.var 0))) (.mulL (-260470275) (.var 2))) (.mulL (-17584492) (.var 3))) (.mulL (884020322) (.var 4))) (.mulL (520940547) (.var 5))) (.mulL (-826471080) (.var 7))) (.mulL (-884020327) (.var 9))) (.mulL (1000000000) (.var 10))) (.mulL (-70337965) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 11) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 12)) (.var 6)))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.num 20) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 21)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7)))))))) (.branch 25 (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.add (.num 22) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 23)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4)))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 8)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 7) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 6))))))) (.branch 27 (.branch 26 (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.le (.num 0) (.add (.neg (.num 1)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 41) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 42)) (.var 11)))))) (.branch 28 (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.neg (.num 1)) (.var 1))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 18 (.step 19 (.step 20 (.sum 14 10 0x40910142029828800881320688064098808) (.step 21 (.step 22 (.step 12 (.sum 14 8 0x4099018202081a20ab8022029804) (.step 12 (.sum 44 13 0x1a588a338081a588a3102c81fce914802366825468040000000082234b114670260218a2d680e1a588a3380a0a59a401818008628b601e1a588a3381a252a9e6581407c33b0180c) (.step 12 (.sum 44 13 0x83bab2f502c4f099e9a81a57be903b8284f099e9a80a5072ef2d81434b1146701826d0270780c33c034078101a588a338082ba0d032004000000028220a7b2e3080e029ecb8e01e) (.sum 15 8 0x103040204053004103440514137002)))) (.step 23 (.step 24 (.step 12 (.sum 14 8 0x206b8024098808202882a6011018) (.step 12 (.sum 12 2 0x81882e) (.step 12 (.sum 15 10 0x180a281330346028c0250301010a019c011018) (.sum 15 8 0x1030206880410146008a0984057002)))) (.sum 13 4 0x81820a9058812)) (.step 12 (.sum 14 8 0x601081a4060808e00880a409882a) (.step 12 (.sum 44 13 0x34b11467026008628b601e1a588a3380a81fce9148020a59a401818252a9e658141a588a338081a588a3381a3668254680407c33b0180c000000008220218a2d680e1a588a31006) (.step 12 (.sum 44 13 0x1a588a338085072ef2d81434b114670184f099e9a81a26d0270780c2ba0d03200457be903b828029ecb8e01e33c0340782e4f099e9a80a0a7b2e3080e0000000282283bab2f5006) (.sum 15 8 0x2028a09b801080a60082060804081a)))))) (.sum 42 13 0x2af90a38283e19d806068f8676018087c33b00c0980000001022d2c45188018f86760180a09fc38180094b34803010043145b007843145ad00e3e19d80c03252a9e6582a))) (.step 21 (.step 12 (.sum 14 7 0x182aa008804206880a406081c) (.step 12 (.sum 43 12 0x5f17c3910007c33b012060d2c4519c051a588a3381c0324f44403c696228ce06830ed93140a000000018222e9362090183fe7e73800a784cf498030649e88380e) (.step 12 (.sum 13 6 0x1031014815206904c80a) (.sum 43 13 0x34b1146200608628b5a01c3e19d8060285aa983ec02402382c380210c516c003070691c4607008628b60100f86760181a1f0cec0601800000004088a59a4018080aa7645d82a)))) (.step 25 (.step 26 (.sum 42 12 0xee6b28000c8f86760181ad2c451880180000001022043145b0078f86760180a52cd200c04252a9e6582a10c516b403b142f2a80003e19d80c030f867601834) (.step 27 (.step 23 (.step 28 (.sum 13 6 0x106c834415206e071016) (.step 12 (.sum 14 9 0x81aa009018604c80a20730246018804) (.step 12 (.sum 12 2 0x81882e) (.step 12 (.sum 42 13 0xa59a4010189b9e07f80c94b34803010d2c45188018f86760181a10c516b4038f86760180a0000000408852cd2008083e19d80c0e010c516c01e6b43e9920aa1bc7ca6800) (.sum 42 13 0x10c516c02010c516b403800000010221f0cec00068f86760301652cd200c0409e31bcf804e3a46d76009aa8326381c1f0cec000288628b60018d2c451880186512653834))))) (.step 12 (.sum 14 9 0x18064060804202881a2071813a00b024) (.step 12 (.sum 41 12 0x1f0cec00050f867600071c8dde000654bfdbd40001f0cec000d08628b5a0380000001045a588a31006759d8d9c151f0cec0605810c516c03ca59a401818) (.step 12 (.sum 41 13 0x218a2d680e1f0cec00054f820ece0a810c516c03d4bfdbd4000c504980019696228c40182966900010a59a40182e1f0cec000d00000002088f86760302c2966900018) (.sum 42 13 0x1aa8326381c1944994e0d34b11462006278c6f3e0138e91b5d80252cd200c0b87c33b0001a218a2d8006010c516c02010c516b403800000010221f0cec00028f867603016))))) (.step 12 (.sum 14 9 0x836604c81c2068804c091018601a802) (.step 12 (.sum 41 12 0x3e19d80c0b08628b5a0387c33b000380000000822a5fedea0003acec6ce0a87c33b000343e19d8003672377800190218a2d807b4b1146200ca59a401818) (.step 12 (.sum 41 13 0xa59a401810c5049800191f0cec0605b4b1146200c3e19d8001aa5fedea0000f8676000d8000000104429669000189f041d9c150218a2d80782966900010218a2d680e) (.sum 41 13 0x43145b0018043145b0100723eaf801043145ad01c000000082252cd200c0832a6b77800b4b1146200c3e19d8001a1f0cec001b1f0cec060594570c10038651265382a)))))) (.step 12 (.sum 14 9 0x804207081a202b024604e8324061806) (.step 12 (.sum 42 12 0x29669006062306cad4000696228c4018eb3b1b382a1f0cec0605808628b601e0f8676000683e19d8000a00000002088e46ef000040f867600070218a2d680e) (.step 12 (.sum 15 10 0x4042813a048602880c1804706460694033014) (.sum 43 14 0x2011c161c19000000010222a9d91760483e19d80c03043145b000c043145ad00e296690060203e19d806029fac3c5fc030b55307d8040218a2d80403e19d806068e0d2388c0e0aa7645d813))))))) (.step 12 (.sum 43 12 0x34b114670341927a20e0380000000c111a588a3381c5f17c3910000649e88807a784cf498031f0cec048103acec6ce0305d26c4120587fcfce70011a588a3380a) (.step 12 (.sum 42 13 0x218a2d680e0218a2d8079d6763670240f867600068eb3b1b38120f867600070a59a401818000000020883e19d8000a2e9361f60187c33b01816391bbc00012306cad4000) (.step 12 (.sum 42 14 0xf8676000283e19d8001a9f041d9c090218a2d680e1f0cec0605814b34800084f820ece04808628b601e296690060418a0930000419e019f60180000000822b581bb500002966900018) (.sum 41 13 0x8628b602052cd200c08311a4b3a0707c80f090085fcaa4680a218a2d800c0e3485d205b4b1146200c436198d00c10c516b40700000002088bf9548d035730edbe802)))))
  h (by decide +kernel)
end G75E2z03
namespace G75E4z00
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 6))) (.neg (.var 9)))))) (.branch 3 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))) (.branch 4 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.var 6) (.var 7))))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.var 1))) (.branch 7 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.add (.num 16) (.var 0)))))) (.branch 9 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 3)) (.mulL (-2) (.var 5))) (.var 8))) (.le (.num 0) (.add (.add (.var 3) (.mulL (2) (.var 5))) (.neg (.var 8)))))) (.branch 10 (.leaf (.both (.le (.num 0) (.var 4)) (.le (.num 0) (.neg (.var 4))))) (.leaf (.le (.num 0) (.add (.add (.var 6) (.var 8)) (.neg (.var 10))))))))) (.branch 16 (.branch 13 (.branch 12 (.leaf (.alt (.le (.num 0) (.var 10)) (.le (.num 0) (.add (.var 7) (.var 10))))) (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.both (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.le (.num 0) (.neg (.var 10))))))) (.branch 14 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 10))) (.le (.num 0) (.neg (.var 10))))))) (.branch 15 (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 16)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 48)) (.var 7)) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.neg (.num 64)) (.var 11))))))) (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 16)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.le (.num 0) (.add (.add (.add (.neg (.num 16)) (.var 7)) (.neg (.var 8))) (.var 10))))))))) (.branch 19 (.branch 17 (.leaf (.le (.num 0) (.var 2))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 2)) (.mulL (31) (.var 6))) (.mulL (-8) (.var 7))) (.mulL (4) (.var 10))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-8825797803900) (.var 0))) (.mulL (-6619348352925) (.var 1))) (.mulL (-403465042464) (.var 2))) (.mulL (21488899000800) (.var 3))) (.mulL (0xc0a5fd07f3a) (.var 4))) (.mulL (-19359915601600) (.var 6))) (.mulL (-21488899000800) (.var 8))) (.mulL (26142401208000) (.var 9))) (.mulL (-1613860169856) (.var 11))))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 5)))) (.le (.num 0) (.var 5)))) (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.num 1)) (.var 5))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 14 (.step 20 (.sum 13 4 0x4022019023028) (.step 12 (.sum 57 10 0xc0a5fd07f3a0260bbe0c7f44000c4e2d18c42780080c0a5fd07f3a02a7168c6213c00508cdca723760000201baa2bfdf00e00bbe0c7f4400817c6c0899ec003000000000000824) (.step 21 (.sum 13 4 0x40c40a9022804) (.sum 57 10 0x17c6c0899ec00054b12ab706c00000177c18fe880100c0a5fd07f3a02a7168c6213c0054000000000008244e2d18c427800802ef831fd100030806ea8aff7c0386052fe83f9d013)))) (.step 14 (.step 11 (.sum 56 12 0x2ef831fd10020aeb879e81d00009c5a31884f00049c5a31884f001c6052fe83f9d0130bbe0c7f44000c30297f41fce80a9c5a31884f0008000000000008249c5a31884f001640375457fbe00ebe36044cf60002) (.sum 57 11 0x27168c6213c0010c0a5fd07f3a02630297f41fce80a5f1b02267b000152c4aadc1b00000177c18fe880018000000000008244e2d18c427800e27168c6213c005805df063fa2004040375457fbe00e)) (.step 14 (.step 19 (.step 12 (.sum 56 12 0x30297f41fce80a0ea1a0cb5b00000bbe0c7f44000c40375457fbe00e02ef831fd10022909c25090b00066052fe83f9d013177c18fe88001c233a257dcc00149c5a31884f0026be36044cf6001800000000000824) (.sum 56 12 0xbbe0c7f44000c0000000000082402ef831fd100226052fe83f9d013f011ca961d0000b3d64a86d70018233a257dcc001940375457fbe00e30297f41fce80a177c18fe88001cbe36044cf600029c5a31884f0026)) (.step 20 (.sum 13 4 0x40340a1008811) (.step 12 (.step 13 (.sum 56 12 0x82430297f41fce80a9c5a31884f00040bbe0c7f44000c233a257dcc0014177c18fe88001c6052fe83f9d013be36044cf6001840375457fbe00e0ea1a0cb5b000002ef831fd10022909c25090b001a) (.step 13 (.sum 13 4 0x413206a050810) (.step 13 (.sum 56 12 0x177c18fe88001c6052fe83f9d01302ef831fd1002230297f41fce80a9c5a31884f000400000000000824909c25090b001a0bbe0c7f44000c81fa843db000023c3b800f46001840375457fbe00eb3d64a86d70014) (.sum 57 13 0x2ef831fd100221814bfa0fe7405100dd515fef8038000000000010486052fe83f9d013b3d64a86d7001402ef831fd1000317c6c0899ec0030177c18fe88002659eb25436b800808ce895f730006863b78c924e0000177c18fe88001c)))) (.sum 56 12 0x9c5a31884f000402ef831fd10022233a257dcc0019f011ca961d00000bbe0c7f44000c177c18fe88001cbe36044cf600026052fe83f9d01300000000000824b3d64a86d7001830297f41fce80a40375457fbe00e)))) (.step 15 (.sum 57 10 0x806ea8aff7c03c0bbe0c7f44001ca58955b836000027168c6213c00106052fe83f9d0140000000000082430297f41fce809af8d81133d8000938b463109e000c02ef831fd10020) (.step 15 (.step 11 (.sum 56 12 0xaeb879e81d0000000000000008249c5a31884f000830297f41fce80a9c5a31884f00049c5a31884f001e02ef831fd10020be36044cf600029c5a31884f00166052fe83f9d0130bbe0c7f44001c40375457fbe00e) (.sum 56 12 0x909c25090b0016000000000008240bbe0c7f44001c9c5a31884f001e9c5a31884f0004be36044cf60002ccd7a51851000030297f41fce80a40375457fbe00e02ef831fd100226052fe83f9d013233a257dcc0008)) (.step 19 (.step 12 (.sum 56 12 0x30297f41fce80a233a257dcc0014177c18fe88001e6052fe83f9d01340375457fbe00ebe36044cf6001802ef831fd10022000000000008240bbe0c7f44001c909c25090b00060ea1a0cb5b00009c5a31884f0026) (.sum 56 12 0x82402ef831fd10022f011ca961d0000be36044cf60002233a257dcc0019177c18fe88001eb3d64a86d700189c5a31884f002630297f41fce80a0bbe0c7f44001c6052fe83f9d01340375457fbe00e)) (.step 20 (.sum 13 4 0x814204500c804) (.step 12 (.step 13 (.sum 56 12 0x8240bbe0c7f44001c40375457fbe00ebe36044cf6001802ef831fd10022177c18fe88001e6052fe83f9d013909c25090b001a30297f41fce80a0ea1a0cb5b0000233a257dcc00149c5a31884f0004) (.step 13 (.sum 13 4 0x4082099035028) (.step 13 (.sum 56 12 0x909c25090b001a40375457fbe00e81fa843db00002177c18fe88001e0000000000082402ef831fd100223c3b800f46001830297f41fce80a6052fe83f9d0139c5a31884f0004b3d64a86d700140bbe0c7f44001c) (.sum 57 13 0x6052fe83f9d013201baa2bfdf0070c76f19249c0002cf592a1b5c0050be36044cf600181814bfa0fe740505df063fa2000982ef831fd10003c02ef831fd100220000000000041208ce895f7300068177c18fe880038b3d64a86d70010)))) (.sum 56 12 0xf011ca961d0000233a257dcc001940375457fbe00e177c18fe88001ebe36044cf6000202ef831fd100226052fe83f9d013b3d64a86d700180bbe0c7f44001c000000000008249c5a31884f000430297f41fce80a)))))))))
  h (by decide +kernel)
end G75E4z00
namespace G75E4z03
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.var 10))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 7))) (.neg (.var 10))))))) (.branch 4 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 4))))) (.branch 5 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 7)) (.mulL (2) (.var 8))) (.mulL (-4) (.var 10))) (.neg (.var 11))))) (.leaf (.le (.num 0) (.var 1)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 12))) (.branch 8 (.leaf (.le (.num 0) (.add (.num 16) (.var 0)))) (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 4)) (.mulL (-2) (.var 6))) (.var 9))) (.le (.num 0) (.add (.add (.var 4) (.mulL (2) (.var 6))) (.neg (.var 9)))))))) (.branch 10 (.leaf (.le (.num 0) (.add (.neg (.num 64)) (.var 5)))) (.branch 11 (.leaf (.le (.num 0) (.add (.var 4) (.neg (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 128)) (.var 5))) (.le (.num 0) (.add (.num 64) (.neg (.var 5)))))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.le (.num 0) (.add (.add (.num 64) (.var 2)) (.neg (.var 5))))) (.branch 14 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 128)) (.var 5))) (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.num 80) (.neg (.var 8))) (.var 9)) (.neg (.var 11)))) (.le (.num 0) (.add (.add (.add (.neg (.num 144)) (.var 8)) (.neg (.var 9))) (.var 11))))))) (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 5))) (.var 9)) (.var 11))) (.le (.num 0) (.add (.add (.add (.var 1) (.mulL (2) (.var 5))) (.neg (.var 9))) (.neg (.var 11)))))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.var 7) (.mulL (2) (.var 9))) (.mulL (-4) (.var 10))) (.neg (.var 11))))) (.branch 17 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 3)) (.mulL (31) (.var 7))) (.mulL (-8) (.var 8))) (.mulL (4) (.var 11)))))))) (.branch 21 (.branch 19 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-8825797803900) (.var 0))) (.mulL (-6619348352925) (.var 2))) (.mulL (-403465042464) (.var 3))) (.mulL (-21488899000800) (.var 4))) (.mulL (0xc0a5fd07f3a) (.var 5))) (.mulL (-19359915601600) (.var 7))) (.mulL (-21488899000800) (.var 9))) (.mulL (26142401208000) (.var 10))) (.mulL (-1613860169856) (.var 12))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.num 22) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 23)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 41) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 42)) (.var 8))))))) (.branch 22 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.branch 23 (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.le (.num 0) (.add (.neg (.num 1)) (.var 10))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 19 (.step 11 (.sum 14 9 0x804c0998112072802207880a6019016) (.step 20 (.step 21 (.sum 14 10 0x409881c20188082045028404880a60aa002) (.step 13 (.sum 12 2 0x81a816) (.step 13 (.sum 59 14 0x201baa2bfdf00d741dc0a03e6000227168c6213c004cc75020839900011209fa36f9f8c09030297f41fce818005df063fa2004002ef831fd1000304e2d18c4278008938b463109e000a27168c6213c00380000000000020909c5a31884f000427168c6213c0028) (.step 13 (.step 22 (.sum 15 10 0xc05080860246072813101a3008a0454163802) (.sum 56 13 0x9c5a31884f002c40375457fbe00e3e8a7a3686001a41210fdfea00040bbe0c7f44000c8b75ef61951812000000000008245dcfb751c9001c30297f41fce8181f453d1b430008702dffb197002a02ef831fd100205dcfb751c9000a)) (.sum 15 8 0x2010a0a3801080a6008206840e1012))))) (.step 13 (.sum 12 2 0x81a816) (.step 13 (.sum 57 13 0x30297f41fce818502761648b8c094e2d18c42780098000000000010480bbe0c7f44000c341e1082c5000f38ae9ff24c8000938b463109e002240375457fbe01a341e1082c5000e00bbe0c7f44008049410c3bd80000683c21058a000a) (.step 13 (.step 23 (.sum 57 14 0x138b463109e005040375457fbe00e4e2d18c427800e2f8d81133d800b805df063fa20041088ae3cea1181205df063fa2000627168c6213c002a7168c6213c004c9c5a31884f001a1814bfa0fe740c233729c8dd8000138b463109e002200000000000824) (.sum 15 10 0x1408981c1010e0b940330123014406a8131804)) (.sum 57 14 0x27168c6213c004c49f26f907f00044e2d18c427800896250416f680070b12820b7b4001480fea175b71812201baa2bfdf0075ebd50aa88400082ef831fd100034000000000008243de71aecd3000f0c0a5fd07f3a060177c18fe88001802ef831fd10022)))))) (.step 11 (.sum 56 12 0xae9c6f466d0002341e1082c5000a0bbe0c7f44000c000000000008249c5a31884f001430297f41fce8183812a1c38d181658be96a0b10000341e1082c5001c02ef831fd1002040375457fbe00e341e1082c5001e) (.sum 57 11 0x4e2d18c42780098806ea8aff7c01c8cdca7237600000177c18fe880104e2d18c427800506052fe83f9d02c9c5a31884f00103d3f2f61d400010000000000020906052fe83f9d0300bbe0c7f44000c)))
  h (by decide +kernel)
end G75E4z03
namespace G75E5z00
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 6))) (.neg (.var 9)))))) (.branch 3 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))) (.branch 4 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.var 6) (.var 7))))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.var 1))) (.branch 7 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.add (.num 16) (.var 0)))))) (.branch 9 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 3)) (.mulL (-2) (.var 5))) (.var 8))) (.le (.num 0) (.add (.add (.var 3) (.mulL (2) (.var 5))) (.neg (.var 8)))))) (.branch 10 (.leaf (.both (.le (.num 0) (.var 4)) (.le (.num 0) (.neg (.var 4))))) (.leaf (.le (.num 0) (.add (.add (.var 6) (.var 8)) (.neg (.var 10))))))))) (.branch 16 (.branch 13 (.branch 12 (.leaf (.alt (.le (.num 0) (.var 10)) (.le (.num 0) (.add (.var 7) (.var 10))))) (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.both (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.le (.num 0) (.neg (.var 10))))))) (.branch 14 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 10))) (.le (.num 0) (.neg (.var 10))))))) (.branch 15 (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 16)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 48)) (.var 7)) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.neg (.num 64)) (.var 11))))))) (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 16)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.le (.num 0) (.add (.add (.add (.neg (.num 16)) (.var 7)) (.neg (.var 8))) (.var 10))))))))) (.branch 19 (.branch 17 (.leaf (.le (.num 0) (.var 2))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 2)) (.mulL (31) (.var 6))) (.mulL (-8) (.var 7))) (.mulL (4) (.var 10))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-8825797803900) (.var 0))) (.mulL (-6619348352925) (.var 1))) (.mulL (-403465042464) (.var 2))) (.mulL (21488899000800) (.var 3))) (.mulL (0xc0a5fd07f3a) (.var 4))) (.mulL (-19359915601600) (.var 6))) (.mulL (-21488899000800) (.var 8))) (.mulL (26142401208000) (.var 9))) (.mulL (-1613860169856) (.var 11))))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 5)))) (.le (.num 0) (.var 5)))) (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.num 1)) (.var 5))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 14 (.step 20 (.sum 13 4 0x4022046050806) (.step 12 (.sum 57 10 0x177c18fe88001938b463109e002830297f41fce809a33729c8dd800000000000000104830297f41fce80a201baa2bfdf00e27168c6213c00417c6c0899ec003002ef831fd10020) (.step 21 (.sum 13 4 0x8152011022818) (.sum 57 10 0x17c6c0899ec00054b12ab706c0000201baa2bfdf00e00000000000209138b463109e002138b463109e002a05df063fa200060c0a5fd07f3a028c0a5fd07f3a02602ef831fd10020)))) (.step 14 (.step 11 (.sum 56 12 0x9c5a31884f00169c5a31884f00080000000000082430297f41fce80a0bbe0c7f44000c9c5a31884f000402ef831fd10020be36044cf600026052fe83f9d0139c5a31884f001caeb879e81d000040375457fbe00e) (.sum 57 11 0x52c4aadc1b0000138b463109e0038be36044cf60002201baa2bfdf0071814bfa0fe7404c6052fe83f9d0149c5a31884f001605df063fa2000600bbe0c7f440080000000000010489c5a31884f0004)) (.step 14 (.step 19 (.step 12 (.sum 56 12 0x233a257dcc00140ea1a0cb5b0000909c25090b0006be36044cf600180000000000082430297f41fce80a02ef831fd100226052fe83f9d013177c18fe88001c40375457fbe00e9c5a31884f00260bbe0c7f44000c) (.sum 56 12 0x824233a257dcc001930297f41fce80af011ca961d0000b3d64a86d700180bbe0c7f44000c6052fe83f9d01302ef831fd1002240375457fbe00e9c5a31884f0026be36044cf60002177c18fe88001c)) (.step 20 (.sum 13 4 0x408a01100d028) (.step 12 (.step 13 (.sum 56 12 0x40375457fbe00e6052fe83f9d013177c18fe88001c233a257dcc00140ea1a0cb5b0000909c25090b001abe36044cf6001802ef831fd1002230297f41fce80a000000000008249c5a31884f00040bbe0c7f44000c) (.step 13 (.sum 13 4 0x408206904d028) (.step 13 (.sum 56 12 0x6052fe83f9d01302ef831fd100229c5a31884f000440375457fbe00eb3d64a86d70014909c25090b001a000000000008243c3b800f46001830297f41fce80a177c18fe88001c0bbe0c7f44000c81fa843db00002) (.sum 57 13 0xbbe0c7f44000c0000000000041205df063fa20009846744afb98003402ef831fd10022b3d64a86d700140c0a5fd07f3a0282ef831fd100038b3d64a86d7001030297f41fce809900dd515fef803863b78c924e0000be36044cf60018)))) (.sum 56 12 0xb3d64a86d70018f011ca961d00006052fe83f9d01340375457fbe00e9c5a31884f0004233a257dcc001930297f41fce80abe36044cf600020000000000082402ef831fd10022177c18fe88001c0bbe0c7f44000c)))) (.step 15 (.sum 57 10 0x17c6c0899ec000430297f41fce80a05df063fa2000e100dd515fef807938b463109e000c9c5a31884f000430297f41fce80980bbe0c7f440082962556e0d8000000000000000824) (.step 15 (.step 11 (.sum 56 12 0x9c5a31884f00169c5a31884f00089c5a31884f00049c5a31884f001e30297f41fce80a000000000008240bbe0c7f44001c6052fe83f9d01340375457fbe00ebe36044cf6000202ef831fd10020aeb879e81d0000) (.sum 56 12 0x30297f41fce80a9c5a31884f001eccd7a518510000909c25090b001640375457fbe00e00000000000824233a257dcc000802ef831fd10022be36044cf600020bbe0c7f44001c9c5a31884f00046052fe83f9d013)) (.step 19 (.step 12 (.sum 56 12 0xea1a0cb5b000002ef831fd10022177c18fe88001e30297f41fce80a909c25090b000600000000000824be36044cf600189c5a31884f00260bbe0c7f44001c40375457fbe00e233a257dcc00146052fe83f9d013) (.sum 56 12 0x233a257dcc00199c5a31884f00260000000000082440375457fbe00ef011ca961d00006052fe83f9d013be36044cf60002177c18fe88001e0bbe0c7f44001c30297f41fce80ab3d64a86d7001802ef831fd10022)) (.step 20 (.sum 13 4 0x814201100c811) (.step 12 (.step 13 (.sum 56 12 0x40375457fbe00e0ea1a0cb5b000030297f41fce80a00000000000824909c25090b001a233a257dcc0014177c18fe88001e02ef831fd100226052fe83f9d0130bbe0c7f44001c9c5a31884f0004be36044cf60018) (.step 13 (.sum 13 4 0x40d2042050826) (.step 13 (.sum 56 12 0x82440375457fbe00e30297f41fce80a177c18fe88001eb3d64a86d700140bbe0c7f44001c02ef831fd100226052fe83f9d01381fa843db000023c3b800f460018909c25090b001a9c5a31884f0004) (.sum 57 13 0x2ef831fd10022201baa2bfdf0070000000000020902ef831fd10003c6052fe83f9d013b3d64a86d700142cf592a1b5c00417c6c0899ec003030297f41fce80a18ede32493800008ce895f73000682ef831fd10004c0bbe0c7f44001c)))) (.sum 56 12 0x233a257dcc0019b3d64a86d7001802ef831fd100220bbe0c7f44001c177c18fe88001e6052fe83f9d01330297f41fce80af011ca961d000040375457fbe00e9c5a31884f000400000000000824be36044cf60002)))))))))
  h (by decide +kernel)
end G75E5z00
namespace G75E5z03
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.var 10))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 7))) (.neg (.var 10))))))) (.branch 4 (.leaf (.le (.num 0) (.var 4))) (.branch 5 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 7)) (.mulL (2) (.var 8))) (.mulL (-4) (.var 10))) (.neg (.var 11))))) (.leaf (.le (.num 0) (.var 1)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 12))) (.branch 8 (.leaf (.le (.num 0) (.add (.num 16) (.var 0)))) (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 4)) (.mulL (-2) (.var 6))) (.var 9))) (.le (.num 0) (.add (.add (.var 4) (.mulL (2) (.var 6))) (.neg (.var 9)))))))) (.branch 10 (.leaf (.le (.num 0) (.add (.neg (.num 64)) (.var 5)))) (.branch 11 (.leaf (.le (.num 0) (.add (.var 4) (.neg (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 128)) (.var 5))) (.le (.num 0) (.add (.num 64) (.neg (.var 5)))))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.le (.num 0) (.add (.add (.num 64) (.var 2)) (.neg (.var 5))))) (.branch 14 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 128)) (.var 5))) (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.num 80) (.neg (.var 8))) (.var 9)) (.neg (.var 11)))) (.le (.num 0) (.add (.add (.add (.neg (.num 144)) (.var 8)) (.neg (.var 9))) (.var 11))))))) (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 5))) (.var 9)) (.var 11))) (.le (.num 0) (.add (.add (.add (.var 1) (.mulL (2) (.var 5))) (.neg (.var 9))) (.neg (.var 11)))))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.var 7) (.mulL (2) (.var 9))) (.mulL (-4) (.var 10))) (.neg (.var 11))))) (.branch 17 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 3)) (.mulL (31) (.var 7))) (.mulL (-8) (.var 8))) (.mulL (4) (.var 11)))))))) (.branch 21 (.branch 19 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-8825797803900) (.var 0))) (.mulL (-6619348352925) (.var 2))) (.mulL (-403465042464) (.var 3))) (.mulL (-21488899000800) (.var 4))) (.mulL (0xc0a5fd07f3a) (.var 5))) (.mulL (-19359915601600) (.var 7))) (.mulL (-21488899000800) (.var 9))) (.mulL (26142401208000) (.var 10))) (.mulL (-1613860169856) (.var 12))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.num 45) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 46)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 22) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 23)) (.var 6))))))) (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.add (.num 41) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 42)) (.var 8)))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.le (.num 0) (.add (.neg (.num 1)) (.var 10))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 19 (.step 20 (.step 11 (.sum 14 7 0x80a609a8024058804207081e) (.step 21 (.step 13 (.sum 12 2 0x81a816) (.step 13 (.sum 56 12 0x40375457fbe01a0bbe0c7f44000c341e1082c5001e30297f41fce818341e1082c5000a12423dbe1e0002000000000008243812a1c38d1812341e1082c5001c02ef831fd1002058be96a0b100009c5a31884f0006) (.step 13 (.sum 15 10 0xc02180a5022e00a81430122034a0a8404181c) (.sum 56 13 0x18c280702d181215d45f0dba000440375457fbe00e30297f41fce818177c18fe88001a2475ffd915001c2475ffd915000a000000000008249c5a31884f0006765ef01c48000202ef831fd1002247b02556e1001e0bbe0c7f44000c)))) (.step 22 (.step 23 (.sum 14 8 0x209880840b081c404880a60ba002) (.step 13 (.sum 12 2 0x81a816) (.step 13 (.sum 58 13 0x9c5a31884f002a27168c6213c00714831ed757700044222b8f3a84604840375457fbe01a0c0a5fd07f3a0600000000000082400bbe0c7f4400809c5a31884f000a4e2d18c427800b2fb64af49bd000202ef831fd1000309c5a31884f0008) (.step 13 (.sum 56 13 0x41210fdfea00048b75ef6195181202ef831fd100209c5a31884f002a0bbe0c7f44000c1f453d1b43000840375457fbe00e30297f41fce818000000000008243e8a7a3686001a702dffb197002e5dcfb751c9001c5dcfb751c9000a) (.sum 15 8 0x5058202880970021038c01040d1008))))) (.step 24 (.step 13 (.sum 12 2 0x81a816) (.step 13 (.sum 56 12 0x40375457fbe01a0bbe0c7f44000c58be96a0b1000030297f41fce81812423dbe1e000200000000000824341e1082c5000a3812a1c38d1812341e1082c5001e341e1082c5001c02ef831fd100209c5a31884f002a) (.step 13 (.sum 56 13 0x82440375457fbe00e4e2d18c427801a4e2d18c427802c02ef831fd100208cdca723760000be36044cf6003030297f41fce8184e2d18c427800a4e2d18c427801c0bbe0c7f44000c9c5a31884f002a6c30b246521812) (.sum 56 13 0x177c18fe88001a0bbe0c7f44000c18c280702d181230297f41fce8189c5a31884f002a15d45f0dba00042475ffd915000a2475ffd915001c40375457fbe00e47b02556e1001e00000000000824765ef01c48000202ef831fd10022)))) (.step 13 (.sum 12 2 0x81681a) (.step 13 (.sum 56 12 0x40375457fbe01a12423dbe1e00303812a1c38d18120bbe0c7f44000c341e1082c5001e02ef831fd10020341e1082c5000a341e1082c5001c58be96a0b100000000000000082430297f41fce8189c5a31884f002a) (.step 13 (.sum 14 8 0x202181cc04980a601101ae0c2826) (.sum 56 13 0x40375457fbe00e177c18fe88001a000000000008249c5a31884f002a47b02556e1001e15d45f0dba000402ef831fd1002218c280702d181230297f41fce818765ef01c4800302475ffd915000a0bbe0c7f44000c2475ffd915001c)))))))) (.sum 13 4 0x40840a104c806)) (.step 20 (.step 13 (.sum 57 13 0x8240177c18fe880100c0a5fd07f3a060d078420b14001424a0861dec0000715d3fe4990001100dd515fef8038177c18fe88001938b463109e0028502761648b8c0d27168c6213c0044d078420b140038683c21058a001e) (.step 13 (.sum 58 13 0x30297f41fce81e695576a5b9de00005df063fa200200c0a5fd07f3a029e0ec485b4548260000000000040906052fe83f9d0182ef182e47e18010177c18fe88000c9c5a31884f000a0806ea8aff7c01a0c0a5fd07f3a07138b463109e0011) (.step 13 (.sum 58 14 0x1814bfa0fe7406030297f41fce80a9c5a31884f000a221239cb34128260177c18fe880080177c18fe88000c0806ea8aff7c06830297f41fce81c201baa2bfdf003938b463109e0011040375457fbe02225c48346df38004f0d2d107c0801000000000001024) (.sum 60 14 0xc0a5fd07f3a01c4e2d18c427800110000000000040240c0a5fd07f3a00a07d2eb26150401a105643d48ad08001814bfa0fe74018007d642b25df82000fa5d64c2a0822201baa2bfdf000e9c5a31884f0002817c6c0899ec001e68953bcaa74a02605df063fa20000c)))) (.step 11 (.sum 56 12 0x82402ef831fd100200bbe0c7f44000c3812a1c38d181658be96a0b1000040375457fbe00e341e1082c5000a30297f41fce818341e1082c5001c9c5a31884f0014341e1082c5001eae9c6f466d0002) (.sum 57 11 0x4e2d18c427800a00000000000104840375457fbe00e05df063fa20006233729c8dd800006052fe83f9d0307a7e5ec3a800024e2d18c42780080c0a5fd07f3a05a7168c6213c002802ef831fd10020))))
  h (by decide +kernel)
end G75E5z03
namespace G75E6z00
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 6))) (.branch 2 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 6))) (.neg (.var 9))))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))))) (.branch 4 (.leaf (.le (.num 0) (.var 8))) (.branch 5 (.leaf (.le (.num 0) (.add (.var 6) (.var 7)))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 6)) (.mulL (2) (.var 7))) (.mulL (-4) (.var 9))) (.neg (.var 10)))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 1))) (.branch 8 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.add (.num 16) (.var 0)))))) (.branch 10 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 3)) (.mulL (-2) (.var 5))) (.var 8))) (.le (.num 0) (.add (.add (.var 3) (.mulL (2) (.var 5))) (.neg (.var 8)))))) (.branch 11 (.leaf (.both (.le (.num 0) (.var 4)) (.le (.num 0) (.neg (.var 4))))) (.leaf (.le (.num 0) (.add (.add (.var 6) (.var 8)) (.neg (.var 10))))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.alt (.le (.num 0) (.var 10)) (.le (.num 0) (.add (.var 7) (.var 10))))) (.branch 14 (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.both (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.le (.num 0) (.neg (.var 10)))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 10))) (.le (.num 0) (.neg (.var 10))))))))) (.branch 16 (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 16)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 48)) (.var 7)) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.neg (.num 64)) (.var 11))))))) (.branch 17 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 16)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 16)) (.var 7)) (.neg (.var 8))) (.var 10))) (.both (.le (.num 0) (.add (.add (.var 7) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.add (.neg (.var 7)) (.var 8)) (.neg (.var 10)))))))) (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 16)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.le (.num 0) (.add (.add (.add (.neg (.num 16)) (.var 7)) (.neg (.var 8))) (.var 10))))))))) (.branch 21 (.branch 19 (.leaf (.le (.num 0) (.var 2))) (.branch 20 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 2)) (.mulL (31) (.var 6))) (.mulL (-8) (.var 7))) (.mulL (4) (.var 10))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-205718295) (.var 0))) (.mulL (-154288721) (.var 1))) (.mulL (-9112304) (.var 2))) (.mulL (501064445) (.var 3))) (.mulL (308577441) (.var 4))) (.mulL (-455024357) (.var 6))) (.mulL (-2128890) (.var 7))) (.mulL (-498935561) (.var 8))) (.mulL (1000000000) (.var 9))) (.mulL (-37513657) (.var 11))))))) (.branch 22 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))) (.branch 23 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 5)))) (.le (.num 0) (.var 5)))) (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.num 1)) (.var 5))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 15 (.step 21 (.step 12 (.step 13 (.sum 41 11 0x20a1afea2eb000eeed17e82aee6b28000d011615e0090c43031703c11e34dc80e24c90944060040f7f402126484a102aede9384806) (.sum 42 12 0x207bfa062b241b7d0000478d372038499212880c00207bfa02800000008283b7a4e12068eeed17e82a011615e0091dace90600224c90942054621818b81e)) (.step 13 (.sum 41 11 0x126484a2033b9aca000349324250815022c2bc012000000020a00207bfa010621818b81e08f1a6e4073bbb45fa0a9dbd270900cd7f5175800) (.sum 42 12 0x24c90942056b370e798000015a7fc028621818b81e3b7a4e120680000000828126484a203011e34dc80e011615e009000569ff0183bbb45fa0a9db7bd04002))) (.step 22 (.sum 13 4 0x402201a058813) (.step 16 (.step 12 (.sum 41 12 0x77768bf402000000020a0c43031703c045857802424c90944063b7a4e120638dc45e200011e34dc80eee6b2800013bbb460602126484a102aede9384820) (.sum 41 12 0xfcfa5a6c003bbb45fa01023c69b901cdc87da4818310c0c5c0f0d49fe740209324251019dcd6500002022c2bc013000000020a1dbd27090409324250815)) (.step 16 (.step 13 (.sum 41 13 0x828310c0c5c0f3b7a4e1204bb9aca000340458578024ede93848160040f7f408023c69b901cd7f51758000081efd0020040f7f405893242510189324250815) (.sum 42 12 0x11615e0098eeed17e8048bc72baa000499212880c24c9094205511afd4181a0d49fe7406ddcd650000208f1a6f408011e34dc80e1886062e0780000000828)) (.step 14 (.step 23 (.sum 13 4 0x40240b9038813) (.sum 42 13 0x569ff00a24c90942056b370e798000478d3720380458578024771fec1c0b800ad3fb0041886062e078499212880c0015a7fc080000000082876def410008ee3fd83812)) (.step 14 (.sum 13 4 0x816204905481c) (.step 14 (.sum 43 12 0x38dc45e20148d29b4f000a5550bbc402015b9b580242dfb4b950180000000a0a16fda5c940a9ea787b981e239ba34b02d9b1c121e071c4587f88108597084e80e) (.step 13 (.sum 41 13 0xd8f8f72800310c0c5c0f24c909420540207bfa04011e34dc80e0081efe80e77768c0c0b1ddda303024000000082824c90944060000000c0a808b0af0049dcd650001a) (.step 23 (.sum 13 4 0x40d40b9008813) (.sum 42 13 0x621818b81e0478d37203ab370e798003b8ff60e0480458578024000000020a000569ff02076def41000800569ff00a002b4fec0109324250815126484a2031dc7fb0702e)))))))))) (.step 15 (.step 12 (.sum 41 12 0x8f1a6e4071886062e0409324251018eeed1818080000000414011615e0091dbd270903cede9384818ee6b28000124c90942055ddda2fd009c6e22f1000) (.sum 42 12 0x126484a20309324250815ad32d9d6000621818b8107735940000800000008283b7a4e1207804585780243b7a4e1206011e34dc80e3bbb45fa0100103dfd008)) (.step 15 (.step 13 (.step 14 (.sum 41 12 0xee6b28000d24c90942055b90fb49038499212880c11e34de80f3bbb45fa0103a3cc9b00000000008281a93fce80b1886062e04008b0af004c11e34dc80e) (.step 14 (.step 22 (.sum 13 4 0x403204d00902c) (.sum 41 13 0x621818b810499212840a87479936003b9aca000343527f9d016000000041404994f680709324251019ddda2fd02c08f1a6e407011615e0098478d37a03ceeed17e812)) (.step 14 (.sum 41 12 0x22c2bc0133bbb45fa0109324251018621818b810499212840a800000020a23ad9b52034dc87da481c5fb4bab801446bf506058478d37a03c11e34dc80e) (.step 21 (.sum 41 12 0x11e34de80f77359400069ddda2fd054621818b8101a93fce80e0478d37203808b0af004c499212880c29232f5400446bf50601926484a102a0000000828) (.step 22 (.sum 13 4 0x40340b1008813) (.sum 42 13 0x23c69bd01e149197aa00111afd41812011615e00983527f9d01c126484a2030621818b81008b0af0c0aa235fa8302c0478d372038000000082824c90942055dcd650001a)))))) (.step 23 (.sum 13 4 0x402204e05c81a) (.sum 42 13 0x22c2bc301a126484a2031dcd65000023bbb45fa0483527f9d01b000000020a22f1caea80024c90942054621818b81008f1a6f407804585780260478d372039ddda2fd02e))) (.step 17 (.sum 42 11 0x93242508150040f7f4021dcd6500002ad32d9d600011e34dc81e1886062e0880458578024126484a203000000008283bbb45fa010ede9384806) (.step 17 (.step 12 (.sum 41 12 0x77768bf4023b7a4e12088000000105011e34dc81eee6b28000124c9094205408b0af0048ede938481824c90944063bbb46060238dc45e2000621818b810) (.sum 41 12 0x8f1a6e40f24c90942057f3e969b000000000082824c90944061886062e041b90fb49030ede938482277768bf4027735940000808b0af004c3527f9d008)) (.step 13 (.step 14 (.sum 41 12 0x6e43ed240e3bbb45fa010c4303170203527f9d01624c909440624c9094205408b0af004c11e34dc81e11e34de811074799360000000001051dcd650001a) (.step 14 (.step 22 (.sum 13 4 0x816204d008806) (.sum 41 13 0x11e34dc81e0000000414126484a2033b9aca00034621818b81009329ed00e3bbb45fa04926484a102a23c69bd022eeed17e816011615e00983a3cc9b0003527f9d016)) (.step 14 (.sum 41 12 0x6e43ed240e011615e00989324251018932425081577768bf4022fda5d5c008c43031702111afd4181611e34de811000000020a23ad9b5203411e34dc81e) (.step 21 (.sum 41 12 0x4143bbb45fa0a86a4ff3a03823c69bd022310c0c5c08149197aa00093242510180458578026499212840af735940006823c69b903d11afd41806) (.step 22 (.sum 13 4 0x403201102702c) (.sum 42 13 0x22c2bc302a08f1a6f4088045857802624c90942054499212880c000000020a1dcd650001a149197aa0003527f9d01c446bf50604a235fa8302c0478d372078621818b810)))))) (.step 23 (.sum 13 4 0x817204d034804) (.sum 42 13 0x1dcd65000021886062e040eeed17e8128bc72baa00011e34dc81e0d49fe7406c23c69bd022126484a2030000000082824c90942054045857802677768bf40b822c2bc301a))))))))
  h (by decide +kernel)
end G75E6z00
namespace G75E6z03
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.var 10))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 7))) (.neg (.var 10))))))) (.branch 4 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 7)) (.mulL (2) (.var 8))) (.mulL (-4) (.var 10))) (.neg (.var 11))))) (.branch 5 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.var 2)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 12))) (.branch 8 (.leaf (.le (.num 0) (.add (.num 16) (.var 0)))) (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 4)) (.mulL (-2) (.var 6))) (.var 9))) (.le (.num 0) (.add (.add (.var 4) (.mulL (2) (.var 6))) (.neg (.var 9)))))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.neg (.num 64)) (.var 5)))) (.leaf (.le (.num 0) (.add (.var 4) (.neg (.var 10)))))) (.branch 12 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 128)) (.var 5))) (.le (.num 0) (.add (.num 64) (.neg (.var 5)))))) (.leaf (.le (.num 0) (.add (.add (.num 64) (.var 2)) (.neg (.var 5))))))))) (.branch 19 (.branch 16 (.branch 14 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 128)) (.var 5))) (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.num 80) (.neg (.var 8))) (.var 9)) (.neg (.var 11)))) (.le (.num 0) (.add (.add (.add (.neg (.num 144)) (.var 8)) (.neg (.var 9))) (.var 11))))))) (.branch 15 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 128)) (.var 5))) (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.num 16) (.neg (.var 8))) (.var 9)) (.neg (.var 11)))) (.le (.num 0) (.add (.add (.add (.neg (.num 80)) (.var 8)) (.neg (.var 9))) (.var 11))))))) (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 5))) (.var 9)) (.var 11))) (.le (.num 0) (.add (.add (.add (.var 1) (.mulL (2) (.var 5))) (.neg (.var 9))) (.neg (.var 11)))))))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.var 7) (.mulL (2) (.var 9))) (.mulL (-4) (.var 10))) (.neg (.var 11))))) (.branch 18 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 3)) (.mulL (31) (.var 7))) (.mulL (-8) (.var 8))) (.mulL (4) (.var 11)))))))) (.branch 22 (.branch 20 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-205718295) (.var 0))) (.mulL (-154288721) (.var 2))) (.mulL (-9112304) (.var 3))) (.mulL (-498935556) (.var 4))) (.mulL (308577441) (.var 5))) (.mulL (-455024357) (.var 7))) (.mulL (-2128890) (.var 8))) (.mulL (-498935561) (.var 9))) (.mulL (1000000000) (.var 10))) (.mulL (-37513657) (.var 12))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.num 22) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 23)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4))))))) (.branch 24 (.branch 23 (.leaf (.alt (.le (.num 0) (.add (.num 41) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 42)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7)))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.le (.num 0) (.add (.neg (.num 1)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 45) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 46)) (.var 9))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 13 (.sum 42 13 0xdcb63798183bbb4606078eeed1818080d6a7a5603126484a280e034241a008800000018263b59d218082c9bba86014006173ee018eeed18c002663c8b7c0010123f8b01a) (.step 13 (.sum 42 13 0xd09068022372d8de6028eeed18181e3bbb4606020246dc118123bbb463000835a9e9580c000000060980185cfb806b26eea1805198f22df0003b59d21808126484a281a) (.step 13 (.step 20 (.step 21 (.sum 15 10 0x2814080650226011415181e700440698091808) (.step 22 (.step 23 (.sum 43 14 0x22c2bc0113b6a101002c3b7a4e0d00d649cdc6800824c90944050ede93820116490177902476f49c1a07808f1a6e4060621818b80e3b7a4e080512e9f96840b8ede938340400000000826) (.sum 43 13 0x6fd759c702e5957f11501076b3a4300680adcdac0112b5ca5828122dfb4b950147a9e1ee603800000014130eff0f7e8065957f11503d296386280aac835d830020597084e80c)) (.step 24 (.sum 42 13 0x932425100a3b7a4e12020eff0f7e82c3b7a4e1206bb9aca00030310c0c5c038ede938481e76f49c100a808b0af00222d6289a0049b1f1ee500008f1a6e40300000001026) (.step 25 (.sum 14 8 0xa0c981e40698046023012201b830) (.step 11 (.sum 43 14 0xc13126484a280e5937750c02276d420200806e5b1bcc0c5937750c0283b9aca1c0600d6a7a560316e7b34780b00d0906802215611eba0007735940e078ee6b281c0400185cfb806) (.sum 42 14 0x207bfa020045857802276d420200c8ede938201176b3a418011dbd2704028000000020980081efe8060478d372030499212880aac906df400092204538161886062e0380081efe81e)))))) (.step 14 (.sum 42 13 0x1826006173ee018eeed18c002372d8de60610123f8b01cb26eea1805198f22df0004992128a0380d090680220d6a7a56030eeed18181e3b59d218080eeed181808) (.step 14 (.sum 41 14 0x23c69b901824c909400812238cac1009324250078932425103024c90978020000000413011615e0088c4303170388091fc58108091fc58142ccb03860000103dfd00d6e7b347814) (.step 14 (.sum 43 13 0x257e783d0005957f11503d2963862805077f87bf403000000028261d5bb2f8008b2afe22a020b7ed2e54052b5ca5828123b59d218038056e6d600882cb84274061ea787b980e) (.step 11 (.sum 42 13 0x18263b59d21808198f22df000034241a0088eeed18c002b26eea18050eeed18181e006173ee01835a9e9580c4992128a038eeed181808372d8de60610123f8b016) (.sum 41 13 0x458578022310c0c5c070478d372033b85220b0280000000826002b4ff80e0015a7fc018015a803004932425081624c9094405771fec1c0a1dc7fb07020d7f5175800)))))) (.sum 40 13 0xede9382014621818b80e1aac3b5004238ee4b8180000000826df898b500223c69bd01a6cf299f82037caa0281e045857802411e34dc80c37caa0280826032dd00a))))
  h (by decide +kernel)
end G75E6z03
namespace G75E7z00
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 6))) (.branch 2 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 6))) (.neg (.var 9))))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))))) (.branch 4 (.leaf (.le (.num 0) (.var 8))) (.branch 5 (.leaf (.le (.num 0) (.add (.var 6) (.var 7)))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 6)) (.mulL (2) (.var 7))) (.mulL (-4) (.var 9))) (.neg (.var 10)))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 1))) (.branch 8 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.add (.num 16) (.var 0)))))) (.branch 10 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 3)) (.mulL (-2) (.var 5))) (.var 8))) (.le (.num 0) (.add (.add (.var 3) (.mulL (2) (.var 5))) (.neg (.var 8)))))) (.branch 11 (.leaf (.both (.le (.num 0) (.var 4)) (.le (.num 0) (.neg (.var 4))))) (.leaf (.le (.num 0) (.add (.add (.var 6) (.var 8)) (.neg (.var 10))))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.alt (.le (.num 0) (.var 10)) (.le (.num 0) (.add (.var 7) (.var 10))))) (.branch 14 (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.both (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.le (.num 0) (.neg (.var 10)))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 10))) (.le (.num 0) (.neg (.var 10))))))))) (.branch 16 (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 16)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 48)) (.var 7)) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.neg (.num 64)) (.var 11))))))) (.branch 17 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 16)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 16)) (.var 7)) (.neg (.var 8))) (.var 10))) (.both (.le (.num 0) (.add (.add (.var 7) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.add (.neg (.var 7)) (.var 8)) (.neg (.var 10)))))))) (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 16)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.le (.num 0) (.add (.add (.add (.neg (.num 16)) (.var 7)) (.neg (.var 8))) (.var 10))))))))) (.branch 21 (.branch 19 (.leaf (.le (.num 0) (.var 2))) (.branch 20 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 2)) (.mulL (31) (.var 6))) (.mulL (-8) (.var 7))) (.mulL (4) (.var 10))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-323585305) (.var 0))) (.mulL (-242688979) (.var 1))) (.mulL (-14556452) (.var 2))) (.mulL (801061750) (.var 3))) (.mulL (485377956) (.var 4))) (.mulL (-727768803) (.var 6))) (.mulL (-1720979) (.var 7))) (.mulL (-799340776) (.var 8))) (.mulL (974380117) (.var 9))) (.mulL (-59086295) (.var 11))))))) (.branch 22 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))) (.branch 23 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 5)))) (.le (.num 0) (.var 5)))) (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.num 1)) (.var 5))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 15 (.step 21 (.step 13 (.sum 41 11 0x7427b8aa06afbf3b760541c2caeb80e000000041400348526021cee47a402a9a4c28c81ebe93e3a003568d38a00000de1d2404873b91e980c) (.sum 42 11 0x73b91e980c39dc8f4805400d21498087427b8aa008000000082801bc3a480932ad3c528005f49f1d00697df9dbb02a26930a320781c2caeb80e)) (.step 22 (.sum 13 4 0x402201902702c) (.step 16 (.step 12 (.sum 41 12 0x39dc8f4c066b6aff7a002fbf3b7600800000008280e16575c075f49f1d0081cee47a402a06f0e920244d2614640f5f49f1d0062fbf3b7b011d09ee2a802) (.sum 42 12 0x26930a32078e7723d2015585908b0061d09ee2a8021cee47a6032005c9cc800070b2bae0397d27c74020000000020a006f0e920265f7e76ec010541d021808)) (.step 16 (.sum 42 13 0x1616422c01226930a3207806f0e920261cee47a6030000000082839dc8f480541c95b8f0041507408605a005c9cc800070b2bae03838595d98207427b8aa00ac2c845802c) (.step 14 (.step 23 (.sum 13 4 0x817204d00881c) (.sum 42 12 0x39dc8f480541c2caeb80e000000020a1d09ee2a8021cee47a6032fa4f8e802e003485260217d27c740120034851c0109a4c28c81ecab4f14a00006f0e92024)) (.step 14 (.sum 13 4 0x40e20aa058812) (.step 14 (.sum 41 12 0x39dc8f4c062ac3143e085a436ec902c06f0e92024000000041426930a32078f1c42f1005d316fa081c0e16575c07157bccb202afbf3b76008e7723d2015) (.step 13 (.sum 42 13 0x15b06f7180026930a3207873b91e980c070b2bae03800000008287427b8aa06afbf3b7b02c00348526070000000282a01bc3a480917df9dbd81200348526080e7723d2015) (.step 23 (.sum 13 4 0x409c0b9034804) (.sum 42 12 0x3485260200000000828070b2bae0397d27c7401226930a3207800d21470041cee47a6030e7723d20157427b8aa00b2ad3c5280001bc3a48092fa4f8e802e)))))))))) (.step 15 (.step 12 (.sum 41 12 0xbefcedec045f49f1d007afa4f8e80301c2caeb80e000000041426930a32041cee47a402b7df9dbb00403787490121cee47a60335b57fbd001d09ee2a802) (.sum 42 12 0xcab4f14a001d09ee2a8025f49f1d00797df9dbb004070b2bae03873b91e980c003485260217d27c74018000000020a0e7723d201526930a3204006f0e92024)) (.step 15 (.step 21 (.step 13 (.sum 41 12 0xe84f71540d070b2bae038a83a04302d616422c006befcedd815000000020a1349851902038595d981e037874901339dc8f48054e7723d30182fbdba2000) (.sum 42 12 0x20a038595d981e26930a3204254799ee00001bc3a48099d09ee2a80239dc8f48054541d02181b5f7e76ec0a873b91e980c070b2bae039b58124d81a)) (.step 14 (.step 13 (.sum 41 12 0xe16575c077427b8aa0693498519020541d02181639dc8f4c0639dc8f48056fbf3b76009616422c01c1c2caecc0f01bc3a480985f7b7440000000000828) (.sum 42 12 0x39dc8f480557df9dbb00401bc3a48099b58124d81c7427b8aa0081c2caeb80e1507408606c9a4c28c810951e67b800000000008281cee47a603038595d981e)) (.step 14 (.step 22 (.sum 13 4 0x8162019026804) (.sum 13 4 0x4152072058812)) (.step 14 (.step 13 (.sum 41 12 0x73b91e900a8e1657660780de1d2404d7df9dbb004dac0926c0b000000020a2634cd14005616422c01c39dc8f4c06070b2bae03934985190209ef87a081a) (.sum 12 2 0x81c81b)) (.step 22 (.sum 13 4 0x40340b1008813) (.step 13 (.sum 42 13 0x541d02181c6d604936049d09ee2a81a39dc8f480541c2caeb80e0e165766078000000082826930a3204073b91e980cdac0926c0b0378749282a20f6af0e00006f0e92026) (.sum 42 12 0x1cee47a60309a4c28c8105f7e76ec0100000000828150740860701c2caeb80e7427b8aa008e7723d20150e165766079b58124d81a01bc3a4809a54799ee000))))))) (.step 17 (.sum 42 11 0x1d09ee2a802070b2bae07b2ad3c52800000000020a09a4c28c8220034852602073b91e980c39dc8f480557d27c740065f7e76ec01006f0e92024) (.step 17 (.step 12 (.sum 41 12 0xbefcedec0401bc3a4809038595d703ce7723d2015e84f7154015f49f1d0088000000105073b91e980cbe93e3a00c26930a32042fbf3b76009adabfde800) (.sum 42 12 0x26930a3204006f0e920267427b8aa008000000082839dc8f4805473b91e980c15074086022005c9cc800070b2bae0797d27c74022585908b00617df9dbb004)) (.step 21 (.step 13 (.sum 41 12 0x73b91e900adf7e76ec0aac2c845800c0000000828e84f71540d01bc3a480985f7b7440009a4c28c8102a0e810c0b1cee47a603070b2bb30441c2caeb81e) (.sum 42 12 0x1507408606ce7723d2015951e67b800038595d9822070b2bae07873b91e980c000000020a1d09ee2a80226930a3204006f0e920266d6049360697df9dbb02a)) (.step 14 (.step 13 (.sum 41 12 0x378749013585908b007038595d703d7df9dbb00473b91e900a800000020a3a13dc5503473b91e980c2a0e810c0b0bef6e88001349851902038595d9822) (.sum 42 12 0x6d6049360717df9dbb0040e1657660881c2caeb81e39dc8f4805654799ee0001cee47a6031d09ee2a802000000020a006f0e9202626930a32040541d02181b)) (.step 14 (.step 22 (.sum 13 4 0x402204d00d02c) (.sum 13 4 0x40e40b102482a)) (.step 14 (.step 13 (.sum 41 12 0xb0b211600e1cee47a6032634cd1400406f0e92026000000041439dc8f48056fbf3b76009b58124d8164d26146408070b2bae0793df0f4103438595d9822) (.sum 12 2 0x81c81b)) (.step 22 (.sum 13 4 0x402204d00d02c) (.step 13 (.sum 42 13 0x1d09ee2a81a1507408607083dabc380039dc8f4805406f0e920261cee47a60300000000828dac0926c0b09a4c28c8100de1d24a0a81c2caeb81e6d60493604838595d9822) (.sum 42 12 0xe165766088e7723d201526930a3204254799ee000150740860717df9dbb0047427b8aa0081c2caeb81e6d60493606806f0e920261cee47a60300000000828))))))))))))
  h (by decide +kernel)
end G75E7z00
namespace G75E7z03
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.var 10))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 7))) (.neg (.var 10))))))) (.branch 4 (.leaf (.le (.num 0) (.var 4))) (.branch 5 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 7)) (.mulL (2) (.var 8))) (.mulL (-4) (.var 10))) (.neg (.var 11))))) (.leaf (.le (.num 0) (.var 1)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 12))) (.branch 8 (.leaf (.le (.num 0) (.add (.num 16) (.var 0)))) (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 4)) (.mulL (-2) (.var 6))) (.var 9))) (.le (.num 0) (.add (.add (.var 4) (.mulL (2) (.var 6))) (.neg (.var 9)))))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.neg (.num 64)) (.var 5)))) (.leaf (.le (.num 0) (.add (.var 4) (.neg (.var 10)))))) (.branch 12 (.leaf (.le (.num 0) (.add (.add (.num 64) (.var 2)) (.neg (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 128)) (.var 5))) (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.num 80) (.neg (.var 8))) (.var 9)) (.neg (.var 11)))) (.le (.num 0) (.add (.add (.add (.neg (.num 144)) (.var 8)) (.neg (.var 9))) (.var 11))))))))))) (.branch 19 (.branch 16 (.branch 14 (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 5))) (.var 9)) (.var 11))) (.le (.num 0) (.add (.add (.add (.var 1) (.mulL (2) (.var 5))) (.neg (.var 9))) (.neg (.var 11)))))) (.branch 15 (.leaf (.le (.num 0) (.add (.add (.add (.var 7) (.mulL (2) (.var 9))) (.mulL (-4) (.var 10))) (.neg (.var 11))))) (.leaf (.le (.num 0) (.var 3))))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 3)) (.mulL (31) (.var 7))) (.mulL (-8) (.var 8))) (.mulL (4) (.var 11))))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-323585305) (.var 0))) (.mulL (-242688979) (.var 2))) (.mulL (-14556452) (.var 3))) (.mulL (-198938251) (.var 4))) (.mulL (485377956) (.var 5))) (.mulL (-727768803) (.var 7))) (.mulL (-1720979) (.var 8))) (.mulL (-799340776) (.var 9))) (.mulL (974380117) (.var 10))) (.mulL (-59086295) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 22) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 23)) (.var 6)))))))) (.branch 22 (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 4))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.num 41) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 42)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))))) (.branch 24 (.branch 23 (.leaf (.alt (.le (.num 0) (.add (.num 44) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 45)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.le (.num 0) (.add (.neg (.num 1)) (.var 10)))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.add (.num 45) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 46)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 82) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 83)) (.var 11))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 18 (.step 19 (.step 20 (.step 21 (.sum 14 10 0x800881140a10122098808202902460a881a) (.step 12 (.sum 14 10 0x2099024202881ae00980440608082045028) (.step 12 (.sum 43 13 0x17d27c7401a00000001044c71c17aa01039dc8f4c0b286966ff81200de1d2403cbe5f5e7a0a0be93e3a00574070990002038595d701817b71d160184d2614640c17d27c74008) (.step 12 (.step 22 (.sum 14 8 0x606980ae009018a0b0808c049804) (.sum 42 14 0x2f6e3a2c0440000001022d113d62a0b1349851900e5edc7458091d2594b3004cb4ef7720a873b91e880a397384f80a00de1d2401e39dc8f4c05838595d700c1cee47a206873b91e8808)) (.sum 15 8 0xe004a0a0809081a20102061802080a))))) (.step 12 (.sum 14 9 0x80a406081a6044804609b024a00881c) (.step 12 (.sum 42 13 0x19f2432e81220b09d42008000000182256cad6f20591c955d08065f49f1d00717d27c7401a009d8f720a293ed1e080073b91e960617d27c7400a0534aed807854860c280c) (.step 12 (.step 23 (.sum 42 14 0x408ad0963a201203787490079dc043b981a776a19320a3a13dc5502e77010ee6060bdb8e8b01139dc8f4c059dc043b980aad837b8c00038595d700c4d2614640397b71d16024) (.sum 15 10 0xc0d382ea0482020c02180a504cc04880c2811)) (.sum 41 13 0x110e34cb00200000004110e1657660607f9743d024addf62501c1502530c0226930a32038bdb8e8b00c73b91e98162ce1301c0501bc3a4808038595d701859c260381a))))) (.step 24 (.step 12 (.sum 14 7 0x80a206983020708044062802) (.step 12 (.sum 41 13 0x134985190185edc7458136d70cc9c0022bb5d02024595c84f0027f5349480d39dc8f4c059fba8fbf038000000102200690a4c043fa9a4a40281bc3a4803c38595d700c) (.step 12 (.step 20 (.sum 44 13 0x32ba5d9c0082b154d6d8286cbde26400a0c538c7080c438151d780e3a0384c801832a0fd62816005c0cb9804298072e6826030965fe01ea6dac76c812000000038226cbde26401a) (.step 23 (.sum 41 13 0x8225f49f1d00d2fa4f8e806038595d70195b06f718004d2614640701bc3a480797ecbf0705073b91e9816e84f7154172fa4f8e802a12dd5170245edc745826) (.sum 14 8 0x20210186012830602b82e606b012))) (.sum 41 13 0x5edc7458268871a658011670980e02870b2bb30302a04a618044d261464070ff2e87a0495bbec4a038000000082203787490101670980e068e7723d302c1c2caeb80c)))) (.step 25 (.sum 43 13 0x38595d700c26930a3201cbe93e3a002873b91e980b000d214980817b71d1604cbe5f5e7a0c9cefab9780200de1d2401e00000002045946348d600286966ff8092fa4f8e801a) (.step 12 (.sum 43 14 0x11c955d0808800000030227735940c01518e42ba800014d2bb600f3b73662981c8e4aae840492f40a2640615b2b5bc80b402f931900273b91e9601c009d8f72021dcd650300d0a90c18500c) (.step 12 (.sum 43 13 0xbdb8e8b02626930a320301cb9c27c070d0642e0c18000000010223a4b296600904c27c6a0001c2caeb806073b91e880a1cee47a602c0378749007800690a4c04073b91e881a) (.step 12 (.sum 44 13 0xb8197300418a718e100c0612cbfc01e8702a3af00e5300e5cd0266574bb3800832a0fd5b80a00000007022fd05624783250b02c9183032a0fd5b81aca31a46b0186541fac5016) (.sum 41 13 0xbdb8e8b02673b91e980b4d261464038e7723d1014143daa4804000000081146fcc8ae0717ec5cb706070b2bb301806f0e920101cee47a2069c598dfb00438595d700c))))))) (.step 12 (.sum 41 13 0x1b5c332700000000008111657213c00a6930a3201ce7723d301600690a4c040e16575c0317b71d1600c0de1d2401e7eea3efc0e3fa9a4a4069fd4d25201515dae81018) (.step 12 (.sum 43 14 0x1a0c85c181241309f1a800001a42930100e16575c03073b91e980b073b91e881a0e7723d10144d261464060e92ca59802072e709f01c4bd0289900c0000000408806f0e9200f1a0c85c1810) (.step 12 (.sum 43 14 0x1c2caeb8060e7723d30165ef6aa41028037874900789a4c28c807473f8d2b02400000002044936f2e8800039dc8f440d04c9a06a018473f8d2b02009c7c5fa02039dc8f440500d0c13a804) (.sum 41 14 0xe1657660300de1d240200a1ed524024d26146403afd8b96e04873b91e881a8df9915c0e0e16575c031c598dfb004e7723d30165fb172dc085f46f39a018000000204473b91e880a)))))
  h (by decide +kernel)
end G75E7z03
namespace G75E8z00
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 6))) (.neg (.var 9)))))) (.branch 3 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))) (.branch 4 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.var 6) (.var 7))))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.var 1))) (.branch 7 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.add (.num 32) (.var 0)))))) (.branch 9 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 3)) (.mulL (-2) (.var 5))) (.var 8))) (.le (.num 0) (.add (.add (.var 3) (.mulL (2) (.var 5))) (.neg (.var 8)))))) (.branch 10 (.leaf (.both (.le (.num 0) (.var 4)) (.le (.num 0) (.neg (.var 4))))) (.leaf (.le (.num 0) (.add (.add (.var 6) (.var 8)) (.neg (.var 10))))))))) (.branch 16 (.branch 13 (.branch 12 (.leaf (.alt (.le (.num 0) (.var 10)) (.le (.num 0) (.add (.var 7) (.var 10))))) (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.both (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.le (.num 0) (.neg (.var 10))))))) (.branch 14 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 10))) (.le (.num 0) (.neg (.var 10))))))) (.branch 15 (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 32)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 96)) (.var 7)) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.neg (.num 128)) (.var 11))))))) (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 32)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.le (.num 0) (.add (.add (.add (.neg (.num 32)) (.var 7)) (.neg (.var 8))) (.var 10))))))))) (.branch 19 (.branch 17 (.leaf (.le (.num 0) (.var 2))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 2)) (.mulL (31) (.var 6))) (.mulL (-8) (.var 7))) (.mulL (4) (.var 10))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-331197136) (.var 0))) (.mulL (-248397852) (.var 1))) (.mulL (-14439113) (.var 2))) (.mulL (824312868) (.var 3))) (.mulL (496795702) (.var 4))) (.mulL (-977181815) (.var 6))) (.mulL (-824312873) (.var 8))) (.mulL (1000000000) (.var 9))) (.mulL (-57756450) (.var 11))))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 5)))) (.le (.num 0) (.var 5)))) (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.num 1)) (.var 5))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 14 (.step 19 (.step 12 (.sum 41 10 0x1d9c8036026767200e00aee6b28000c000000020913bdaad003806e2964820c48810901306e29644033122042900dd1f4e3b800) (.sum 42 10 0x1b8a592080767200e00a624408480989ded56801c62440852061dcd6500002ebb2ccee000000000082406e29644030ece401b013)) (.step 20 (.sum 13 4 0x408a012050806) (.step 12 (.sum 42 11 0x9ded56801c06e296440300000002826c48810a40a0767200e00a00000002091dcd650001801b8a592080ece401b01362440852041d1f4e3b800) (.step 21 (.sum 13 4 0x408a01103102a) (.sum 42 11 0x1dcd6500002c48810a40a989102148100000000a0981b8a59100c01b8a592080ece401b013000000020909ded56801c1d9c803802baecb33b800))))) (.step 14 (.step 11 (.sum 42 12 0x7735940000806e296482062440852020ece401b01362440852070000000082462440852059891021200406e2964403225bb127000277b55a0038767200e00a) (.sum 42 12 0x14a7c2d80216d85c82816a1aefd680001b8a59100c1d9c8038029dcd6500002277b55a0039891021200401b8a592088000000082462440852070ece401b013)) (.step 14 (.step 19 (.step 12 (.sum 41 12 0x3714b24112a796968000a53e16c028767200e00ab6c2e41403000000020906e296480398910212026ee6b28000c06e296440313bdaad001cece401b013) (.sum 42 12 0x7735940000ad95b0100006244084809800000008241d9c8038028ece401b013700934e2060529f0b601901b8a5920883714b2401c06e296440309ded56800e)) (.step 20 (.sum 13 4 0x8142019022804) (.step 12 (.step 13 (.sum 41 12 0x54f2d2d0005b61720a068ece401c0143714b2401cee6b28000c14a7c2d80513bdaad001d89102120040dc52c88063b39006c04c0dc52c90440000000824) (.step 13 (.sum 13 4 0x41340a1034810) (.step 13 (.sum 41 12 0xc488109002277b55a003a326c5af030c3a02288020dc52c8806000000020900dc52c90456d85c8281a767200d8099d9c80380286e29648039c024d38814) (.sum 42 13 0x529f0b601a3b39006c04c06e29648223f212c400003714b26826700934e20403714b2401ce01269c40a0767200e00a277b55a00381b8a59100c00000002091dcd6500018)))) (.sum 42 12 0x62440848010529f0b60197735940000806e29648221d9c80380283714b2401c3b39006c04ed95b01000006e296440309ded56800e700934e20600000000824)))) (.step 15 (.sum 42 10 0x6e29644071891021200462440852018767200e00a000000020909ded56801e7735940000baecb33b80001b8a592080ece401b013) (.step 15 (.step 11 (.sum 42 12 0x773594000081b8a59101c01b8a59208225bb12700062440848011891021481e3b39006c04d891021480800000002090767200e00a624408520589ded56800e) (.sum 42 12 0x6244084801006e296482262440852078529f0b60087735940000800000008243b39006c04d6d85c82816a1aefd68000767200e00a277b55a00381b8a59101c)) (.step 19 (.step 12 (.sum 41 12 0xb6c2e414033b39006c04c3714b22038767200e00a03714b24110dc52c9007953cb4b400189102120260000000412773594000613bdaad001c529f0b6014) (.sum 42 12 0x3b39006c04d89102120261d9c803802ad95b0100000dc52c900789ded56800e00000002091c024d3881801b8a5920881b8a59101c77359400008529f0b6019)) (.step 20 (.sum 13 4 0x408a01a050804) (.step 12 (.step 13 (.sum 41 12 0x767200d809800000020900dc52c90443714b2401e54f2d2d0005b61720a0683714b220398910212004ee6b28000c277b55a0038a53e16c028767200e00a) (.step 13 (.sum 13 4 0x40d209a050810) (.step 13 (.sum 41 12 0x41201b8a5920893bdaad001c3714b2401e0dc52c880e30e808a200b8049a7102919362d7818b6c2e4140d3b39006c04cece401c0158910212004) (.sum 42 13 0xfc84b10000000000020901b8a59101c0dc52c90078767200e00ae01269c40a09ded56800e77359400060529f0b601a0dc52c9a098ece401b013700934e204006e2964822)))) (.sum 42 12 0xb656c040000000000082462440848010ece401b0131d9c8038029dcd650000206e29644071c024d3881801b8a5920883714b2401e277b55a0038529f0b6019)))))))))
  h (by decide +kernel)
end G75E8z00
namespace G75E8z03
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 6))) (.branch 2 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 6))) (.neg (.var 9))))))) (.branch 4 (.leaf (.le (.num 0) (.var 4))) (.branch 5 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 6)) (.mulL (2) (.var 7))) (.mulL (-4) (.var 9))) (.neg (.var 10))))) (.leaf (.le (.num 0) (.var 1)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 2))) (.branch 8 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.add (.num 32) (.var 0)))))) (.branch 10 (.leaf (.le (.num 0) (.add (.neg (.num 128)) (.var 5)))) (.branch 11 (.leaf (.le (.num 0) (.add (.var 4) (.neg (.var 9))))) (.leaf (.le (.num 0) (.add (.add (.num 128) (.var 2)) (.neg (.var 5))))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 256)) (.var 5))) (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.num 160) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.le (.num 0) (.add (.add (.add (.neg (.num 288)) (.var 7)) (.neg (.var 8))) (.var 10))))))) (.branch 14 (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 5))) (.var 8)) (.var 10))) (.le (.num 0) (.add (.add (.add (.var 1) (.mulL (2) (.var 5))) (.neg (.var 8))) (.neg (.var 10)))))) (.leaf (.le (.num 0) (.add (.add (.add (.var 6) (.mulL (2) (.var 8))) (.mulL (-4) (.var 9))) (.neg (.var 10))))))) (.branch 16 (.leaf (.le (.num 0) (.var 3))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 3)) (.mulL (31) (.var 6))) (.mulL (-8) (.var 7))) (.mulL (4) (.var 10))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-331197136) (.var 0))) (.mulL (-248397852) (.var 2))) (.mulL (-14439113) (.var 3))) (.mulL (-175687133) (.var 4))) (.mulL (496795702) (.var 5))) (.mulL (-977181815) (.var 6))) (.mulL (-824312873) (.var 8))) (.mulL (1000000000) (.var 9))) (.mulL (-57756450) (.var 11)))))))) (.branch 21 (.branch 19 (.leaf (.alt (.le (.num 0) (.add (.num 89) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 90)) (.var 8))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.num 166) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 167)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4))))))) (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.add (.num 83) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 84)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 90) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 91)) (.var 8)))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.le (.num 0) (.add (.neg (.num 1)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 18 (.step 12 (.sum 14 7 0x81a2070804a0090182029824) (.step 12 (.sum 42 12 0x767200e0060fb528cb8060529f0b60788dbd95200262440852029891021481a58d580a8033ecce89e000000000060884b743d801262440852070529f0b300e) (.step 12 (.sum 44 13 0x575deab281a1635602a00c00000001822575deab280a0529f0b300e47e980ec0241b1509ee0021d1f4e3b8083a3e9c770180fb528cb806014a7c2d81e1d9c803801082511514012) (.sum 40 13 0x6e29648201b8a59100e12dd0f601853c62ee806767200d81ab68f5560023373a4c800767200e00c767200d80a121bd1700892bd97e81c9ded5680100000000822)))) (.step 19 (.step 20 (.sum 42 12 0x747d38ee0018910214826277b55a004000000008221d9c8038031dcd6500014894f10380498910211828624408520281b8a59100e6244085206806e296481e) (.step 21 (.sum 42 13 0x9ded5680103b9aca000a81b8a59100e894f10380486c5427b80001b8a592079891021480a4476a352098767200e00c6244085206853c62ee8281dcd65000200000000822) (.step 12 (.sum 42 13 0x1891021481a0dc52c900aa9bae41c01801b8a5920801b8a59100e77359400012d95b010000277b55a0041a49a7a68266244085202800000008221d9c803805853c62ee828) (.step 12 (.sum 42 13 0x53c62ee828277b55a0061891021481a69269e9a099dcd6500004b656c040000767200e00c6244085202a253c40e0120dc52c900a8000000082206e2964403806e2964820) (.step 12 (.step 22 (.step 23 (.sum 41 12 0xdc52c880701b8a59207a253c40e048767200d81a4ef6ab4008773594000bba3e9c77000767200e00c3b39006c0514f18bba0a00000001044767200d826) (.sum 14 8 0x601180ae0b8808406282c606b012)) (.step 24 (.sum 42 10 0x14f18bba0a006e296481e277b55a0040ece401b016ebb2ccee001dcd65000041d9c80340c01b8a59100e00000002089891021482c) (.sum 42 12 0x208baecb33b8001d9c80360989ded56801006e29644039129e20702c1d9c80380c1dcd650000401b8a59207853c62ee8281d9c8036068767200d80a))) (.sum 42 13 0x9ded5680101d9c8038031c024d3880a06e2964403a12c3dee82614f18bba0a1dcd65000040dc52c900629365a5601200000002089c024d3881ab656c04000006e2964820)))))) (.step 12 (.sum 42 12 0x767200e004014a7c2d81e14a7c2cc03becce89e000624408520688dbd95200262440852070fb528cb80658d580a805800000018226bb29008061891021480a) (.step 12 (.sum 42 12 0x35d948040903b3900681c0ece401a02853c62ee8061d9c80380583b3900681aa1ab8c6c0000000000822277b55a0060eff24e600401b8a5920781b8a59100e) (.step 12 (.sum 41 13 0x6e296481e4ef6ab400838696fd6008459b9b30083b3900681a29e317740306e2964403800000010454dd720e0181d9c80340529bae41c023731361d04c767200e016) (.sum 40 13 0x53c62ee8066eaca538005a89df200200000008223b3900681a06e2964820693bbb90243714b240189ded5680103b3900680a1b8a59100e8dd80bc81c767200e016))))))
  h (by decide +kernel)
end G75E8z03
namespace G75E9z00
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 6))) (.neg (.var 9)))))) (.branch 3 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))) (.branch 4 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.var 6) (.var 7))))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.var 1))) (.branch 7 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.add (.num 32) (.var 0)))))) (.branch 9 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 3)) (.mulL (-2) (.var 5))) (.var 8))) (.le (.num 0) (.add (.add (.var 3) (.mulL (2) (.var 5))) (.neg (.var 8)))))) (.branch 10 (.leaf (.both (.le (.num 0) (.var 4)) (.le (.num 0) (.neg (.var 4))))) (.leaf (.le (.num 0) (.add (.add (.var 6) (.var 8)) (.neg (.var 10))))))))) (.branch 16 (.branch 13 (.branch 12 (.leaf (.alt (.le (.num 0) (.var 10)) (.le (.num 0) (.add (.var 7) (.var 10))))) (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.both (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.le (.num 0) (.neg (.var 10))))))) (.branch 14 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 10))) (.le (.num 0) (.neg (.var 10))))))) (.branch 15 (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 32)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 96)) (.var 7)) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.neg (.num 128)) (.var 11))))))) (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 32)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.le (.num 0) (.add (.add (.add (.neg (.num 32)) (.var 7)) (.neg (.var 8))) (.var 10))))))))) (.branch 19 (.branch 17 (.leaf (.le (.num 0) (.var 2))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 2)) (.mulL (31) (.var 6))) (.mulL (-8) (.var 7))) (.mulL (4) (.var 10))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-326854385) (.var 0))) (.mulL (-245140789) (.var 1))) (.mulL (-14249783) (.var 2))) (.mulL (824615356) (.var 3))) (.mulL (490281576) (.var 4))) (.mulL (-1000000001) (.var 6))) (.mulL (-824615359) (.var 8))) (.mulL (1000000000) (.var 9))) (.mulL (-56999131) (.var 11))))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 5)))) (.le (.num 0) (.var 5)))) (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.num 1)) (.var 5))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 14 (.step 19 (.step 12 (.sum 41 10 0x3b9aca01001dcd65000183a7234d4050000000209137b66f103989350df806c49a86f0133a7234d004c0d96f370401b2de6d80c) (.sum 42 10 0xee6b2802001dcd6500002624d437809806cb79b820624d437e060000000082426f6cde2070e9c8d3401306cb79b603074e469a80a)) (.step 20 (.sum 13 4 0x40340a1022804) (.step 12 (.sum 42 11 0x6cb79b820624d437e041dcd650001826f6cde2071dcd65008003a7234d004c0000000824c49a86fc0a01b2de6d80c0000000609874e469a80a) (.step 21 (.sum 13 4 0x402204503102a) (.sum 42 11 0x1dcd65000020000000209189350df81001b2de6e08074e469a80a00000006098e9c8d34013ee6b2802003126a1bf02a06cb79b60309bdb37881c))))) (.step 14 (.step 11 (.sum 42 12 0x77359400008000000082401b2de6e08189350df81c624d437e02074e469a80a26f6cde203a3077921000624d437801189350df81606cb79b6030e9c8d34013) (.sum 42 12 0x6cb79b603000000008243a7234d004ddcd650000201b2de6e08989350de0041d391a6a0296e07271816a55fcb880005189b4a00826f6cde203989350df81c)) (.step 14 (.step 19 (.step 12 (.sum 41 12 0xee6b28000c624d4378098a31369402874e469a80ab703938c032e2a378800137b66f101c06cb79b822000000041206cb79b6031d391a68026365bcdc01c) (.sum 42 12 0x1d391a6a028e9c8d3401301b2de6e08989350de026b9c238b0001bf90dbb81800000002091dcd650000214626d280649bdb37880e06cb79b6030365bcdc01c)) (.step 20 (.sum 13 4 0x408a01100d028) (.step 12 (.step 13 (.sum 41 12 0x74e469a00981b2de6e08800000010489bdb37880e28c4da500a1d391a6a02bb9aca00030b8a8de20000d96f36c06624d4378012dc0e4e3034365bcdc01c) (.step 13 (.sum 13 4 0x40840a1034826) (.step 13 (.sum 41 12 0x74e469a009c9de01c20616abc91f005bf90dbb8141b2de6e00e26f6cde2038365bcdb01806cb79b8223a7234d40500000002093126a1bc0096e0727181a) (.sum 42 13 0x74e469a80a14626d2806b7f21b7702800000002090e9c8d340130d96f370071bf90dbb8107735940006006cb79b822428ca4b00009bdb37880e06cb79b6030365bcdd826)))) (.sum 42 12 0x624d4378011dcd6500002000000020901b2de6d80cb9c238b000074e469a80a0d96f370070e9c8d3401301b2de6e0885189b4a01926f6cde2039bf90dbb818)))) (.step 15 (.sum 42 10 0x624d437e0180000000824773594000089bdb37881e3a7234d004c06cb79b820ee6b280200189350de00406cb79b607074e469a80a) (.step 15 (.step 11 (.sum 42 12 0x624d437e020000000082477359400008e9c8d3401301b2de6e0801b2de6d81c8c1de48400189350df81e26f6cde203989350df816624d437801074e469a80a) (.sum 42 12 0x14626d2802074e469a80a624d437801006cb79b82226f6cde20396e0727181600000002090e9c8d3401306cb79b607189350df81ea55fcb88001dcd6500002)) (.step 19 (.step 12 (.sum 41 12 0xd96f36c0e2e2a3788000a3136940296e07271806ee6b28000c01b2de6e088e9c8d35014000000082474e469a009a6f6cde20386cb79b803d89350de026) (.sum 42 12 0x1b2de6e0881b2de6d81c00000002090365bcdc01e6fe436ee062e708e2c0003a7234d004d89350de02614626d280649bdb37880e7735940000874e469a80a)) (.step 20 (.sum 13 4 0x40340a1008811) (.step 12 (.step 13 (.sum 41 12 0xd96f36c0e14626d28052dc0e4e3034000000082474e469a0098d96f37007937b66f101c06cb79b822ee6b28000c624d4378010e9c8d35014b8a8de2000) (.step 13 (.sum 13 4 0x8142069020826) (.step 13 (.sum 41 12 0xc49a86f0020000000209137b66f101c06cb79b822dfc86ddc0a06cb79b6072dc0e4e303474e469a80a5aaf247c010d96f37007a4ef00e1030e9c8d34013) (.sum 42 13 0x365bcdd826428ca4b00009bdb37880e0d96f37007874e469a80a6fe436ee0437f21b770283a7234d004c5189b4a01a06cb79b6071dcd65000180000000209006cb79b822)))) (.sum 42 12 0xb9c238b000074e469a80a14626d2806400000008246fe436ee0601b2de6d81c624d43780109bdb37880e3a7234d004ddcd65000020d96f37007806cb79b822)))))))))
  h (by decide +kernel)
end G75E9z00
namespace G75E9z02
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 7))) (.neg (.var 10)))))) (.branch 3 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 4))))) (.branch 4 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 7)) (.mulL (2) (.var 8))) (.mulL (-4) (.var 10))) (.neg (.var 11)))))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.var 1))) (.branch 7 (.leaf (.le (.num 0) (.var 12))) (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 4)) (.mulL (-2) (.var 6))) (.var 9))) (.le (.num 0) (.add (.add (.var 4) (.mulL (2) (.var 6))) (.neg (.var 9)))))))) (.branch 9 (.leaf (.le (.num 0) (.add (.neg (.num 128)) (.var 5)))) (.branch 10 (.leaf (.le (.num 0) (.add (.var 4) (.neg (.var 10))))) (.leaf (.le (.num 0) (.add (.add (.num 128) (.var 2)) (.neg (.var 5))))))))) (.branch 16 (.branch 13 (.branch 12 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 384)) (.var 5))) (.alt (.le (.num 0) (.add (.num 128) (.neg (.var 5)))) (.le (.num 0) (.add (.var 2) (.neg (.var 5))))))) (.leaf (.both (.le (.num 0) (.add (.add (.var 8) (.neg (.var 9))) (.var 11))) (.le (.num 0) (.add (.add (.neg (.var 8)) (.var 9)) (.neg (.var 11))))))) (.branch 14 (.leaf (.le (.num 0) (.add (.add (.add (.var 0) (.neg (.var 5))) (.var 7)) (.var 9)))) (.branch 15 (.leaf (.alt (.le (.num 0) (.add (.var 0) (.neg (.var 5)))) (.le (.num 0) (.add (.add (.neg (.num 32)) (.var 7)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.le (.num 0) (.add (.neg (.num 2)) (.var 9)))))))) (.branch 19 (.branch 17 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 256)) (.var 5))) (.alt (.le (.num 0) (.add (.neg (.num 192)) (.var 0))) (.alt (.le (.num 0) (.add (.add (.add (.add (.num 96) (.neg (.var 1))) (.mulL (-2) (.var 5))) (.var 9)) (.var 11))) (.le (.num 0) (.add (.add (.add (.num 192) (.mulL (-2) (.var 5))) (.var 7)) (.var 9))))))) (.branch 18 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-326854385) (.var 0))) (.mulL (-245140789) (.var 2))) (.mulL (-14249783) (.var 3))) (.mulL (824615356) (.var 4))) (.mulL (490281576) (.var 5))) (.mulL (-1000000001) (.var 7))) (.mulL (-824615359) (.var 9))) (.mulL (1000000000) (.var 10))) (.mulL (-56999131) (.var 12))))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 6)))) (.le (.num 0) (.var 6)))) (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 16 (.step 11 (.step 19 (.sum 42 10 0x6cb79b603140fb1880003b56759c019dcd650001209bdb37c0580000000824d982d77809806cb79b82226f6cde206874e469a814) (.step 20 (.sum 13 4 0x814203d00c804) (.step 14 (.step 15 (.sum 42 11 0x6cb79b822773594020001b2de6d80c00000002093126a1bf0287735940007800000018261d391a6a05026f6cdf01626f6cde207189350df80e) (.step 21 (.sum 13 4 0x815207900880f) (.sum 42 11 0x1b2de6d80cc49a86fc0a80000001826ee6b2802001dcd650000226f6cde207026f6cdf0160000000209006cb79b822624d437e03874e469a814))) (.sum 42 10 0x3b56759c07189350de0041d391a6a05026f6cdf01601b2de6e089dcd650000206cb79b6032307792100026f6cde20680000000824)))) (.step 11 (.sum 12 2 0x816820) (.sum 42 10 0x3b56759c0181b2de6d80c01b2de6e0889bdb37881a7735940000874e469a816000000020931dd168800009bdb37c08189350de004))) (.step 16 (.step 11 (.step 19 (.sum 42 10 0x9bdb37c05b660b5de02606cb79b603140fb18800077359400048ed59d67006000000020909bdb37881a1d391a6a05006cb79b822) (.step 20 (.sum 13 4 0x814201101e806) (.step 14 (.step 15 (.sum 42 11 0x6cb79b82206cb79b603000000008241d391a6a0509bdb37881c77359400079dcd65008000000000609826f6cdf016624d437e03b126a1bf028) (.step 21 (.sum 13 4 0x402203d03d02a) (.sum 42 11 0x1b2de6d80c01b2de6e089dcd65000020000000209189350df80e1d391a6a0509bdb37881c09bdb37c0580000001826ee6b2802003126a1bf02a))) (.sum 42 10 0x1d391a6a0509bdb37881a7735940000a307792100009bdb37c058ed59d6701c06cb79b60300000000824624d437801006cb79b822)))) (.step 11 (.step 19 (.sum 42 10 0xd982d77809989350df80626f6cde208006cb79b822000000020901b2de6d80c1d391a6a051dcd65008001d391a66059dcd6500012) (.step 20 (.sum 13 4 0x407c0a1008806) (.step 15 (.sum 42 11 0x1b2de6d80c0000000209189350df80e0000000609874e469a8141d391a66059dcd65008007735940007b126a1bf02801b2de6e0889bdb378820) (.step 21 (.sum 13 4 0x407a01205481e) (.sum 42 11 0x82401b2de6e088000000182626f6cde20801b2de6d80c1d391a6605b126a1bf02aee6b2802001dcd6500002624d437e03874e469a814))))) (.sum 42 10 0x9bdb37c08006cb79b822624d43780111450a4600606cb79b603074e469a8167735940000874e469981ad1320d9c0000000000824))) (.step 16 (.sum 44 13 0x24876104814087e582380c1dab3ace0190000000282459ac8364002917a22d70000ed59d670087ae0945600430b4815a81a021f9609822652ed0c50102c80d83500a2c80d835020) (.sum 42 10 0x1b2de6e088ed59d6702000000002091dcd650000226f6cde206a3077921000624d43780101b2de6d80c1d391a6a05201aa7ad010))))
  h (by decide +kernel)
end G75E9z02
namespace G75E9z03
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 6))) (.branch 2 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 6))) (.neg (.var 9))))))) (.branch 4 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 4))))) (.branch 5 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 6)) (.mulL (2) (.var 7))) (.mulL (-4) (.var 9))) (.neg (.var 10))))) (.leaf (.le (.num 0) (.var 1)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 2))) (.branch 8 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.add (.num 32) (.var 0)))))) (.branch 10 (.leaf (.le (.num 0) (.add (.neg (.num 128)) (.var 5)))) (.branch 11 (.leaf (.le (.num 0) (.add (.add (.num 128) (.var 2)) (.neg (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 256)) (.var 5))) (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.num 160) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.le (.num 0) (.add (.add (.add (.neg (.num 288)) (.var 7)) (.neg (.var 8))) (.var 10))))))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 5))) (.var 8)) (.var 10))) (.le (.num 0) (.add (.add (.add (.var 1) (.mulL (2) (.var 5))) (.neg (.var 8))) (.neg (.var 10)))))) (.branch 14 (.leaf (.le (.num 0) (.add (.add (.add (.var 6) (.mulL (2) (.var 8))) (.mulL (-4) (.var 9))) (.neg (.var 10))))) (.leaf (.le (.num 0) (.var 3))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 3)) (.mulL (31) (.var 6))) (.mulL (-8) (.var 7))) (.mulL (4) (.var 10))))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-326854385) (.var 0))) (.mulL (-245140789) (.var 2))) (.mulL (-14249783) (.var 3))) (.mulL (824615356) (.var 4))) (.mulL (490281576) (.var 5))) (.mulL (-1000000001) (.var 6))) (.mulL (-824615359) (.var 8))) (.mulL (1000000000) (.var 9))) (.mulL (-56999131) (.var 11))))) (.leaf (.alt (.le (.num 0) (.add (.num 84) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 85)) (.var 7)))))))) (.branch 21 (.branch 19 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.num 90) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 91)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.add (.num 166) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 167)) (.var 10))))))) (.branch 22 (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.le (.num 0) (.add (.neg (.num 1)) (.var 9))))) (.branch 23 (.leaf (.alt (.le (.num 0) (.add (.num 165) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 166)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 128) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 129)) (.var 5))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 17 (.step 18 (.step 19 (.step 20 (.step 21 (.sum 42 12 0x8a28522c04989350de006773594000a989350df80a01b2de6e07074e469a80c624d437e0a189350df818773594020001b2de6d80e000000020809bdb378810) (.sum 14 8 0x202081880a982420290122099022)) (.step 11 (.sum 14 8 0x4058818209a002202080a4089824) (.step 11 (.sum 43 13 0x8203126a1bf014624d4378018c49a86fc0c3126a1bf0223126a1bf0101d391a6a0300365bcdc0e01b2de6d80e88ffbcfc004afb236780904ded9bc40b228a148b012) (.step 11 (.sum 42 13 0x9795f160024ded9bc404228a148b0160365bcdc070e9c8d3500c3a7234d0060e9c8d3400a00000004080365bcdb00e45142916023126a1bc0061f2eacc2002532919c828) (.sum 15 8 0x202420620012822101440218120816))))) (.sum 41 13 0x6cb79b81c02512a60091dcd6500028e9c8d35018773594001800000004103b9aca00088365bcdb01d89350de0064ded9bc4081dcd6502000ee6b28001111ff79f826)) (.step 11 (.sum 43 13 0x9bdb3788103126a1bf01406cb79b603989350df8112bec8d9e004e0d8d8380041d391a6a050c49a86f003006cb79b81c3126a1bf030624d437e0214ec2d92c0b00000000820) (.step 11 (.sum 43 13 0x189350df818137b66f102c624d437801989350df811189350df80800d96f37038afb236780100d96f36c07228a148b012e0d8d8380041d391a6a0300000000410189350df80a) (.step 11 (.sum 43 13 0x30b4815a810624d437e02c0000000a082532919c80932b5b58200410fcb04701c087e58260724dcf94f40c7ae094560063126a1bf010921d84120324dcf94f4057dfebbe6024) (.sum 15 8 0x600820588040818504440484057002))))) (.step 19 (.step 11 (.sum 14 7 0x80a2011016a009826206081a) (.step 11 (.sum 43 12 0xa31369101c05189b4a070c49a86fc0d15ead3cf80c81a9bc44000000000060802a87d118091d391a6981611ca28fc004624d437e028c49a86fc0c49b9f29a006) (.step 11 (.sum 13 6 0x1031026411404902c80a) (.sum 41 13 0x9bdb3788101b2de6e00b00000002080845f94d04d89350de0063a7234d0051d391a680600d96f3703c43c47480003a7234d4064f388a40008365bcdb01cc66e1e401a)))) (.step 22 (.sum 42 12 0x624d437e02800000008208a28522c04989350df82c01b2de6e0709bdb378810624d437801bb9aca00800624d437e0601b2de6d80e1d391a6a031dcd6500004) (.step 11 (.sum 43 12 0x36779be502d035378880024dcf94d003189350df8183126a1bf034239451f800828c4da4407189350df80a028c4da503857ab4f3e0500000000c101d391a69810) (.step 11 (.sum 43 12 0x3cc35f340083a7234d40503a7234cc0d52ae3301800624d437800c000000040801b2de6d807074e469980a36779be504c0365bcdc0703a7234cc0c137b66f1016) (.step 11 (.step 23 (.sum 42 10 0x208074e469a80cee6b280200189350df82601b2de6e071dcd65000043a7234d00b989350de00606cb79b60389bdb378810) (.sum 43 13 0x49b9f29e818043f2c13039eb82515801beff5df300032b5b5820049373e53d014921d841205000000014103126a1bf016ddd9087b05c624d437e02185a40ad408087e582380e)) (.sum 43 13 0x30a3d4dd81a0d96f36c01c36936a0a0b074e46998051d391a6a0141d391a6603006cb79b80788f467e94000d96f370016000000040409bdb37880425acdfbb001624d4378006)))))))
  h (by decide +kernel)
end G75E9z03
namespace G75E10z00
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 6))) (.neg (.var 9)))))) (.branch 3 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))) (.branch 4 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.var 6) (.var 7))))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.var 1))) (.branch 7 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.add (.num 64) (.var 0)))))) (.branch 9 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 3)) (.mulL (-2) (.var 5))) (.var 8))) (.le (.num 0) (.add (.add (.var 3) (.mulL (2) (.var 5))) (.neg (.var 8)))))) (.branch 10 (.leaf (.both (.le (.num 0) (.var 4)) (.le (.num 0) (.neg (.var 4))))) (.leaf (.le (.num 0) (.add (.add (.var 6) (.var 8)) (.neg (.var 10))))))))) (.branch 16 (.branch 13 (.branch 12 (.leaf (.alt (.le (.num 0) (.var 10)) (.le (.num 0) (.add (.var 7) (.var 10))))) (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.both (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.le (.num 0) (.neg (.var 10))))))) (.branch 14 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 10))) (.le (.num 0) (.neg (.var 10))))))) (.branch 15 (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 64)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 192)) (.var 7)) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.neg (.num 256)) (.var 11))))))) (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 64)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.le (.num 0) (.add (.add (.add (.neg (.num 64)) (.var 7)) (.neg (.var 8))) (.var 10))))))))) (.branch 19 (.branch 17 (.leaf (.le (.num 0) (.var 2))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 2)) (.mulL (31) (.var 6))) (.mulL (-8) (.var 7))) (.mulL (4) (.var 10))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-330309656) (.var 0))) (.mulL (-247732243) (.var 1))) (.mulL (-14074447) (.var 2))) (.mulL (822104031) (.var 3))) (.mulL (495464483) (.var 4))) (.mulL (-746642639) (.var 6))) (.mulL (-822104036) (.var 8))) (.mulL (1000000000) (.var 9))) (.mulL (-56297785) (.var 11))))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 5)))) (.le (.num 0) (.var 5)))) (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.num 1)) (.var 5))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 14 (.step 19 (.step 12 (.sum 41 10 0xec4181301406b61278200d6c24e4063b10604604c00000010496406e678004ec080600e62009fc801b1004fdf04ddcd6500018) (.sum 42 10 0x1d88302602800000008247735940000806b612782062009fbe098ec4181181306b612720309d8100c01cd0374d9e00188027f2018)) (.step 20 (.sum 13 4 0x814201100c811) (.step 12 (.sum 42 11 0x16406e678003b10604604c7620c0980a01ad849e0801ad849c80cc4013f900a1dcd65000180000000209188027f20100000000a0989d8100c01c) (.step 21 (.sum 13 4 0x408c0a9008818) (.sum 42 11 0x2826000000020907620c0980ac4013f900a81ad849c80c3b10604604c9d8100c01cd0374d9e001dcd650000201ad849e08188027f2010))))) (.step 14 (.step 11 (.sum 41 12 0xd6c24e4061d883026029d8830230260000000824c4013f7c026e36add6003b9aca0000588027f201c4ec080600762009fc80200d6c24f04188027f2016) (.sum 42 12 0x5b4a8d5005988027f201c06b61272030ec41811813276040300385088dda0087735940000988027ef8041d883026028000000082401ad849e08a20481c5000)) (.step 14 (.step 19 (.step 12 (.sum 41 12 0x35b093c1177359400061d8830230267620c0980ab6951aa0032760403003886e398a00035b093c01cc4013f7c131422376805000000010481ad849c80c) (.sum 42 12 0xd6c24f007000000008247735940000806b612782206b612720305088dda0196f6cc4b8060ec418118132760403003988027ef8261d88302602a70d0f9f000)) (.step 20 (.sum 13 4 0x40240a100c811) (.step 12 (.step 13 (.sum 41 12 0xc4013f7c020000000209035b09390184371cc5000ee6b28000c1d8830260280d6c24f0456d2a35401a1ad849e00e3b10604604d3b0201801c5088dda014) (.step 13 (.sum 13 4 0x41340a1034810) (.step 13 (.sum 41 12 0x94dc34780162009fbe0106b612780381ad849c80c035b093c1100000002092da546a8035bdb312e0143b10604c053b10604604d663bce20309d8100c00e) (.sum 42 13 0x35b093c01cded989700a07620c0980a77359400060ec418118131422376806806b61278222760403003835b093e82624feaa7c00000000008246f6cc4b80401ad849c80c)))) (.sum 42 12 0x142237680649d8100c00e9c343e7c001bdb312e018773594000087620c0980a3b10604604d88027ef8040d6c24f007006b6127822000000020901ad849c80c)))) (.step 15 (.sum 42 10 0x1ad849e08000000008247735940000988027ef80406b6127207340dd3678003b10604604d88027f20061d8830260289d8100c01e) (.step 15 (.step 11 (.sum 41 12 0xc4013f7c0262009fc807bb9aca0000588027f2016dc6d5bac0062009fc802035b0939038ec418118134ec080600700000002090ec4181301406b6127820) (.sum 42 12 0x8812071400006b612782206b61272071dcd65000022760403003988027f201e1d883026028ec418118135b4a8d5005800000008241422376802188027ef804)) (.step 19 (.step 12 (.sum 41 12 0x28446ed00a276040300386b6127803c1ad849c81c21b8e6280077359400062da546a800c0000000824035b093c1162009fbe099d8830230267620c0980a) (.sum 42 12 0xd6c24f00787620c0980a06b612720705088dda01962009fbe099dcd65000026f6cc4b8060ec4181181301ad849e08800000008242760403003a70d0f9f000)) (.step 20 (.sum 13 4 0x408a01a050804) (.step 12 (.step 13 (.sum 41 12 0x1ad849e00f0000000209086e398a000ec41811813ee6b28000c5b4a8d5006835b09390385088dda0144ec08060071d8830260280d6c24f04588027ef804) (.step 13 (.sum 13 4 0x8142041034826) (.step 13 (.sum 41 12 0x598ef3880c01ad849e0886b6127803d88027ef804b6951aa00d00000002090ec4181301529b868f0024ec080600706b61272071d883023027bdb312e014) (.sum 42 13 0x5088dda01aded989700a09d8100c00e01ad849e0887620c0980a0000000209035b093e82624feaa7c0001ad849c81c0d6c24f0078ec418118136f6cc4b8041dcd6500018)))) (.sum 42 12 0xd6c24f0078ec41811813000000020901ad849c81c01ad849e0889d8100c00e9c343e7c001dcd650000262009fbe011bdb312e018142237680647620c0980a)))))))))
  h (by decide +kernel)
end G75E10z00
namespace G75E10z03
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.var 10))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 7))) (.neg (.var 10))))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 7)) (.mulL (2) (.var 8))) (.mulL (-4) (.var 10))) (.neg (.var 11))))) (.leaf (.le (.num 0) (.var 1)))) (.branch 6 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.var 12)))))) (.branch 10 (.branch 8 (.leaf (.le (.num 0) (.add (.num 64) (.var 0)))) (.branch 9 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 4)) (.mulL (-2) (.var 6))) (.var 9))) (.le (.num 0) (.add (.add (.var 4) (.mulL (2) (.var 6))) (.neg (.var 9)))))) (.leaf (.le (.num 0) (.add (.neg (.num 256)) (.var 5)))))) (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.add (.var 4) (.neg (.var 10))))) (.leaf (.le (.num 0) (.add (.add (.num 256) (.var 2)) (.neg (.var 5)))))) (.branch 13 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 512)) (.var 5))) (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.num 320) (.neg (.var 8))) (.var 9)) (.neg (.var 11)))) (.le (.num 0) (.add (.add (.add (.neg (.num 576)) (.var 8)) (.neg (.var 9))) (.var 11))))))) (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 5))) (.var 9)) (.var 11))) (.le (.num 0) (.add (.add (.add (.var 1) (.mulL (2) (.var 5))) (.neg (.var 9))) (.neg (.var 11)))))))))) (.branch 21 (.branch 17 (.branch 15 (.leaf (.le (.num 0) (.add (.add (.add (.var 7) (.mulL (2) (.var 9))) (.mulL (-4) (.var 10))) (.neg (.var 11))))) (.branch 16 (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.both (.le (.num 0) (.add (.neg (.num 1)) (.var 1))) (.le (.num 0) (.add (.num 1) (.neg (.var 1))))))) (.leaf (.le (.num 0) (.var 3))))) (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 3)) (.mulL (31) (.var 7))) (.mulL (-8) (.var 8))) (.mulL (4) (.var 11))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-330309656) (.var 0))) (.mulL (-247732243) (.var 2))) (.mulL (-14074447) (.var 3))) (.mulL (-177895970) (.var 4))) (.mulL (495464483) (.var 5))) (.mulL (-746642639) (.var 7))) (.mulL (-822104036) (.var 9))) (.mulL (1000000000) (.var 10))) (.mulL (-56297785) (.var 12)))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.num 89) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 90)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 4)))))))) (.branch 24 (.branch 22 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.branch 23 (.leaf (.alt (.le (.num 0) (.add (.num 178) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 179)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 166) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 167)) (.var 8))))))) (.branch 26 (.branch 25 (.leaf (.alt (.le (.num 0) (.add (.num 179) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 180)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 332) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 333)) (.var 11)))))) (.branch 27 (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.neg (.num 1)) (.var 1))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 12 (.sum 42 12 0xa9048d1200188027f201c05088dda081626241c81662009fec009ada2bcc0187620c0900385088dd580c00000006090fe7b73301462009fc806988027f2008) (.step 12 (.sum 42 12 0x62009fc8020000000182462009fec008fe7b73301414223756032a41234480012d01ebe04988027f201c62009fc8069626241c80a05088dda081d883024018) (.step 12 (.step 19 (.step 20 (.step 21 (.sum 15 10 0x18090806a04c60214089018305460694142002) (.step 22 (.sum 14 8 0xa0b181a60238026010806c049018) (.sum 44 14 0x8252501a82a1d88302400e46f310f502c03b106040061626241c81607620c08018014223768200b13120c00805088dd580c0b13120c01a4aa416f00041fcf6e66026000000018240fe7b733011))) (.step 23 (.step 21 (.sum 43 13 0x44333ac800231004fe400cc4013f900b8c4013f9004188027f201a00d6c24f0401534f4440a03b10604c0501ad849c80c0000000104888f0df4a0499a004b741509d8100c00e) (.step 22 (.sum 14 8 0xe00a82c20198084061804c04981a) (.sum 41 13 0x14cf21ee02c3b10604c0b0ec418100680000001049a36a94b82a784a6780021d8830200b8a9a7a220501ad849c80c4ec08060070ec418100207620c0800c06b6127820))) (.step 24 (.sum 13 6 0x101081a40c20ba025030) (.step 15 (.sum 43 13 0x7620c08018162624180340ec41810019bd71c954000fe7b7330281626241801005088dda081b85ace10181626241c8160a111bab0187620c09003a5520b7800f00000001824) (.step 21 (.step 25 (.sum 42 13 0x1dcd650301e1d8830260281ad849c80cb35ac7d2049dcd65030322760403003b40dd3678002a69e888099dcd650301a0000000209006b61278207735940001054d3d11011) (.sum 41 13 0x6b612782095482de019006675620a9dcd650003054d3d110280d6c24e406000000020907620c0803c5e86f6e0303b9aca0003276040300387620c080347620c09816)) (.sum 44 13 0x142237682003b1060400607620c080188252501a82a05088dd580c0b13120c01e0fe7b7330281626241c816370b59c20300b13120c01a000000018241d88302400e4aa416f0004)))))) (.step 15 (.step 25 (.sum 42 12 0x62009fc80c89d8100c00e1534f44405006b6127820000000020907620c0980a06b612720316406e6780062009fc806988027f200862009fbc07a23c37d2812) (.step 23 (.sum 44 14 0x28446ed0202c80dccf0062c4c483481acd694eef02666b4a7778105901b99e02e85b72b198022c4c4834808000000030242c4c483900a868415dd8140034949a8320a111bab00c3b10604800e) (.step 26 (.step 27 (.sum 13 9 0x8344194099029036401206e02c810) (.sum 42 14 0x4de07f040400d6c24f0203b10604c0d800000010240d6c24e4031e1299e3014b203733c001d88301d01e3b10604606a6f03f820263b1060460613b0201800e3b1060460b8ec41811808)) (.sum 42 14 0x88f0df5009806b6127820276040300396406e67800000000020901ad849c80c0ec418100683b106040341d88301407966b58fb0140ec418100607620c0981644786fa80403b1060402e)))) (.step 27 (.sum 42 11 0x9d8100c00e01ad849e0816406e678003b1060460581ad849c80c000000020900000003002c4013f9009988027f20101d8830200d9dcd6503014) (.sum 44 14 0x3b10604800e2c4c483481e0a111bab00c0ec417ff80468fbe5ba81400000003024492c77548100ec4181180667fa6638000028446ed0201d8830230182c4c48390369258eea90262c4c483481a)))) (.sum 44 13 0x3b10604c00a19577a1e00408b81d408060d6c24e400c4ec0806000e000000040243b10604601a9ce88cfa002492c775481c2a69e88801409680f5f018035b093c0223b106046008))))
  h (by decide +kernel)
end G75E10z03
namespace G75E12z00
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 6))) (.neg (.var 9)))))) (.branch 3 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))) (.branch 4 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.var 6) (.var 7))))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.var 1))) (.branch 7 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.add (.num 128) (.var 0)))))) (.branch 9 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 3)) (.mulL (-2) (.var 5))) (.var 8))) (.le (.num 0) (.add (.add (.var 3) (.mulL (2) (.var 5))) (.neg (.var 8)))))) (.branch 10 (.leaf (.both (.le (.num 0) (.var 4)) (.le (.num 0) (.neg (.var 4))))) (.leaf (.le (.num 0) (.add (.add (.var 6) (.var 8)) (.neg (.var 10))))))))) (.branch 16 (.branch 13 (.branch 12 (.leaf (.alt (.le (.num 0) (.var 10)) (.le (.num 0) (.add (.var 7) (.var 10))))) (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.both (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.le (.num 0) (.neg (.var 10))))))) (.branch 14 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 10))) (.le (.num 0) (.neg (.var 10))))))) (.branch 15 (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 128)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 384)) (.var 7)) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.neg (.num 512)) (.var 11))))))) (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 128)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.le (.num 0) (.add (.add (.add (.neg (.num 128)) (.var 7)) (.neg (.var 8))) (.var 10))))))))) (.branch 19 (.branch 17 (.leaf (.le (.num 0) (.var 2))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 2)) (.mulL (31) (.var 6))) (.mulL (-8) (.var 7))) (.mulL (4) (.var 10))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-327504064) (.var 0))) (.mulL (-245628048) (.var 1))) (.mulL (-13798724) (.var 2))) (.mulL (816881677) (.var 3))) (.mulL (491256094) (.var 4))) (.mulL (-1000000001) (.var 6))) (.mulL (-816881682) (.var 8))) (.mulL (990633171) (.var 9))) (.mulL (-55194892) (.var 11))))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 5)))) (.le (.num 0) (.var 5)))) (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.num 1)) (.var 5))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 14 (.step 19 (.step 12 (.sum 41 10 0x138550c0039dcd6500800c2c2804803000000020930b0a00d04cea3fc8f0130d28d4300601a51a88080ea3fc90015d85ee69818) (.sum 42 10 0x3a8ff23c04d858500901800000002091d85ee698026161401a098751fe4800aed4d4da80001a51a8600c01a51a880809c2a86001c)) (.step 20 (.sum 13 4 0x40340a1022804) (.step 12 (.sum 42 11 0x1d85ee698180000000a09b0b0a012028270aa180070000000082401a51a88080751fe4800a3a8ff23c04ddcd650080006946a180318585009010) (.step 21 (.sum 13 4 0x8152045030804) (.sum 42 11 0x30b0a01202a000000020901a51a8600c01a51a88083b53536a000270aa180070ea3fc8f0130000000a09985850090101d47f920029d85ee69802))))) (.step 14 (.step 11 (.sum 42 12 0x1d47f920029858500680406946a180309c2a86000e61614024059d85ee698023a8ff23c04e2fb03610006161402407000000008246161402402006946a2020) (.sum 42 12 0x5accd6040589c2a86000e6161401a010751fe4800a61614024070ea3fc8f0137617b9a600a9a476340000000000209006946a202213bd3e600201a51a8600c)) (.step 14 (.step 19 (.step 12 (.sum 41 12 0xb599ac08033a8ff23c04c34a350c01834a351001c4e15430007000000020930b0a00d04c06946a202260f43e54001d47f9200289de9f30029d85ee69818) (.sum 42 12 0xd28d4400704ef4f9801906946a180300000000824ba4f1730000751fe4800a6161401a09806946a20223a8ff23c04dd85ee69802270aa180039ba28519018)) (.step 20 (.sum 13 4 0x8142011022806) (.step 12 (.step 13 (.sum 41 12 0x60f43e540001a51a8808800000010484ef4f980144e1543000706946a180330b0a00d008ea3fc8f0131a51a8800e7617b9a6062d666b02034751fe4800a) (.step 13 (.sum 13 4 0x8142041034826) (.step 13 (.sum 41 12 0x978a05980c1d47f92002834a350c018a94adb6802dd1428c80a5accd604068000000104806946a20224e154300073a8ff23c04f0b0a00d00834a351001c) (.sum 42 13 0x34a35128261d47f9200281a51a8600c3a8ff23c04c06946a2022270aa1800380000000824dd1428c80a04ef4f9801a7617b9a6061ba285190100d28d44007110dd762800)))) (.sum 42 12 0x1d47f9200281a51a8600c0000000209006946a20226e8a14640604ef4f98019ba4f173000034a351001c6161401a011d85ee69802270aa180038ea3fc8f013)))) (.step 15 (.sum 42 10 0x270aa1800798585006804ed4d4da800185850090061d47f920028000000082406946a18071d85ee698023a8ff23c04c06946a2020) (.step 15 (.step 11 (.sum 42 12 0x616140240780000000824270aa18003985850090088bec0d84001d85ee6980261614024059858500680401a51a88080751fe4800a3a8ff23c04c1a51a8601c) (.sum 42 12 0x6946a18070751fe4800a13bd3e60021858500901e7617b9a600a9a47634000000000020909c2a86000e6161401a01006946a20225accd604058ea3fc8f013)) (.step 19 (.step 12 (.sum 41 12 0x60f43e54005accd604019d47f91e026751fe4800a0d28d4300e000000020906946a2003c06946a2022c2c28034137617b9a60609de9f300289c2a86000e) (.sum 42 12 0x3a8ff23c04d8585006826270aa1800381a51a8601cba4f173000006946a20227617b9a6009ba285190181d47f920028000000082413bd3e6006434a351001e)) (.step 20 (.sum 13 4 0x8142045008806) (.step 12 (.step 13 (.sum 41 12 0x4e15430007307a1f2a002d666b0203406946a2022c2c28034027617b9a6060000000104834a351001e0d28d4300e13bd3e60050ea3fc90014ea3fc8f013) (.step 13 (.sum 13 4 0x40d204104d028) (.step 13 (.sum 41 12 0x978a05980c06946a180737450a3202834a351001ec2c28034023a8ff23c04cea3fc90014a94adb68024e1543000701a51a8808800000010496b3358101a) (.sum 42 13 0x6946a20227617b9a60609c2a86000edd1428c80a1ba285190100d28d44a09910dd7628000000000209034a351001e06946a18070ea3fc8f01313bd3e60068751fe4800a)))) (.sum 42 12 0x1d47f9200281a51a8601cba4f1730001d85ee69802270aa180038ea3fc8f0136e8a146406034a351001e01a51a88089858500680413bd3e600640000000824)))))))))
  h (by decide +kernel)
end G75E12z00
namespace G75E12z03
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.var 10))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 7))) (.neg (.var 10))))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.var 4))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 4)))))) (.branch 6 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 7)) (.mulL (2) (.var 8))) (.mulL (-4) (.var 10))) (.neg (.var 11))))) (.leaf (.le (.num 0) (.var 1)))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.var 12)))) (.branch 10 (.leaf (.le (.num 0) (.add (.num 128) (.var 0)))) (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 4)) (.mulL (-2) (.var 6))) (.var 9))) (.le (.num 0) (.add (.add (.var 4) (.mulL (2) (.var 6))) (.neg (.var 9)))))))) (.branch 13 (.branch 12 (.leaf (.le (.num 0) (.add (.neg (.num 512)) (.var 5)))) (.leaf (.le (.num 0) (.add (.var 4) (.neg (.var 10)))))) (.branch 14 (.leaf (.le (.num 0) (.add (.add (.num 512) (.var 2)) (.neg (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1024)) (.var 5))) (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.num 640) (.neg (.var 8))) (.var 9)) (.neg (.var 11)))) (.le (.num 0) (.add (.add (.add (.neg (.num 1152)) (.var 8)) (.neg (.var 9))) (.var 11))))))))))) (.branch 22 (.branch 18 (.branch 16 (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 5))) (.var 9)) (.var 11))) (.le (.num 0) (.add (.add (.add (.var 1) (.mulL (2) (.var 5))) (.neg (.var 9))) (.neg (.var 11)))))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.var 7) (.mulL (2) (.var 9))) (.mulL (-4) (.var 10))) (.neg (.var 11))))) (.leaf (.le (.num 0) (.var 3))))) (.branch 20 (.branch 19 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 3)) (.mulL (31) (.var 7))) (.mulL (-8) (.var 8))) (.mulL (4) (.var 11))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-327504064) (.var 0))) (.mulL (-245628048) (.var 2))) (.mulL (-13798724) (.var 3))) (.mulL (-183118324) (.var 4))) (.mulL (491256094) (.var 5))) (.mulL (-1000000001) (.var 7))) (.mulL (-816881682) (.var 9))) (.mulL (990633171) (.var 10))) (.mulL (-55194892) (.var 12)))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.num 179) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 180)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 332) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 333)) (.var 8)))))))) (.branch 26 (.branch 24 (.branch 23 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 357) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 358)) (.var 9)))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.add (.num 666) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 667)) (.var 11))))) (.leaf (.alt (.le (.num 0) (.add (.num 358) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 359)) (.var 9))))))) (.branch 28 (.branch 27 (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.le (.num 0) (.add (.neg (.num 1)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 665) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 666)) (.var 11)))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.neg (.num 1)) (.var 1))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 20 (.step 21 (.step 22 (.sum 14 10 0x205502860b080a202102a405881e800880c) (.step 14 (.sum 14 10 0xe00880c601101c202902a40a08082078815) (.step 14 (.sum 43 13 0x1858500901e034a350c020000000020983a8ff2400709c2a86001c5677163500815d453e8018c2c2804806220ca38301600d28d44044c2c280480a8c2c28048056f16dcd5002) (.step 14 (.step 23 (.sum 14 8 0x202980ce00901cc059804607a82e) (.step 24 (.sum 42 12 0xed4d4da80b110651c182e15d453e8018751fe4800e06946a180400000000826270aa180048751fe4781e01a51a88088751fe478301d47f91e031d85ee69804) (.sum 42 13 0x751fe4700c09cca2be0114af50e580aa57a872c07138550c00121d47f91c07b6bbf469830034a3510088000000102668923dca008aea29f40060d28d430040ea3fc9001a))) (.sum 15 8 0x6008a0a8406081e202c2073801100a))))) (.step 25 (.step 14 (.sum 14 7 0x820201080c60c881ea00901c) (.step 14 (.sum 41 12 0x4e1543000e21939a72008aea29f40301a51a8601040eb801806000000020980d28d4404481d700301e40eb80181056bfd3f6000ea3fc9001c196e377016) (.step 14 (.sum 13 6 0x206481e80b207105480c) (.sum 42 13 0x1a51a88024751fe47807ac6c7ce600257514fa001800000020261312a99407246ef8b5820751fe478031d47f92000e9c2a860004843214ed80a1a51a860041332260c000)))) (.step 26 (.step 27 (.sum 41 13 0x6946a202257514fa0141d47f92003bb0bdcd3068751fe4781e3a8ff23c067735940200138550c00241a51a860102ba8a7d00ad9ed9aee0c8000000104c751fe47836) (.step 28 (.step 29 (.sum 13 6 0x106c838419406903f03a) (.step 14 (.sum 14 9 0x101c2081815a009808c0a080c2078804) (.step 14 (.sum 41 13 0x1a2465dd00096933cc4190ea3fc8e080751fe470189c2a86001c770f8edc1a01a51a88088000000104caea29f40280d28d430081d47f920068aea29f402a3a8ff2381e) (.step 14 (.sum 43 14 0x82f9f7700a813bd3e60220ea3fc8f01457d7eb5a03105f3eee0144372342b0000000000304c57d7eb600e8afafd6b40f04ef4f920101d47f91e038d338de8e0c8ea3fc900093b49d21e834) (.sum 40 14 0x87588a700006946a20243a8ff2381e4db4c848023a8ff2380c8984ebb820aea29f402857514fa0159c2a860012751fe4801a1a51a86010c3dfd78832000000082634a351001c))))) (.step 14 (.sum 14 9 0x81e6020838208101c20128026057028) (.step 14 (.sum 41 13 0x1a2465dd0001d47f91c103b87c76e0d0ea3fc9003406946a20220d28d43008270aa180070751fe4703c3a8ff238382ba8a7d00acb499e620c95d453e80500000000826) (.step 14 (.sum 43 14 0x57d7eb541c013bd3e602220be7ddc02a2bebf5aa07a73698cb800000000018268e3666af064751fe480048afafd6c00d0751fe4701c09de9f2402082f9f7700a01d47f91c0549edceae834) (.sum 40 14 0x3a8ff2381e57514fa015c3dfd7883287588a7000751fe4801a06946a20244db4c848023a8ff238389c2a8600128984ebb82034a351001c1a51a86010aea29f40280000000826)))))) (.step 14 (.sum 14 9 0x283420118082083028207901c605480c) (.step 14 (.sum 42 13 0x12d2679883201a51a8808a90657b880015d453e80543a8ff2380c1d47f920068aea29f40280ea3fc8e0781a51a860103b87c76e0109c2a86001c0ea3fc8e0800000000826) (.step 14 (.sum 15 10 0xc0f28083018601180b080a2038a0568143834) (.sum 41 14 0x138550c002457514fa0151a51a8800e1332260c0018829bbf04137f49148343a8ff23c06050c00320c8ea3fc9001c000000082657514fa01406946a180400d28d44048751fe4781e))))))) (.step 14 (.sum 41 12 0x2ba8a7d00c2075c00c030000000104c1a51a8601040eb80181056bfd3f60010c9cd3900481d700301e3a8ff2400d01a51a880891d1c37e0389c2a860012) (.step 14 (.sum 41 13 0x1a51a860101d47f91c0f01a51a88088ea3fc900343a8ff2380c1d47f91c100000000209a5a4cf31031a2465dd0004e1543000e35754a7a0507e0eb7a005abaa53d028) (.step 14 (.sum 43 14 0x238d99abc0c013bd3e60220ea3fc8e0382bebf5aa0781d47f91c0504ef4f92010daefd1a605144ff33b8000afafd6c00d000000018263a8ff2400242bebf5aa031b5dfa34c0a02d29b57004) (.sum 42 13 0x1297b176800470f97a4033a14c67580213bd3e480411c3e5e901e2190a76c069d47f920012417cfbb80609de9f3001c824752c40800000001826364743f403813bd3e6024)))))
  h (by decide +kernel)
end G75E12z03
namespace G75E13z00
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 6))) (.neg (.var 9)))))) (.branch 3 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))) (.branch 4 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.var 6) (.var 7))))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.var 1))) (.branch 7 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.add (.num 128) (.var 0)))))) (.branch 9 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 3)) (.mulL (-2) (.var 5))) (.var 8))) (.le (.num 0) (.add (.add (.var 3) (.mulL (2) (.var 5))) (.neg (.var 8)))))) (.branch 10 (.leaf (.both (.le (.num 0) (.var 4)) (.le (.num 0) (.neg (.var 4))))) (.leaf (.le (.num 0) (.add (.add (.var 6) (.var 8)) (.neg (.var 10))))))))) (.branch 16 (.branch 13 (.branch 12 (.leaf (.alt (.le (.num 0) (.var 10)) (.le (.num 0) (.add (.var 7) (.var 10))))) (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.both (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.le (.num 0) (.neg (.var 10))))))) (.branch 14 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 10))) (.le (.num 0) (.neg (.var 10))))))) (.branch 15 (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 128)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 384)) (.var 7)) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.neg (.num 512)) (.var 11))))))) (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 128)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.le (.num 0) (.add (.add (.add (.neg (.num 128)) (.var 7)) (.neg (.var 8))) (.var 10))))))))) (.branch 19 (.branch 17 (.leaf (.le (.num 0) (.var 2))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 2)) (.mulL (31) (.var 6))) (.mulL (-8) (.var 7))) (.mulL (4) (.var 10))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-328471218) (.var 0))) (.mulL (-246353413) (.var 1))) (.mulL (-13839473) (.var 2))) (.mulL (822095559) (.var 3))) (.mulL (492706825) (.var 4))) (.mulL (-746477614) (.var 6))) (.mulL (-822095564) (.var 8))) (.mulL (1000000000) (.var 9))) (.mulL (-55357889) (.var 11))))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 5)))) (.le (.num 0) (.var 5)))) (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.num 1)) (.var 5))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 14 (.step 19 (.step 12 (.sum 41 10 0x31002ecc00c06996388200d32c7040600000002092c7e582e0009ca095901cc400bb1c1377359400060eaf0e05014eaf0e04813) (.sum 42 10 0x6996382030757870280a000000020918801763826d032445c001dcd65000023abc381204c0699638820272825640718801766018)) (.step 20 (.sum 13 4 0x4032046050804) (.step 12 (.sum 42 11 0x163f2c1700062005d980409ca095901c06996382030eaf0e048131d5e1c0a029dcd6500018000000020931002ecc0280000000a0980699638820) (.step 21 (.sum 13 4 0x40c40a9022804) (.sum 42 11 0x2826773594000081a658e080c62005d98040eaf0e048130000000209340c911700027282564070757870280a01a658e20831002ecc02a))))) (.step 14 (.step 11 (.sum 41 12 0x7578702409a728256403b718f3620001a658e080cc400bb3004773594000080000001049880176601c3abc38140562005d8e0100d32c710418801766016) (.sum 42 12 0x13cc2a980201a658e080c01a658e20896d9be8401600000002090eaf0e0481362005d9807188017638042728256403a250559980077359400008757870280a)) (.step 14 (.step 19 (.step 12 (.sum 41 12 0x1a658e200e1d5e1c0a0280d32c710456d9be84006241784cc00773594000631002ec704c00000008247578702409a728256403834cb1c10184f30aa6014) (.sum 42 12 0x6f3324a8060000000082413cc2a9806588017638263abc381204c0699638822069963820309ca095900e1d5e1c0a02a743603f8007735940000834cb1c401c)) (.step 20 (.sum 13 4 0x8142019008811) (.step 13 (.step 12 (.sum 41 12 0x34cb1c411272825640386996388039dcd6500018241784cc0000000002092db37d080344f30aa60140d32c704063abc381204ceaf0e050158801763804) (.sum 42 12 0xd32c710071bccc92a01a00000002091dcd65000023abc381204c1a658e080c2728256403806996388229d0d80fe00188017638041d5e1c0a0284f30aa6019)) (.step 13 (.sum 13 4 0x413204205081a) (.step 13 (.step 12 (.sum 41 12 0xb6cdf4200d2dda5c5606034cb1c1018000000082492b66f54013abc381204f1002ec700834cb1c401c4e504ac8076f3324a8050eaf0e050140699638822) (.sum 12 2 0x81a819)) (.step 12 (.sum 42 13 0x8240d32c710070eaf0e048132728256403834cb1c682601a658e2089bccc92a010de6649500a1dcd650001825d7ecfe0001a658e080c1d5e1c0a0284f30aa601a) (.sum 42 12 0xd32c71007006996388226f3324a80604f30aa601a27282564039dcd65000023abc381204c757870280a9d0d80fe0018801763804000000020901a658e080c))))))) (.step 15 (.sum 42 10 0x62005d9801b40c911700001a658e20809ca095901e00000002091dcd65000021d5e1c0a028eaf0e0481362005d8e0101a658e081c) (.step 15 (.step 11 (.sum 41 12 0x34cb1c410069963820731002ecc02ddcd65000023abc3814052728256403b1002ecc03db8c79b1000c400bb30043abc381204c00000010498801763804) (.sum 42 12 0x62005d9807800000008243abc381204e250559980006996382071880176380427282564038757870280a773594000096d9be8401601a658e20884f30aa6008)) (.step 19 (.step 12 (.sum 41 12 0x241784cc0013cc2a98050eaf0e050141a658e081c4e504ac80762005d8e0980d32c7104434cb1c401eee6b28000c5b66fa10019d5e1c090260000000824) (.sum 42 12 0xd32c710079bccc92a018000000020909ca095900e06996382071dcd650000213cc2a98065880176382601a658e208a743603f8001d5e1c0a028eaf0e04813)) (.step 20 (.sum 13 4 0x408c0a100c804) (.step 13 (.step 12 (.sum 41 12 0x34cb1c41113cc2a980531002ec7008eaf0e0481300000004125b66fa10068eaf0e05014482f099800ee6b28000c0699638207139412b201c34cb1c401e) (.sum 42 12 0x20904f30aa6019773594000089ca095900e1d5e1c0a02a743603f8000d32c710079880176380401a658e2089bccc92a01a06996382070eaf0e04813)) (.step 13 (.sum 13 4 0x40d204104d028) (.step 13 (.step 12 (.sum 41 12 0x3abc38140501a658e208834cb1c103834cb1c401e4e504ac8076f3324a8052db37d0803588017638047578702409adda5c560600000001049256cdea802) (.sum 12 2 0x81a819)) (.step 12 (.sum 42 13 0x824de6649500a09ca095900e25d7ecfe0001a658e081c6f3324a804006996388220d32c710079dcd65000181d5e1c0a0284f30aa601a0d32c71a098eaf0e04813) (.sum 42 12 0x3abc381204c9ca095900e62005d8e0104f30aa601a6f3324a806000000008240699638207034cb1c401e1d5e1c0a02806996388227735940000a743603f800))))))))))))
  h (by decide +kernel)
end G75E13z00
namespace G75E13z02
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 7))) (.neg (.var 10)))))) (.branch 3 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 4))))) (.branch 4 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 7)) (.mulL (2) (.var 8))) (.mulL (-4) (.var 10))) (.neg (.var 11)))))))) (.branch 7 (.branch 6 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.var 12)))) (.branch 8 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 4)) (.mulL (-2) (.var 6))) (.var 9))) (.le (.num 0) (.add (.add (.var 4) (.mulL (2) (.var 6))) (.neg (.var 9)))))) (.branch 9 (.leaf (.le (.num 0) (.add (.neg (.num 512)) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.num 512) (.var 2)) (.neg (.var 5))))))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1536)) (.var 5))) (.alt (.le (.num 0) (.add (.num 512) (.neg (.var 5)))) (.le (.num 0) (.add (.var 2) (.neg (.var 5))))))) (.leaf (.both (.le (.num 0) (.add (.add (.var 8) (.neg (.var 9))) (.var 11))) (.le (.num 0) (.add (.add (.neg (.var 8)) (.var 9)) (.neg (.var 11))))))) (.branch 13 (.leaf (.le (.num 0) (.add (.add (.add (.var 0) (.neg (.var 5))) (.var 7)) (.var 9)))) (.branch 14 (.leaf (.alt (.le (.num 0) (.add (.var 0) (.neg (.var 5)))) (.le (.num 0) (.add (.add (.neg (.num 128)) (.var 7)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.le (.num 0) (.add (.neg (.num 2)) (.var 9)))))))) (.branch 18 (.branch 16 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1024)) (.var 5))) (.alt (.le (.num 0) (.add (.neg (.num 768)) (.var 0))) (.alt (.le (.num 0) (.add (.add (.add (.add (.num 384) (.neg (.var 1))) (.mulL (-2) (.var 5))) (.var 9)) (.var 11))) (.le (.num 0) (.add (.add (.add (.num 768) (.mulL (-2) (.var 5))) (.var 7)) (.var 9))))))) (.branch 17 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-328471218) (.var 0))) (.mulL (-246353413) (.var 2))) (.mulL (-13839473) (.var 3))) (.mulL (822095559) (.var 4))) (.mulL (492706825) (.var 5))) (.mulL (-746477614) (.var 7))) (.mulL (-822095564) (.var 9))) (.mulL (1000000000) (.var 10))) (.mulL (-55357889) (.var 12))))))) (.branch 19 (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 6)))) (.le (.num 0) (.var 6)))) (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 15 (.step 10 (.step 18 (.step 14 (.sum 41 10 0x31002ec70481a658e080c75b07068031d5e1c0a04939412b203027282570140000000411773594000700d32c71040c7522be000) (.step 13 (.sum 42 10 0x773594000089ca095901a00000002088272825701401a658e20818801763824d032445c001880176601c1d5e1c0a0481a658e080c) (.sum 41 10 0x4e504ae029b8c79b1000c400bb1c122728256406034cb1c10187578702812034cb1c41077359400009d6c1c1a0340000000822))) (.step 19 (.sum 13 4 0x402203e04c806) (.step 13 (.step 14 (.sum 42 11 0x1dcd650001cc400bb30098272825701458fcb05c00000000008221d5e1c0a049880176600e0000000a0900699638820069963820309ca095901a) (.step 20 (.sum 13 4 0x407a01205081c) (.sum 42 11 0x31002ecc02806996382030000000082201a658e208027282570141d5e1c0a048000000282427282564069dcd650000262005d9803b40c9117000))) (.sum 41 10 0x1d6c1c1a0358801763804dc63cd880006996382030eaf0e050249ca0959018ee6b28000109ca095c05000000010440699638820)))) (.step 10 (.sum 12 2 0x81481e) (.sum 42 10 0x27282564062a4287be00077359400008000000082206996382031880176380401a658e2080eb60e0d00609ca095c0787578702814))) (.step 15 (.step 18 (.step 10 (.step 14 (.sum 41 10 0x18ea457c001dcd650001cc400bb1c12069963820304e504ae028757870281275b0706803272825640600d32c710400000000822) (.step 13 (.sum 42 10 0x9ca095c05075787028127735940000b40c911700062005d98071880176382401a658e20800000000822069963820309ca095901a) (.sum 41 10 0x3b9aca0000427282570140d32c704063ad8383406b718f3620009ca0959018034cb1c41062005d8e090eaf0e050240000000822))) (.step 10 (.step 14 (.sum 41 10 0xeaf0e0402988017660060d32c7040601a658e2080eaf0e05025dcd650001cb1f960b8002728256407800000010458801763824) (.sum 42 10 0xd032445c0007578702014773594000089ca095901e00000002088069963882062005d980701a658e080c1d5e1c0a0498801763824)) (.sum 42 10 0xb2d42854001880176382400000002089128906400606996382030757870281477359400008757870201809ca095c0780699638820))) (.step 19 (.sum 13 4 0x813203d00c804) (.step 10 (.step 13 (.step 14 (.sum 42 11 0x282401a658e2080272825701462005d9803963f2c17000272825640687578702812773594000701a658e080c0000000208b1002ecc026) (.step 20 (.sum 13 4 0x40e203e050804) (.sum 42 11 0x1a658e080cc400bb300a0757870281209ca095c051880176600e000000020880699638820773594000089ca095901a0000000a09340c9117000))) (.sum 41 10 0x4e504ae02988017638040000000411272825640600d32c71040eb60e0d01a3abc3814097735940000b718f3620001a658e080c)) (.step 10 (.step 14 (.sum 42 11 0x1dcd650001c0000000a0901a658e080c27282564078757870281262005d98038757870201401a658e20831002ecc0260000000208963f2c17000) (.step 20 (.sum 13 4 0x402207205080f) (.sum 42 11 0x1dcd6500002d032445c0009ca095901e00000002088000000282462005d9803875787028121d5e1c080531002ecc028069963820300699638820))) (.sum 42 11 0x2cb50a150000699638203075787028141d5e1c08061128906400e89448320098272825701e7735940000806996388200000000208875786ff804))))) (.step 15 (.sum 43 13 0x20fef1a8203ad8383402e92d68c3204961115138050000000282261e45d7a03020fef18a03324070008080eb60e0d008f500e9e300968ab0330009611151380f6c52445b000) (.sum 41 10 0x139412b2031fde9e7101075b070680f1d5e1c0a04b1002ec700806996388200d32c704060000000208bb9aca00005b8c79b1000))))
  h (by decide +kernel)
end G75E13z02
namespace G75E13z03
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.var 10))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 7))) (.neg (.var 10))))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 4))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 7)) (.mulL (2) (.var 8))) (.mulL (-4) (.var 10))) (.neg (.var 11)))))) (.branch 6 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.var 2)))))) (.branch 10 (.branch 8 (.leaf (.le (.num 0) (.var 12))) (.branch 9 (.leaf (.le (.num 0) (.add (.num 128) (.var 0)))) (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 4)) (.mulL (-2) (.var 6))) (.var 9))) (.le (.num 0) (.add (.add (.var 4) (.mulL (2) (.var 6))) (.neg (.var 9)))))))) (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.add (.neg (.num 512)) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.num 512) (.var 2)) (.neg (.var 5)))))) (.branch 13 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1024)) (.var 5))) (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.num 640) (.neg (.var 8))) (.var 9)) (.neg (.var 11)))) (.le (.num 0) (.add (.add (.add (.neg (.num 1152)) (.var 8)) (.neg (.var 9))) (.var 11))))))) (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 5))) (.var 9)) (.var 11))) (.le (.num 0) (.add (.add (.add (.var 1) (.mulL (2) (.var 5))) (.neg (.var 9))) (.neg (.var 11)))))))))) (.branch 21 (.branch 17 (.branch 15 (.leaf (.le (.num 0) (.add (.add (.add (.var 7) (.mulL (2) (.var 9))) (.mulL (-4) (.var 10))) (.neg (.var 11))))) (.branch 16 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 3)) (.mulL (31) (.var 7))) (.mulL (-8) (.var 8))) (.mulL (4) (.var 11))))))) (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-328471218) (.var 0))) (.mulL (-246353413) (.var 2))) (.mulL (-13839473) (.var 3))) (.mulL (822095559) (.var 4))) (.mulL (492706825) (.var 5))) (.mulL (-746477614) (.var 7))) (.mulL (-822095564) (.var 9))) (.mulL (1000000000) (.var 10))) (.mulL (-55357889) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 179) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 180)) (.var 6)))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.num 332) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 333)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7)))))))) (.branch 25 (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.add (.num 358) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 359)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4)))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 128)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 127) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.num 178) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 179)) (.var 6))))))) (.branch 27 (.branch 26 (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.le (.num 0) (.add (.neg (.num 1)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 665) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 666)) (.var 11)))))) (.branch 28 (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.neg (.num 1)) (.var 1))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 18 (.step 19 (.step 20 (.sum 14 10 0x20698284091026202080a201a002204d014) (.step 21 (.step 22 (.step 12 (.sum 14 8 0x601080a20a881a409b8024060808) (.step 12 (.sum 43 13 0x82200d32c7103c62005d8e0b0c400bb300d1880176600a034cb1c101dddd04acc0084e504ac80c31002ecc02631002ecc010cd04686c0103abc381406225120c7814) (.step 12 (.sum 43 13 0x24b5a30c80cf500e9e3059260118c806a4c0231900530f22ebd010932a8c9b028cc0a6da001041fde3140718801766008041fde3503c0000000a08ac5f18d481431002ecc018) (.sum 15 8 0xe004405040c3004201020684052826)))) (.step 23 (.step 24 (.step 12 (.sum 14 8 0x202180420ab802409880a406081a) (.step 12 (.sum 12 2 0x81882e) (.step 12 (.sum 15 10 0xc025030500ca04c404180a7004406180a181a) (.sum 15 8 0x202820688040818504cc013801080a)))) (.sum 13 4 0x81820b102482a)) (.step 12 (.sum 14 8 0x601081a20a88084061026202b802) (.step 12 (.sum 43 13 0x777412b300200d32c7103c1d5e1c0a0311289063c0a09ca095901831002ecc03400000002088c400bb1c031880176600831002ecc014c400bb300980d32c7040733411a1b004) (.step 12 (.sum 43 13 0x24b5a30c80c107f78c501ccc0a6da0010c400bb30044980463200a041fde3503cc400bb3006000000014114995464d814b17c6352051ea01d3c6019879175e8174980463201a) (.sum 15 8 0x1030a099802081a101440508047002)))))) (.sum 42 13 0x139412b20100d32c70403a25120c782a3abc381206814fc00e828034cb1c40780000001022c400bb1c0180de91ee0043abc3812028eaf0e0500c75787024098eaf0e04808))) (.step 21 (.step 12 (.sum 14 7 0x80a206881c60a8804a009018) (.step 12 (.sum 43 12 0x31002ecc0342260ba6000a4c0231540304f304be81431002ecc01462005d9807009e6154c0f1606950780c000000030447578702c06151eb66f80004f30aa180e) (.step 12 (.sum 13 6 0x103480a80a209a054818) (.sum 42 13 0xd32c7102016a4b346010eaf0e0481a62548d42070eaf0e0480a3abc381403139412b2010b18bc04e00883fc25182a0000000408b1002ec70061a658e2006034cb1c100e)))) (.step 25 (.step 26 (.sum 42 12 0x3abc3812068eaf0e0480a034cb1c40780000001022ee6b28000cac7e582e0003abc38120d139412b20108944831e0ab1002ec70060d32c704038eaf0e0500c) (.step 27 (.step 23 (.step 28 (.sum 13 6 0x207082a40da0d106d016) (.step 12 (.sum 14 9 0x80a604d806206a80220730242011018) (.step 12 (.sum 12 2 0x81882e) (.step 12 (.sum 44 13 0x4995464d82a1d5e1c090182c0d2a0f0380279855301e2c0d2a0d81a2c0d2a0d80a781425ee03293008c550060000000302209e6154300e596dde7c8003abc38160100eaf0e04808) (.sum 41 13 0x188017638061d5e1c08050eaf0e040680d32c710409ca09590101a658e200c0dc6d2b60d182105a90387578702816a8796f3801069963820385350f2a0080000000822))))) (.step 12 (.sum 14 9 0x80a6018804604c81a2072802c091018) (.step 12 (.sum 41 12 0x78f2b7e0190eaf0e04029af999c60543abc38101c1d5e1c080d1d5e1c0a0580d32c7103d8801763806949b44b0000699638203939412b20300000000822) (.step 12 (.sum 41 13 0x822949b44b0000eaf0e0402875787020349ca095902e3abc38140b4987463c0ab1002ec700c139412b008034cb1c40f0699638203b1d0c0a80642728256018) (.sum 41 13 0x371b4ad834000000041101a658e208139412b205c3abc38101a3abc38140b30420b520731002ec700c34cb1c401814d43ca80206996382038757870201550f2de7002))))) (.step 12 (.sum 14 9 0x10182071813206b02420da8026018804) (.step 12 (.sum 41 12 0x949b44b00001a658e20787578702034f1e56fc0326be66718150eaf0e04070000000104475787028164e504ac80c62005d8e01834cb1c101c3abc381036) (.step 12 (.sum 41 13 0x139412b0081d5e1c081b63a181500c834cb1c101c3abc38101a034cb1c40f09ca095806139412b2021261d18f02a949b44b0001d5e1c0a05800000010458801763806) (.sum 41 13 0x3abc381036034cb1c4100000000208875787020344add39c0023abc38140b0d32c71006139412b20218801763806371b4ad815035cb46200113d9c4e0381a658e080e)))))) (.step 12 (.sum 14 9 0x1806206880a2071018a0cb024604c804) (.step 12 (.sum 42 12 0x62005d8e018757870281606996382038d7ccce302a0eaf0e04070f1e56fc00427282564060069963881e86c6fe4800000000008220eaf0e040683abc38100a) (.step 12 (.sum 15 10 0x140338323014c050c0d0808a04860114099018) (.sum 44 13 0x4995464d81c6f8dadc2032034cb1c40203abc381400c0000000402216a4b346004c400bb1c00609e6097d0184e504ac8010083fc2518080d32c70400e3abc381201a3abc381200a))))))) (.step 12 (.sum 43 12 0x31002ecc01462005d98070b034a83c0b08982e980020000000304462005d98068d7ccce300c013cc2a981e547ad9be0007578702c0424c0231540304f30aa180e) (.step 12 (.sum 42 13 0x82201a658e2078757870281635f3338c0483abc38100a86c6fe48001af999c60243c795bf0010b034a808060eaf0e040689ca0959018069963820383abc38101c) (.step 12 (.sum 42 14 0x63a181500103abc38101a01a658e207ab7bc8ea0000699638203861e45d4806930e8c780909ca09590100eaf0e0402827282560184987463c048139412b008000000020887578702816) (.sum 41 13 0x6996388200d32c704073d46adc2008bef2294014174a0b080424bcdc900662005d8e0180000001044aea9bf001c4e504ac8080d32c71006057fd6e102c5f7914a01a)))))
  h (by decide +kernel)
end G75E13z03
namespace G75E15z00
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 7))) (.neg (.var 10)))))) (.branch 3 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))) (.branch 4 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.add (.var 7) (.var 8))))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.var 1))) (.branch 7 (.leaf (.le (.num 0) (.var 12))) (.leaf (.le (.num 0) (.add (.var 0) (.var 5)))))) (.branch 9 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 3)) (.mulL (-2) (.var 6))) (.var 9))) (.le (.num 0) (.add (.add (.var 3) (.mulL (2) (.var 6))) (.neg (.var 9)))))) (.branch 10 (.leaf (.both (.le (.num 0) (.var 4)) (.le (.num 0) (.neg (.var 4))))) (.leaf (.le (.num 0) (.add (.add (.var 7) (.var 9)) (.neg (.var 11))))))))) (.branch 17 (.branch 14 (.branch 12 (.leaf (.alt (.le (.num 0) (.var 11)) (.le (.num 0) (.add (.var 8) (.var 11))))) (.branch 13 (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.both (.le (.num 0) (.add (.neg (.num 2)) (.var 9))) (.le (.num 0) (.neg (.var 11)))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 9))) (.alt (.le (.num 0) (.neg (.var 9))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 11))) (.le (.num 0) (.neg (.var 11))))))))) (.branch 15 (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.neg (.var 5)) (.neg (.var 8))) (.var 9)) (.neg (.var 11)))) (.alt (.le (.num 0) (.add (.add (.add (.mulL (-3) (.var 5)) (.var 8)) (.neg (.var 9))) (.var 11))) (.le (.num 0) (.add (.mulL (-4) (.var 5)) (.var 12))))))) (.branch 16 (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.neg (.var 5)) (.neg (.var 8))) (.var 9)) (.neg (.var 11)))) (.le (.num 0) (.add (.add (.add (.neg (.var 5)) (.var 8)) (.neg (.var 9))) (.var 11)))))) (.leaf (.le (.num 0) (.add (.neg (.num 256)) (.var 5))))))) (.branch 20 (.branch 18 (.leaf (.le (.num 0) (.var 2))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 2)) (.mulL (31) (.var 7))) (.mulL (-8) (.var 8))) (.mulL (4) (.var 11))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-328464034) (.var 0))) (.mulL (-246348026) (.var 1))) (.mulL (-13762160) (.var 2))) (.mulL (822092771) (.var 3))) (.mulL (492696049) (.var 4))) (.mulL (-746423316) (.var 7))) (.mulL (-822092776) (.var 9))) (.mulL (1000000000) (.var 10))) (.mulL (-55048638) (.var 12))))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))) (.branch 22 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 6)))) (.le (.num 0) (.var 6)))) (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 14 (.step 20 (.step 12 (.sum 41 10 0x1393f6a20381a3fcdf00c7577c7c409f735940006310023e30500000000826c4008fa0031d5df1f402ac7d8414000068ff38022) (.sum 42 10 0x620047d0061dcd65000023abbe3e204c7577c7d00ad0309c280001a3fcdf00c0000000209988011f182801a3fce00889c9fb5101c)) (.step 21 (.sum 13 4 0x408a01100d02a) (.step 12 (.sum 42 11 0x163ec20a0002727ed4407188011f40103abbe3e204ddcd65000181d5df1f40280000000826068ff37c030000000282801a3fce008b10023e802a) (.step 22 (.sum 13 4 0x4022046058818) (.sum 42 11 0x7577c7d00a2727ed440701a3fcdf00cd0309c2800188011f40103abbe3e204c068ff380227735940000800000028280000000209b10023e802c))))) (.step 14 (.step 11 (.sum 41 13 0x1dcd6500002c4008fa0043ad85a8c08310023e80387577c7d00adc60a8b0002727ed4403b10023e300800000008267577c7c409e20047d00580d1fe700441a3fcdf00c) (.sum 42 13 0x4ebf6a00081d5df1f402988011f18040000000209a26948a200001a3fce0090eb616a30202727ed44039dcd65000025b705450058eaef8f8813620047d00701a3fcdf00c)) (.step 14 (.step 12 (.step 20 (.sum 41 13 0x4ebf6a0014b6e0a8a003126f8e88000000000104ddcd65000187577c7c4099d5df1f40280d1fe700481a3fcdf00cc4008f8c140037c7bc08068ff3800389c9fb5100e) (.step 21 (.sum 13 4 0x402204500d02a) (.step 13 (.sum 41 13 0x8263abbe3e8050037c7bc081d5df1f1026068ff38024c4008f8c0213afda80052db82a28035dcd65000184e4fda8807126f8e8800068ff3800381a3fcdf00c) (.step 13 (.sum 13 4 0x8152041034828) (.step 13 (.sum 41 13 0xdf1ef0201a3fce000e0000000209b10023e30096dc151401a3abbe3e8056f202ed0051d5df1f1026b8d338e0180347f9c0124900c5c8009393f6a201c1a3fcdf00c) (.sum 42 14 0xd1fe70a0a3790176802a0037c7bc080987da4200001a3fce0091dcd6500018068ff37c0307577c7d00a00000002098eaef8f88136f202ed00404ebf6a001a2727ed44038347f9c001c)))))) (.sum 42 13 0x1a3fcdf00c620047c6010eaef8f88136f202ed0060068ff380241d5df1f402800000008260037c7bc081dcd650000213afda80064347f9c001c2727ed4403a7553f42000)) (.step 15 (.sum 42 11 0x7577c7d00a1a3fcdf008188011f180477359400008068ff38022620047d00180000000826d0309c280009c9fb5101e068ff37c070eaef8f8813) (.step 15 (.step 11 (.sum 41 13 0x1a3fcdf01cc4008fa00b3abbe3e204ea8c143e041b8c1516000c4008fa00f01a3fce0088000000104ddcd65000023abbe3e805620047d0021393f6a201d88011f1804) (.sum 42 13 0x68ff38024068ff37c07226948a20001d5df1f4029dcd6500002620047d00795460a1f0202727ed4403988011f1804000000020984ebf6a00083abbe3e204d6dc1514016)) (.step 12 (.step 20 (.sum 41 13 0x826006f8f58105b705450019d5df1f102788011f1828275fb5000a126f8e880000d1fe700481a3fcdf01c1a3fce000f1d5df1f402bb9aca000309c9fb5100e) (.step 21 (.sum 13 4 0x4032012054811) (.step 13 (.sum 41 13 0xdf1eb0207577c7c40993afda800500d1fe7004988011f18043abbe3e805126f8e88000000000104ddcd6500018b6e0a8a00d0d1fe700078347f9be0389c9fb5100e) (.step 13 (.sum 13 4 0x414204103502a) (.step 13 (.sum 41 13 0x12403172002c4008f8c022e34ce3806001be3d60409c9fb5100eb6e0a8a00d01a3fce0090000000104c7577c7d00a0d1fe6f80e6f202ed0051d5df1f1026347f9c001e) (.sum 42 14 0x2098987da42000068ff37c073790176802a2727ed44038347f9c28280d1fe70007800df1eb0203abbe3e204c4ebf6a001a773594000607577c7d00a01a3fce0091bc80bb4010)))))) (.sum 42 13 0xeaef8f8813620047c6010347f9c001e1d5df1f40284ebf6a0019068ff37c071bc80bb40189d54fd0800000000008260037c7ac080068ff38024773594000089c9fb5100e)))))))
  h (by decide +kernel)
end G75E15z00
namespace G75E15z02
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 8))) (.branch 2 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 8))) (.neg (.var 11))))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 4))))))) (.branch 4 (.leaf (.le (.num 0) (.var 10))) (.branch 5 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 8)) (.mulL (2) (.var 9))) (.mulL (-4) (.var 11))) (.neg (.var 12))))) (.leaf (.le (.num 0) (.var 1)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 2))) (.branch 8 (.leaf (.le (.num 0) (.var 13))) (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 4)) (.mulL (-2) (.var 7))) (.var 10))) (.le (.num 0) (.add (.add (.var 4) (.mulL (2) (.var 7))) (.neg (.var 10)))))))) (.branch 10 (.leaf (.le (.num 0) (.add (.var 5) (.mulL (-4) (.var 6))))) (.branch 11 (.leaf (.le (.num 0) (.add (.var 4) (.neg (.var 11))))) (.leaf (.le (.num 0) (.add (.add (.var 2) (.neg (.var 5))) (.mulL (4) (.var 6))))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.alt (.le (.num 0) (.add (.var 5) (.mulL (-12) (.var 6)))) (.alt (.le (.num 0) (.add (.neg (.var 5)) (.mulL (4) (.var 6)))) (.le (.num 0) (.add (.var 2) (.neg (.var 5))))))) (.branch 14 (.leaf (.both (.le (.num 0) (.add (.add (.var 9) (.neg (.var 10))) (.var 12))) (.le (.num 0) (.add (.add (.neg (.var 9)) (.var 10)) (.neg (.var 12)))))) (.leaf (.le (.num 0) (.add (.add (.add (.var 0) (.neg (.var 5))) (.var 8)) (.var 10)))))) (.branch 16 (.leaf (.alt (.le (.num 0) (.add (.var 0) (.neg (.var 5)))) (.le (.num 0) (.add (.add (.neg (.var 6)) (.var 8)) (.var 10))))) (.branch 17 (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.neg (.num 2)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.var 5) (.mulL (-8) (.var 6)))) (.alt (.le (.num 0) (.add (.var 0) (.mulL (-6) (.var 6)))) (.alt (.le (.num 0) (.add (.add (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 5))) (.mulL (3) (.var 6))) (.var 10)) (.var 12))) (.le (.num 0) (.add (.add (.add (.mulL (-2) (.var 5)) (.mulL (6) (.var 6))) (.var 8)) (.var 10)))))))))) (.branch 21 (.branch 19 (.leaf (.le (.num 0) (.add (.neg (.num 256)) (.var 6)))) (.branch 20 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-328464034) (.var 0))) (.mulL (-246348026) (.var 2))) (.mulL (-13762160) (.var 3))) (.mulL (822092771) (.var 4))) (.mulL (492696049) (.var 5))) (.mulL (-746423316) (.var 8))) (.mulL (-822092776) (.var 10))) (.mulL (1000000000) (.var 11))) (.mulL (-55048638) (.var 13))))))) (.branch 22 (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4))))) (.branch 23 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 7)))) (.le (.num 0) (.var 7)))) (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 17 (.step 12 (.step 21 (.sum 42 11 0x1a3fcdf00e2727ed440702727ed58180000003809000000008281d5df1f4058068ff3802677359400050eb616a300631d31ae400364d76f182a) (.step 22 (.sum 13 4 0x816201100c811) (.step 15 (.step 16 (.sum 42 12 0x58fb08280009c9fb5101e01a3fce009988011f4010c4008fa00b0000000282a77359400080000000e024000000020a02727ed58181d5df1f40581a3fcdf00e) (.step 23 (.sum 13 4 0x402204605c820) (.sum 42 12 0xa0ab10023e802e09c9fb56060000000e02477359400008068ff38026000000020a340c270a000620047d00407577c7d016068ff37c0389c9fb5101e))) (.sum 41 11 0x6e305458001d6c2d620489c9fb5101c000000041401a3fce0098347f9be01c2727ed581875b0b5180f620047c6013b9aca000047577c7d016)))) (.step 12 (.sum 14 3 0x20242060822) (.sum 42 11 0xeb616a3006000000020a1393f6ac024068ff37c0389c9fb5101c1d5df1f406188011f1804773594000082727ed582201a3fce009aa422bb9000))) (.step 17 (.step 21 (.step 12 (.sum 42 11 0x828d935dbc60a82727ed581801a3fce0099dcd6500014068ff37c038c74c6b90001d5df1f4058eb616a3006000000380909c9fb5101c) (.step 12 (.sum 42 11 0x68ff3802658fb08280009c9fb51022620047d001b64d76f182a068ff37c0387577c7d00c3abbe3e20600000004024773594000500000000828) (.sum 42 11 0x7577c7b81c000000020a0ee7458e800d935dbc60a87577c7d018068ff37c038eaef90102477359400051128957880601a3fce00982727ed5822))) (.step 22 (.sum 13 4 0x402201a058811) (.step 12 (.step 15 (.step 16 (.sum 42 12 0x1d5df1f405800000008280000000a0a89c9fb5101ec4008fa00b188011f40107735940008163ec20a000068ff37c038068ff38026000000380902727ed5818) (.step 23 (.sum 13 4 0x40240b9022820) (.sum 42 12 0x2727ed440787577c7d016620047d004340c270a000000000020a01a3fcdf00e01a3fce0099dcd65000020000000a0ab10023e802e09c9fb56060000000e024))) (.sum 41 11 0x9c9fb560637182a2c000068ff3802675b0b5180f1d5df1f4059393f6a20381a3fcdf00e75b0b588127735940000b10023e30080000000828)) (.step 12 (.step 16 (.sum 42 12 0xc4008fa00b188011f401058fb0828000068ff380263abbe3e20601a3fcdf00e2727ed44088000000082877359400080000000282a1d5df1f40300000004024) (.step 23 (.sum 13 4 0x408a01104102e) (.sum 42 12 0x1a3fce009988011f40101d5df1f4030000000282a3abbe3e206310023e802ed0309c280000000000828773594000081a3fcdf00e2727ed440880000004024))) (.sum 42 12 0x773594000087577c7b81c068ff37c03912895788101d5df1e4010068ff380268944abc40b02727ed5822b2d2aa3a00000000008281d5df1f4060eaef901024))))) (.step 17 (.sum 43 14 0x419f82d80730f1e89501c000000050503ad85a8c020eb616a300da4b56e7100c0419f83004dea0166de0136281e140003fcb938c812b4553ce8004b0890fa408961121f48057ac78277024) (.sum 41 11 0x68ff37c03b10023e30089d836a802400000004147735940000b7182a2c0009c9fb5101c3abbe3e8063ad85a8c0880d1fe7004d8872f9e812))))
  h (by decide +kernel)
end G75E15z02
namespace G75E15z03
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 110 (.branch 55 (.branch 27 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 8))) (.branch 2 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 8))) (.neg (.var 11))))))) (.branch 4 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 4))))) (.branch 5 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 8)) (.mulL (2) (.var 9))) (.mulL (-4) (.var 11))) (.neg (.var 12))))) (.leaf (.le (.num 0) (.var 1)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 2))) (.branch 8 (.leaf (.le (.num 0) (.var 13))) (.leaf (.le (.num 0) (.add (.var 0) (.var 6)))))) (.branch 11 (.branch 10 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 4)) (.mulL (-2) (.var 7))) (.var 10))) (.le (.num 0) (.add (.add (.var 4) (.mulL (2) (.var 7))) (.neg (.var 10)))))) (.leaf (.le (.num 0) (.add (.var 5) (.mulL (-4) (.var 6)))))) (.branch 12 (.leaf (.alt (.le (.num 0) (.add (.var 5) (.mulL (-8) (.var 6)))) (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.mulL (5) (.var 6)) (.neg (.var 9))) (.var 10)) (.neg (.var 12)))) (.le (.num 0) (.add (.add (.add (.mulL (-9) (.var 6)) (.var 9)) (.neg (.var 10))) (.var 12))))))) (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 5))) (.var 10)) (.var 12))) (.le (.num 0) (.add (.add (.add (.var 1) (.mulL (2) (.var 5))) (.neg (.var 10))) (.neg (.var 12)))))))))) (.branch 20 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.add (.add (.add (.var 8) (.mulL (2) (.var 10))) (.mulL (-4) (.var 11))) (.neg (.var 12))))) (.branch 15 (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.both (.le (.num 0) (.add (.neg (.num 1)) (.var 1))) (.le (.num 0) (.add (.num 1) (.neg (.var 1))))))) (.leaf (.le (.num 0) (.add (.neg (.num 256)) (.var 6)))))) (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 3)) (.mulL (31) (.var 8))) (.mulL (-8) (.var 9))) (.mulL (4) (.var 12)))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-328464034) (.var 0))) (.mulL (-246348026) (.var 2))) (.mulL (-13762160) (.var 3))) (.mulL (822092771) (.var 4))) (.mulL (492696049) (.var 5))) (.mulL (-746423316) (.var 8))) (.mulL (-822092776) (.var 10))) (.mulL (1000000000) (.var 11))) (.mulL (-55048638) (.var 13))))) (.leaf (.alt (.le (.num 0) (.add (.num 665) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 666)) (.var 9)))))))) (.branch 23 (.branch 21 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.add (.neg (.num 1)) (.var 8))))) (.branch 22 (.leaf (.alt (.le (.num 0) (.add (.num 1331) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1332)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 717) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 718)) (.var 10))))))) (.branch 25 (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.num 358) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 359)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 257)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 256) (.var 0)))))) (.branch 26 (.leaf (.alt (.le (.num 0) (.add (.num 359) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 360)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4)))))))))) (.branch 41 (.branch 34 (.branch 30 (.branch 28 (.leaf (.alt (.le (.num 0) (.add (.num 257) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 258)) (.var 6))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.add (.num 722) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 723)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 1032) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1033)) (.var 5))))))) (.branch 32 (.branch 31 (.leaf (.alt (.le (.num 0) (.add (.num 671) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 672)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 259)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 258) (.var 0)))))) (.branch 33 (.leaf (.alt (.le (.num 0) (.add (.num 1346) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1347)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.neg (.num 1)) (.var 1)))))))) (.branch 37 (.branch 35 (.leaf (.alt (.le (.num 0) (.add (.num 1036) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1037)) (.var 5))))) (.branch 36 (.leaf (.alt (.le (.num 0) (.add (.num 259) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 260)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 363) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 364)) (.var 7))))))) (.branch 39 (.branch 38 (.leaf (.alt (.le (.num 0) (.add (.num 1353) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1354)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 260) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 261)) (.var 6)))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.add (.num 678) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 679)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 731) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 732)) (.var 10))))))))) (.branch 48 (.branch 44 (.branch 42 (.leaf (.alt (.le (.num 0) (.add (.num 365) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 366)) (.var 7))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.num 680) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 681)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 262)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 261) (.var 0))))))) (.branch 46 (.branch 45 (.leaf (.alt (.le (.num 0) (.add (.num 733) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 734)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 1048) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1049)) (.var 5)))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.num 1363) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1364)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 262) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 263)) (.var 6)))))))) (.branch 51 (.branch 49 (.leaf (.alt (.le (.num 0) (.add (.num 736) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 737)) (.var 10))))) (.branch 50 (.leaf (.alt (.le (.num 0) (.add (.num 1052) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1053)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.num 684) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 685)) (.var 9))))))) (.branch 53 (.branch 52 (.leaf (.alt (.le (.num 0) (.add (.num 263) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 264)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 1372) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1373)) (.var 12)))))) (.branch 54 (.leaf (.alt (.le (.num 0) (.add (.num 369) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 370)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 265)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 264) (.var 0))))))))))) (.branch 82 (.branch 68 (.branch 61 (.branch 58 (.branch 56 (.leaf (.alt (.le (.num 0) (.add (.num 370) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 371)) (.var 7))))) (.branch 57 (.leaf (.alt (.le (.num 0) (.add (.num 1061) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1062)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.num 265) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 266)) (.var 6))))))) (.branch 59 (.leaf (.alt (.le (.num 0) (.add (.num 691) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 692)) (.var 9))))) (.branch 60 (.leaf (.alt (.le (.num 0) (.add (.num 1383) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1384)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 745) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 746)) (.var 10)))))))) (.branch 64 (.branch 62 (.leaf (.alt (.le (.num 0) (.add (.num 372) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 373)) (.var 7))))) (.branch 63 (.leaf (.alt (.le (.num 0) (.add (.num 693) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 694)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 267)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 266) (.var 0))))))) (.branch 66 (.branch 65 (.leaf (.alt (.le (.num 0) (.add (.num 747) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 748)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 1068) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1069)) (.var 5)))))) (.branch 67 (.leaf (.alt (.le (.num 0) (.add (.num 267) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 268)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 750) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 751)) (.var 10))))))))) (.branch 75 (.branch 71 (.branch 69 (.leaf (.alt (.le (.num 0) (.add (.num 1394) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1395)) (.var 12))))) (.branch 70 (.leaf (.alt (.le (.num 0) (.add (.num 697) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 698)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 1073) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1074)) (.var 5))))))) (.branch 73 (.branch 72 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 269)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 268) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.num 376) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 377)) (.var 7)))))) (.branch 74 (.leaf (.alt (.le (.num 0) (.add (.num 269) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 270)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 377) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 378)) (.var 7)))))))) (.branch 78 (.branch 76 (.leaf (.alt (.le (.num 0) (.add (.num 1405) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1406)) (.var 12))))) (.branch 77 (.leaf (.alt (.le (.num 0) (.add (.num 270) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 271)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 704) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 705)) (.var 9))))))) (.branch 80 (.branch 79 (.leaf (.alt (.le (.num 0) (.add (.num 759) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 760)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 272)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 271) (.var 0)))))) (.branch 81 (.leaf (.alt (.le (.num 0) (.add (.num 380) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 381)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 272) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 273)) (.var 6)))))))))) (.branch 96 (.branch 89 (.branch 85 (.branch 83 (.leaf (.alt (.le (.num 0) (.add (.num 764) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 765)) (.var 10))))) (.branch 84 (.leaf (.alt (.le (.num 0) (.add (.num 1420) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1421)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 710) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 711)) (.var 9))))))) (.branch 87 (.branch 86 (.leaf (.alt (.le (.num 0) (.add (.num 1093) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1094)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 274)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 273) (.var 0)))))) (.branch 88 (.leaf (.alt (.le (.num 0) (.add (.num 712) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 713)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 383) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 384)) (.var 7)))))))) (.branch 92 (.branch 90 (.leaf (.alt (.le (.num 0) (.add (.num 1098) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1099)) (.var 5))))) (.branch 91 (.leaf (.alt (.le (.num 0) (.add (.num 769) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 770)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 384) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 385)) (.var 7))))))) (.branch 94 (.branch 93 (.leaf (.alt (.le (.num 0) (.add (.num 275) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 276)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 717) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 718)) (.var 9)))))) (.branch 95 (.leaf (.alt (.le (.num 0) (.add (.num 1435) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1436)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 773) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 774)) (.var 10))))))))) (.branch 103 (.branch 99 (.branch 97 (.leaf (.alt (.le (.num 0) (.add (.num 1105) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1106)) (.var 5))))) (.branch 98 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 277)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 276) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.num 387) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 388)) (.var 7))))))) (.branch 101 (.branch 100 (.leaf (.alt (.le (.num 0) (.add (.num 277) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 278)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 778) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 779)) (.var 10)))))) (.branch 102 (.leaf (.alt (.le (.num 0) (.add (.num 1446) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1447)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 723) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 724)) (.var 9)))))))) (.branch 106 (.branch 104 (.leaf (.alt (.le (.num 0) (.add (.num 1113) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1114)) (.var 5))))) (.branch 105 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 279)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 278) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.num 725) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 726)) (.var 9))))))) (.branch 108 (.branch 107 (.leaf (.alt (.le (.num 0) (.add (.num 279) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 280)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 391) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 392)) (.var 7)))))) (.branch 109 (.leaf (.alt (.le (.num 0) (.add (.num 1457) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1458)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 280) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 281)) (.var 6)))))))))))) (.branch 165 (.branch 137 (.branch 123 (.branch 116 (.branch 113 (.branch 111 (.leaf (.alt (.le (.num 0) (.add (.num 786) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 787)) (.var 10))))) (.branch 112 (.leaf (.alt (.le (.num 0) (.add (.num 1461) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1462)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 1124) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1125)) (.var 5))))))) (.branch 114 (.leaf (.alt (.le (.num 0) (.add (.num 787) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 788)) (.var 10))))) (.branch 115 (.leaf (.alt (.le (.num 0) (.add (.num 393) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 394)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 282)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 281) (.var 0)))))))) (.branch 119 (.branch 117 (.leaf (.alt (.le (.num 0) (.add (.num 394) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 395)) (.var 7))))) (.branch 118 (.leaf (.alt (.le (.num 0) (.add (.num 282) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 283)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 792) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 793)) (.var 10))))))) (.branch 121 (.branch 120 (.leaf (.alt (.le (.num 0) (.add (.num 1472) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1473)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 736) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 737)) (.var 9)))))) (.branch 122 (.leaf (.alt (.le (.num 0) (.add (.num 1133) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1134)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 284)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 283) (.var 0))))))))) (.branch 130 (.branch 126 (.branch 124 (.leaf (.alt (.le (.num 0) (.add (.num 738) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 739)) (.var 9))))) (.branch 125 (.leaf (.alt (.le (.num 0) (.add (.num 284) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 285)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 398) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 399)) (.var 7))))))) (.branch 128 (.branch 127 (.leaf (.alt (.le (.num 0) (.add (.num 1483) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1484)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 285) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 286)) (.var 6)))))) (.branch 129 (.leaf (.alt (.le (.num 0) (.add (.num 800) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 801)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 1487) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1488)) (.var 12)))))))) (.branch 133 (.branch 131 (.leaf (.alt (.le (.num 0) (.add (.num 1144) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1145)) (.var 5))))) (.branch 132 (.leaf (.alt (.le (.num 0) (.add (.num 801) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 802)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 400) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 401)) (.var 7))))))) (.branch 135 (.branch 134 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 287)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 286) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.num 401) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 402)) (.var 7)))))) (.branch 136 (.leaf (.alt (.le (.num 0) (.add (.num 287) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 288)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 806) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 807)) (.var 10)))))))))) (.branch 151 (.branch 144 (.branch 140 (.branch 138 (.leaf (.alt (.le (.num 0) (.add (.num 1498) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1499)) (.var 12))))) (.branch 139 (.leaf (.alt (.le (.num 0) (.add (.num 749) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 750)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 1153) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1154)) (.var 5))))))) (.branch 142 (.branch 141 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 289)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 288) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.num 751) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 752)) (.var 9)))))) (.branch 143 (.leaf (.alt (.le (.num 0) (.add (.num 289) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 290)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 405) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 406)) (.var 7)))))))) (.branch 147 (.branch 145 (.leaf (.alt (.le (.num 0) (.add (.num 1161) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1162)) (.var 5))))) (.branch 146 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 291)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 290) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.num 1513) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1514)) (.var 12))))))) (.branch 149 (.branch 148 (.leaf (.alt (.le (.num 0) (.add (.num 291) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 292)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 817) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 818)) (.var 10)))))) (.branch 150 (.leaf (.alt (.le (.num 0) (.add (.num 408) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 409)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 293)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 292) (.var 0))))))))) (.branch 158 (.branch 154 (.branch 152 (.leaf (.alt (.le (.num 0) (.add (.num 1523) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1524)) (.var 12))))) (.branch 153 (.leaf (.alt (.le (.num 0) (.add (.num 1172) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1173)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.num 762) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 763)) (.var 9))))))) (.branch 156 (.branch 155 (.leaf (.alt (.le (.num 0) (.add (.num 293) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 294)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 764) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 765)) (.var 9)))))) (.branch 157 (.leaf (.alt (.le (.num 0) (.add (.num 411) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 412)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 1178) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1179)) (.var 5)))))))) (.branch 161 (.branch 159 (.leaf (.alt (.le (.num 0) (.add (.num 825) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 826)) (.var 10))))) (.branch 160 (.leaf (.alt (.le (.num 0) (.add (.num 412) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 413)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 295) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 296)) (.var 6))))))) (.branch 163 (.branch 162 (.leaf (.alt (.le (.num 0) (.add (.num 769) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 770)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 1184) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1185)) (.var 5)))))) (.branch 164 (.leaf (.alt (.le (.num 0) (.add (.num 829) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 830)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 297)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 296) (.var 0))))))))))) (.branch 192 (.branch 178 (.branch 171 (.branch 168 (.branch 166 (.leaf (.alt (.le (.num 0) (.add (.num 1544) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1545)) (.var 12))))) (.branch 167 (.leaf (.alt (.le (.num 0) (.add (.num 297) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 298)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 834) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 835)) (.var 10))))))) (.branch 169 (.leaf (.alt (.le (.num 0) (.add (.num 1550) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1551)) (.var 12))))) (.branch 170 (.leaf (.alt (.le (.num 0) (.add (.num 775) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 776)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 299)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 298) (.var 0)))))))) (.branch 174 (.branch 172 (.leaf (.alt (.le (.num 0) (.add (.num 418) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 419)) (.var 7))))) (.branch 173 (.leaf (.alt (.le (.num 0) (.add (.num 1198) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1199)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.num 299) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 300)) (.var 6))))))) (.branch 176 (.branch 175 (.leaf (.alt (.le (.num 0) (.add (.num 419) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 420)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 1201) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1202)) (.var 5)))))) (.branch 177 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 301)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 300) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.num 782) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 783)) (.var 9))))))))) (.branch 185 (.branch 181 (.branch 179 (.leaf (.alt (.le (.num 0) (.add (.num 843) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 844)) (.var 10))))) (.branch 180 (.leaf (.alt (.le (.num 0) (.add (.num 301) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 302)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 1570) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1571)) (.var 12))))))) (.branch 183 (.branch 182 (.leaf (.alt (.le (.num 0) (.add (.num 785) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 786)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 846) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 847)) (.var 10)))))) (.branch 184 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 303)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 302) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.num 1575) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1576)) (.var 12)))))))) (.branch 188 (.branch 186 (.leaf (.alt (.le (.num 0) (.add (.num 1212) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1213)) (.var 5))))) (.branch 187 (.leaf (.alt (.le (.num 0) (.add (.num 303) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 304)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 425) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 426)) (.var 7))))))) (.branch 190 (.branch 189 (.leaf (.alt (.le (.num 0) (.add (.num 1218) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1219)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.num 792) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 793)) (.var 9)))))) (.branch 191 (.leaf (.alt (.le (.num 0) (.add (.num 426) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 427)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 306)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 305) (.var 0)))))))))) (.branch 206 (.branch 199 (.branch 195 (.branch 193 (.leaf (.alt (.le (.num 0) (.add (.num 1591) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1592)) (.var 12))))) (.branch 194 (.leaf (.alt (.le (.num 0) (.add (.num 306) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 307)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 859) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 860)) (.var 10))))))) (.branch 197 (.branch 196 (.leaf (.alt (.le (.num 0) (.add (.num 429) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 430)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 308)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 307) (.var 0)))))) (.branch 198 (.leaf (.alt (.le (.num 0) (.add (.num 1601) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1602)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 1232) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1233)) (.var 5)))))))) (.branch 202 (.branch 200 (.leaf (.alt (.le (.num 0) (.add (.num 801) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 802)) (.var 9))))) (.branch 201 (.leaf (.alt (.le (.num 0) (.add (.num 308) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 309)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 803) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 804)) (.var 9))))))) (.branch 204 (.branch 203 (.leaf (.alt (.le (.num 0) (.add (.num 432) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 433)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 1238) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1239)) (.var 5)))))) (.branch 205 (.leaf (.alt (.le (.num 0) (.add (.num 867) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 868)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 433) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 434)) (.var 7))))))))) (.branch 213 (.branch 209 (.branch 207 (.leaf (.alt (.le (.num 0) (.add (.num 310) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 311)) (.var 6))))) (.branch 208 (.leaf (.alt (.le (.num 0) (.add (.num 808) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 809)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 1244) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1245)) (.var 5))))))) (.branch 211 (.branch 210 (.leaf (.alt (.le (.num 0) (.add (.num 871) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 872)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 312)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 311) (.var 0)))))) (.branch 212 (.leaf (.alt (.le (.num 0) (.add (.num 1622) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1623)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 312) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 313)) (.var 6)))))))) (.branch 216 (.branch 214 (.leaf (.alt (.le (.num 0) (.add (.num 876) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 877)) (.var 10))))) (.branch 215 (.leaf (.alt (.le (.num 0) (.add (.num 814) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 815)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 314)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 313) (.var 0))))))) (.branch 218 (.branch 217 (.leaf (.alt (.le (.num 0) (.add (.num 1632) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 1633)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 1256) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 1257)) (.var 5)))))) (.branch 219 (.leaf (.alt (.le (.num 0) (.add (.num 439) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 440)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 314) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 315)) (.var 6)))))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 14 (.step 19 (.step 20 (.sum 43 14 0x347f9c010188011f4008fef560da03c620047d00299a0b9e901401a3fcdf00e310023e300c00000002090c4008fa00c07577c7d00c620047d004c2727ed440411289577c0a4432e2d0002) (.step 11 (.sum 45 14 0x2117eb85603c07577c7d00c000000004120c4008fa00986682e7a4008188011f180600d1fe6f8070620047d0020310023e8014777456a200200347f9c01002727ed44040310023e803022512aef816) (.step 11 (.sum 44 14 0x310023e80260068ff3802001a3fcdf00e777456a200222512aef81400000000824188011f400809c9fb51016188011f180607577c7d00c188011f400a188011f4018334173d20048944abbe01e) (.step 11 (.sum 43 14 0x1878f44a80849958edd814310023e80112600d770060419f82d80725b994560280419f8300412600d770029981589800e310023e801600000005049ea0166de01925ab73880600639f5901e) (.sum 16 9 0x700210140816080a282608181008881e3004))))) (.step 11 (.sum 43 13 0x2a3c342a00093006ba900c28ef5804078b033abb806188011f400a0275fb50040620047d00600000000c1204ebf69d00e113031a0004620047d00682799c7f40b1d5df1f3010) (.step 11 (.sum 43 14 0x275fb500040aac670e00409e671fd02804ebf6a0088c4008fa00c13cce3fa01e0000000304813afda7403937a2d2f0011d5df1f301693006ba900c620047d0028c4008fa00d1606757700c) (.step 11 (.step 21 (.sum 43 13 0x188011f402a0eaef8fa0182727ed44040ee6b28000e188011f400a0347f9be01dfdeac1b4078c4008fa00c0068ff3802044a255df02858fb0828000c4008f8c0300000000824) (.step 22 (.sum 15 7 0x1405341640165014a062013182a) (.step 23 (.sum 13 4 0x40340b902682c) (.step 24 (.step 25 (.sum 42 15 0x2349aa510301d5df1f403076a40ae00801a3fce00825134363806000000020901a3fcdf00e64998b900cad13a5a2010773a2c6e05163ec20a00a324cc5c804c024624801c58fb0828060ed4815c016) (.step 26 (.sum 44 15 0x66c8cecc80a00639f590322242ef9980834ee7f7980066c8cecc818ab4eadee0344485df330160031cfac81266c8cecd81402defa880204485df370104792049a01c0b7bea1900e000000038243364676b00c) (.step 27 (.sum 44 15 0x2c0ceae980a2c0ceaee00c596ba15280009d7ed3a00e0eaef8f88080275fb500200000000302478147a1e01ccd919d9b0363abbe3e60101d5df1f101649958edd812496adccb8062c0ceae9818932b1dbb032) (.step 28 (.sum 42 14 0x1d5df1f403188011f1806773a2c6e050024624801c068ff37c03963ec20a00a2727ed44040068ff380201da902b8020000000082458fb0828060ed4815c0168d26a9440d8c933172038) (.step 29 (.sum 42 11 0x2242ef9983aee6b2800072c7d84140000347f9c0081393f6a20100d1fe6f803800000010241393f6a205310023e80383abbe3e803310023e3006) (.step 30 (.step 20 (.sum 44 14 0x4e4fda8814310023e80188865c5a0002310023e80086682e7a40280eaef8fa00c1393f6a2010310023e800a0000000102400d1fe700200347f9be00e3fbd583683a620047d003c310023e3006) (.sum 44 14 0x66c8cecc8184485df330162242ef998080b7bea1900e66c8cecd81402defa8802034ee7f798283364676b00c0000000382466c8cecc80aab807d9a8064792049a01c4485df370100031cfac838)) (.step 31 (.step 32 (.sum 44 14 0x188011f400a22512aef81401a3fcdf00e01a3fce00080068ff3802207577c7d00c8944abbe01000000000824188011f1806188011f4018173d718001c7f7ab06d03e049be3a2000188011f4040) (.step 20 (.step 33 (.step 34 (.sum 15 9 0x6844502881098144002201080668202016) (.step 35 (.sum 45 14 0x310023e801125f29c1d04624cac76ec2200833f06008093006bb8014498035dc0181981589800e1ea0166de0181067e0b601c310023e801612dcca2b000092d5b9c40300000000504830f1e895010) (.step 36 (.sum 15 11 0xa0184042813a0904058c052002303060a180a7046) (.step 37 (.sum 43 14 0x1fdeac1b409000000020240347f9c0040890bbe3e01ac7d84140001d5df1f400c4e4fda880202727ed4405112177ccc052242ef998184485df33095fdeac1b4123b9aca0000e068ff37c00e) (.step 38 (.sum 45 14 0x4e4fda880200df878a682824cac76ec2507577c7d00300347f9c0040120f17be002bf29cd4f826188011f1801844a255df0101d5df1f100a0000000101207577c7c40600d1fe6f801c44a255df016) (.step 39 (.sum 43 14 0xc4008f8c03188011f40080347f9be01c1d5df1f4030c4008fa00c7f7ab06d04c44a255df028620047d0028000000041209c9fb51010620047d009c01a3fce00822197168001334173d2028) (.step 40 (.sum 43 14 0x24c01aea4034485df3304e0275fb5004165a0bc00072242ef9980b04ebf69d00e2c0ceaee0187577c7cc041fc5c4450280000000182485788c3c00173fb4df2052242ef9980c4485df3300a) (.step 41 (.sum 13 4 0x82920190a0813) (.step 42 (.sum 43 15 0x1a3fcdf0039393f6a20082242ef8f806890bbe660a8000000080900d1fe700102242ef998187f7ab06d0247577c7d003112177ccc040dcdc6a48281393f6a2028890bbe660288eb15330017f7ab06d052) (.step 43 (.step 44 (.sum 15 10 0x80b200250b060a0c0c7010602860284047056) (.step 45 (.sum 42 11 0x2c7d841400000000004090eaef8fa00cc4008f8c01b10023e80580d1fe6f80384e4fda88140347f9c0082242ef9985a4e4fda88043b9aca0001c) (.step 46 (.sum 42 13 0x4e4fda88144e4fda880400000001024c4008fa002b10023e805cb1f61050003fbd583685a3abbe3e8033b9aca0001cc4008f8c01b10023e80180d1fe6f80380d1fe70020) (.step 47 (.sum 45 14 0x3abbe3e2014620047c600606fc3c5341407577c7d0030241e2f7c00444a255df01624cac76ec2e07577c7c40600d1fe6f801d7e539a9f05e00d1fe7001009c9fb51004044a255df01000000002024) (.step 48 (.sum 15 9 0x705e50c08008c14301430144058c0c0808) (.step 49 (.sum 42 11 0xd1fe700200d1fe6f8039393f6a2010890bbe661884e4fda88143abbe3e803310023e80600000000409310023e3006b1f61050003b9aca0001c) (.step 50 (.sum 44 14 0x310023e8008310023e800a3fbd58368628865c5a0002000000010240347f9be00e6682e7a4028620047d006404e4fda8814310023e30061393f6a20100eaef8fa00c310023e801800d1fe70020) (.step 51 (.sum 43 14 0x347f9c0100c4008fa0188e1450660cc310023e80280d1fe6f8071dcd650001c13a231f70c41d5df1f4030c4008f8c0300000000824188011f40c82727ed44040620047d00b163ec20a000) (.step 52 (.sum 43 13 0x1a3fcdf00e310023e803058fb0828000c4008fa03422512aef8143b9aca000381d5df1f4033fbd583683309c9fb5101000000001048620047d0028c4008f8c030068ff38020) (.step 53 (.sum 16 11 0x6813602820085014800268064016280a28183868d06a) (.step 54 (.step 55 (.sum 15 12 0x500c20210013014301460638367010305141b880b2813) (.step 56 (.sum 43 12 0x2727ed440203abbe3e80301a3fcdf007310023e80120000000a0680347f9c008000000008122c7d841400009c9fb51028ee6b280007112177ccc38620047d006e) (.step 57 (.sum 45 14 0x93006bb80147a8059b780624c01aee00c0c3c7a254040620047d002c25b9945600092f94e0e839126563b761c0000000050483302b13001c0c4008fa004092d5b9c40300419f8300400833f05b00e) (.step 58 (.sum 43 14 0x188011f403a188011f4018310023e300c2727ed440411289577c0a07577c7d00cfef560da0e510cb8b400080d1fe6f807188011f4008310023e8014cd05cf480a000000004120068ff38020) (.step 59 (.sum 43 13 0x1a3fcdf00e1393f6a2020620047c6018000000041222512aef8140eaef8fa01858fb0828000c4008fa03b188011f400a310023e803001a3fce0083fbd58368391dcd650001c) (.step 60 (.sum 15 7 0x1005a80a4074d0f0a0614051876) (.step 61 (.sum 13 4 0x43c204d00d07a) (.step 62 (.sum 43 15 0x890bbe660288eb15330012727ed440100d1fe6f801c2727ed44053fbd583683d2242ef99808890bbe660f8068ff38008112177c7c030dcdc6a48284485df3303000000008090eaef8fa0063fbd5836812) (.step 63 (.step 64 (.sum 15 10 0x1001180a1010a20080b707e3030c050c147010) (.step 65 (.sum 42 11 0x10244e4fda8804310023e8080b1f61050002242ef99882ee6b28000700d1fe70020c4008f8c018eaef8fa00c1393f6a2050347f9be00e) (.step 66 (.sum 45 14 0x1067e0b601c7a8059b780612dcca2b000126563b76208496adce2018498035dc0181878f44a8080620047d002093006bb8014310023e801600000001412497ca707421066056260038020cfc18020) (.step 67 (.sum 15 9 0x8083014c0538421828510c60610011016) (.step 68 (.sum 43 13 0x2727ed440100347f9c0040fef560da21ac7d84140002242ef99818ee6b28000380000000809112177ccc441d5df1f400cc4008f8c00c2727ed4405112177ccc05068ff37c00e) (.step 69 (.sum 14 5 0x108a22208088009828) (.step 70 (.sum 42 14 0xc4008f8c01988011f4018620047d0028347f9be00eee6b2800070fe2e22288c4e4fda880400000001024620047d022988011f4016b1f61050000eaef8fa00c0347f9c00823851419814) (.step 71 (.step 72 (.sum 15 12 0x500c8009409982860282020c0550903031c0438471016) (.step 73 (.sum 44 15 0x78147a1e01c0eaef8f8808932b1dbb0901d5df1f101649958edd8123abbe3e6010496adccb8062c0ceae980a0275fb50020596ba15280009d7ed3a00e2c0ceaee00c000000030242c0ceae9818cd919d9b092) (.step 74 (.sum 15 11 0x4058c0528066028a04f8495094303060a04042002) (.step 75 (.sum 43 14 0x10127735940001c0d1fe6f801dfdeac1b425112177ccc0509c9fb510143abbe3e8018890bbe6606112177c7c0358fb08280007f7ab06d0249c9fb51004112177ccc4b01a3fce0020) (.step 76 (.sum 45 14 0x404822512aef8080eaef8f880c188011f180180d1fe6f801c44a255df0160eaef8f880509c9fb510042fca7353e1300df878a682824cac76ec4b0068ff3800803abbe3e8018120f17be002) (.step 77 (.sum 43 14 0x3abbe3e806188011f18068865c5a0004c4008fa02699a0b9e9014188011f4018310023e8014620047d00200d1fe6f8077f7ab06d09800d1fe70040000000020904e4fda880822512aef814) (.step 78 (.sum 43 14 0x9d7ed40101606757700c890bbe6603173fb4df2051fc5c44504e498035d4806890bbe661350af11878000275fb4e8074485df3300a890bbe6602d65a0bc000700000000c121d5df1f3010) (.step 79 (.step 80 (.sum 15 12 0x3031c04285028064004405980a182830142021409f09e) (.step 81 (.sum 44 15 0x3abbe3e60102c0ceaee00c596ba15280009d7ed3a00e496adccb8060275fb50020932b1dbb0a01d5df1f101649958edd8120eaef8f880878147a1e01c000000030242c0ceae9818cd919d9b0a22c0ceae980a) (.step 82 (.sum 15 9 0x3014202c2023851200251486028c0c1828) (.step 83 (.sum 43 13 0x20247f7ab06d1487577c7d00300d1fe700102242ef9980ab1f61050000890bbe6629912177ccc0c09c9fb51014c4008f8c00c9c9fb510043b9aca0000e068ff37c00e) (.step 84 (.sum 14 5 0x8a680090a860a0808) (.step 85 (.sum 42 14 0x620047d0060eaef8fa00c8e14506605188011f40a800000004090fe2e2228aab1f61050000347f9be00e620047d005b10023e30060347f9c008188011f400aee6b2800071393f6a2010) (.step 86 (.step 87 (.sum 44 14 0x188011f400a01a3fcdf00e4432e2d000207577c7d00c334173d2028188011f4008000000008240068ff38020188011f1806310023e80ae7f7ab06d0ac188011f40188944abbe01022512aef814) (.step 88 (.sum 14 10 0x62b1014404c8ae205a0b020610062029810) (.step 89 (.sum 43 12 0x620047d002588011f402c163ec20a000000000050341d5df1f4018000000040902727ed440a3b9aca0001c2727ed44020890bbe662c81a3fcdf00700d1fe70020) (.step 90 (.sum 15 9 0x300aa169000900b28142010e2c98143018) (.step 91 (.sum 13 4 0x45a42d900c813) (.step 92 (.sum 44 15 0x3abbe3e601078147a1e01c496adccb8060eaef8f8808000000030242c0ceae980a09d7ed3a00e2c0ceae981849958edd8120275fb50020596ba152800932b1dbb0b62c0ceaee00c1d5df1f1016cd919d9b0b8) (.step 93 (.sum 43 14 0x188011f405d188011f40180eaef8fa019fdeac1b42e0c4008fa00422512aef8148865c5a00042727ed440419a0b9e901400000000824310023e300c01a3fce00800d1fe6f807188011f400a) (.step 94 (.sum 43 13 0x188011f400a1393f6a202058fb0828000000000041222512aef814fef560da170068ff37c038c4008fa00c0068ff380203b9aca00038620047c60183abbe3e806188011f40bc) (.step 95 (.sum 15 7 0xa02940c18bca02902eb45f4016) (.step 96 (.sum 42 11 0x4e4fda8814890bbe66300eaef8fa00cee6b280007310023e80bec4008f8c0180d1fe7002000000004090347f9be00eb1f61050001393f6a2010) (.step 97 (.step 98 (.sum 15 12 0x4005c30980a10163014a04e862701030502020c0c2806) (.step 99 (.sum 44 15 0xcd919d9b0c62c0ceae9818932b1dbb0c409d7ed3a00e2c0ceaee00c2c0ceae980a0275fb50020596ba152800496adccb80649958edd8121d5df1f10163abbe3e601078147a1e01c000000030240eaef8f8808) (.step 100 (.sum 15 9 0x20023050c050c0510165191c318c0c0808) (.step 101 (.sum 43 13 0x1d5df1f400c00000004048890bbe6602bb9aca0000e068ff37c00eb1f61050000890bbe663284e4fda880a2242ef998184e4fda88020fef560da32310023e300301a3fce0020) (.step 102 (.sum 14 5 0x200260a10cc2328808) (.step 103 (.sum 42 14 0xee6b280007188011f40184e4fda8804188011f40168e145066050fe2e2228ce0000000409310023e3006b1f6105000188011f40cc0d1fe6f80380d1fe700203abbe3e803188011f400a) (.step 104 (.step 105 (.sum 44 14 0x310023e80d2188011f18068944abbe010188011f400a22512aef814188011f401801a3fcdf00e00000000824334173d2028188011f40084432e2d00020068ff380207f7ab06d0d007577c7d00c) (.step 106 (.sum 41 14 0x2c7d84140009d118fb814620047d06900000002093f8b888a1a8068ff380204e4fda8808620047c601988011f402ddcd650001c620047d00c310023e8028eaef8fa0181a3fcdf00e) (.step 107 (.sum 15 11 0x1c350c0c1828a1ac4059403301450262021001180a) (.step 108 (.sum 43 14 0xd1fe70010068ff37c00e4485df3303163ec20a0003b9aca0000e1d5df1f400c4485df1f00c0000000809112177ccc6c2727ed440107f7ab06d025fdeac1b435912177ccc0509c9fb51014) (.step 109 (.sum 45 14 0x4e4fda88020620047c600624cac76ec6c11289577c0580d1fe6f801c120f17be00200000001012037e1e29a0a03abbe3e801822512aef80800d1fe700105f94e6a7c3683abbe3e20141d5df1f1018) (.step 110 (.sum 15 9 0x1818301460a146e0808e1b4800880b3014) (.step 111 (.sum 43 13 0x1dcd650001c310023e80308944abbe050c4008f8c0309c9fb51010000000010481d5df1f4030b1f6105000188011f40de0347f9be01dfdeac1b43680347f9c010188011f400a) (.step 112 (.sum 13 5 0x84246e20651bd0e0) (.step 113 (.sum 15 9 0x300a6031438940a3028402ce3820011008) (.step 114 (.sum 13 4 0x87220190268e2) (.step 115 (.step 116 (.sum 15 12 0x3030a04d001180ae020202287470e6602860a080b2806) (.step 117 (.sum 44 15 0x1d5df1f10162c0ceae98180000000302449958edd8122c0ceaee00c0275fb500202c0ceae980acd919d9b0ea932b1dbb0e8496adccb80609d7ed3a00e3abbe3e60100eaef8f8808596ba15280078147a1e01c) (.step 118 (.sum 15 9 0x10163030c051476180a1011c3a8c142002) (.step 119 (.sum 43 13 0x620047c60063abbe3e80181a3fcdf003ac7d841400001a3fce00207f7ab06d1d8890bbe66061393f6a200809c9fb510144485df3301400000008093b9aca0000e2242ef998ee) (.step 120 (.sum 14 5 0x10f0800880823b9828) (.step 121 (.sum 42 14 0x620047d005988011f40184e4fda880400d1fe700200000000409188011f400aee6b28000723851419814b1f6105000310023e30063abbe3e803188011f40f03f8b888a3c8347f9be00e) (.step 122 (.step 123 (.sum 44 14 0x7577c7d00c188011f180601a3fcdf00e0000000082422512aef8144432e2d00028944abbe010188011f4018188011f40087f7ab06d0f4310023e80f6188011f400a334173d20280068ff38020) (.step 124 (.sum 41 14 0x188011f41ecc4008fa016620047d005310023e80600d1fe700409c9fb510103abbe3e80658fb082800000000010481a3fcdf00ec4008f8c03773594000713a231f7029fc5c4450f8) (.step 125 (.sum 15 11 0x8008c0550fa500dc3e140990163030c050c140808) (.step 126 (.sum 43 14 0x3b9aca0000e000000020247f7ab06d0249c9fb5100400d1fe7001058fb0828000fef560da1f4890bbe6606112177ccc05068ff37c00e3abbe3e8018890bbe663f112177c7c0309c9fb51014) (.step 127 (.sum 45 14 0x3abbe3e203044a255df016bf29cd4f87f0068ff3800803abbe3e201422512aef8080eaef8fa006037e1e29a0a0932b1dbb1f82727ed440100347f9be007000000008090241e2f7c004620047c6006) (.step 128 (.sum 15 9 0x8083014c05387f2900400460a080b1818) (.step 129 (.sum 43 13 0x2242ef99902b1f61050000068ff380080347f9be0073fbd58369004485df330300000000809310023e30031d5df1f400cee6b28000389c9fb51004112177ccc0509c9fb51014) (.step 130 (.sum 13 5 0x9028822401084819) (.step 131 (.sum 15 9 0x301850290009c82300a2010c0a100b5106) (.step 132 (.sum 13 4 0x8842419026806) (.step 133 (.step 134 (.sum 15 12 0x3050a01880b710a10114431409a0023030602b8083014) (.step 135 (.sum 44 15 0x3abbe3e60100275fb5002009d7ed3a00e2c0ceae980a2c0ceae981849958edd8121d5df1f1016cd919d9b10e78147a1e01c2c0ceaee00c0eaef8f8808596ba152800932b1dbb10c496adccb80600000003024) (.step 136 (.sum 15 9 0x10165220c050c0c18283015c4384042002) (.step 137 (.sum 43 13 0x620047c6006ee6b2800038068ff38008112177ccc892242ef9980a3abbe3e8018890bbe6606000000010123fbd58369104e4fda8802163ec20a00004e4fda880a068ff37c00e) (.step 138 (.sum 14 5 0x80844520022449828) (.step 139 (.sum 42 14 0x620047d0063b9aca0001cc4008f8c01988011f40164e4fda8804188011f400a0d1fe6f803988011f411400000004090eaef8fa00c3f8b888a45a3851419814b1f610500000d1fe70020) (.step 140 (.step 141 (.sum 44 14 0x824188011f400a8944abbe010188011f400807577c7d00c01a3fcdf00e7f7ab06d11822512aef814188011f40184432e2d0002310023e811a334173d2028188011f18060068ff38020) (.step 142 (.sum 41 14 0x3f8b888a238c4008fa11a620047d00b620047c6018eaef8fa0181a3fcdf00e620047d00501a3fce008188011f403000000008244e4fda880877359400072c7d84140009d118fb814) (.step 143 (.sum 15 11 0xc05388e181830514478c052806202c80084042813) (.step 144 (.sum 43 12 0x20481393f6a2051dcd650000e1393f6a2010620047d0024890bbe664801a3fcdf0070eaef8fa00c58fb0828000000000140d310023e808f00d1fe70020) (.step 145 (.step 146 (.sum 44 13 0x22512aef81401a3fcdf00e188011f4018188011f180607577c7d00c188011f4124000000008247f7ab06d1220068ff380208944abbe010188011f400a163ec20a0001dcd650001c) (.step 147 (.sum 45 14 0xc4008f8c00c0df878a68281393f6a200807577c7c40603abbe3e8018000000020240eaef8f88055f94e6a7c498241e2f7c004068ff37c00e24cac76ec9208944abbe0200347f9c004044a255df016) (.step 148 (.sum 15 9 0x10164005c498c0c0808525060a0c053014) (.step 149 (.sum 13 4 0x8952019026928) (.step 150 (.step 151 (.sum 44 13 0x824188011f412e1dcd650001c01a3fcdf00e188011f40180068ff380207f7ab06d12c07577c7d00c8944abbe010163ec20a000188011f180622512aef814188011f400a) (.step 152 (.sum 15 9 0x20428005a4c140a2016a25cc0a08042019) (.step 153 (.sum 44 14 0x310023e80083fbd583693004e4fda88148865c5a00020eaef8fa00c00d1fe700206682e7a40281393f6a20100347f9be00e00000001024310023e8018310023e800a310023e3006620047d0132) (.step 154 (.sum 43 14 0xb1f6105000000000008240eaef8fa018310023e8028ee6b28000e0c4008fa132188011f403001a3fce0082385141989a01a3fcdf00e13a231f72602727ed44040c4008f8c030c4008fa016) (.step 155 (.sum 43 14 0x2219716800122512aef8141393f6a2020620047d00203abbe3e80601a3fcdf00e310023e8014620047c601bfbd583689a00000000824620047d026ccd05cf480a00347f9c010188011f4018) (.step 156 (.sum 14 9 0x19342060936401a13840508162029013) (.step 157 (.sum 43 12 0x68ff37c01cee6b28000707577c7d00600000001024620047d0024b1f61050000068ff38010000000050342727ed44020890bbe664e82727ed440a620047d0138) (.step 158 (.sum 15 9 0x20168004c061c9d513c6014c0a140a1008) (.step 159 (.sum 13 4 0x49e44f900c813) (.step 160 (.sum 44 15 0x49958edd81209d7ed3a00e0275fb500201d5df1f101600000003024496adccb8062c0ceae980acd919d9b1403abbe3e60102c0ceae98180eaef8f8808932b1dbb13e78147a1e01c2c0ceaee00c596ba152800) (.step 161 (.sum 43 14 0x4e4fda8808310023e81426682e7a405000000002093fbd58368a007577c7d00c0347f9be01d10cb8b400080347f9c010188011f400a44a255df028620047c6018c4008fa004188011f4018) (.step 162 (.sum 42 14 0xd1fe6f8038fe2e2229440000000409188011f400ab1f61050001393f6a20100347f9c00823851419814620047d050b10023e30063abbe3e8033b9aca0001c620047d005988011f4018) (.step 163 (.sum 15 9 0x30287288402180c2016a28d00098052814) (.step 164 (.step 165 (.sum 44 13 0x188011f1806163ec20a000188011f414a000000008248944abbe01022512aef8147f7ab06d1480068ff38020188011f4018188011f400a1dcd650001c01a3fcdf00e07577c7d00c) (.step 166 (.sum 45 14 0x241e2f7c0057e539a9f14c0eaef8f880c01a3fcdf00380347f9c004049958edd94a0eaef8fa006188011f18018000000040482727ed4401006fc3c5341407577c7c402844a255df01044a255df016) (.step 167 (.sum 15 9 0x180a529c2020c142002202c606180a714c) (.step 168 (.sum 43 13 0x58fb08280000347f9c0040fef560da53912177ccca8620047c60064485df330142727ed4405112177ccc0c1d5df1f400c4e4fda88021dcd65000070347f9be00700000002024) (.step 169 (.sum 14 5 0x115260a09502022002) (.step 170 (.step 171 (.sum 15 12 0x5026c0538aa0808500c4058c145156e02060290011818) (.step 172 (.sum 43 12 0x4485df332b04e4fda8804310023e80ab00000005034773594000380d1fe6f8038000000081204e4fda881458fb0828000c4008fa0048068ff380100eaef8fa00c) (.step 173 (.sum 45 14 0x419f83004025b994560001878f44a80800000000a090f500b36f00c49958edd9581981589800e497ca7074568496adce2018310023e801624c01aee00512600d770060310023e80100833f05b00e) (.step 174 (.sum 15 11 0x1c569409b014101060290011818a2b840594031828) (.step 175 (.sum 43 12 0x4485df332bc0d1fe6f803988011f4009620047d015c2727ed44020b1f61050000000000281a0000000102409c9fb510280347f9c0081dcd650000e0eaef8fa00c) (.step 176 (.step 177 (.sum 44 14 0x1a3fcdf00e188011f18067f7ab06d160188011f400a188011f4018334173d202822512aef8140068ff3802007577c7d00c4432e2d0002188011f4008310023e81628944abbe01000000000824) (.step 178 (.sum 43 14 0x2242ef9980b1606757700cb9fda6f902912177ccc029fc5c4450b20000000182485788c3c0007577c7cc042cb4178000e4485df331620275fb500412600d75201a242ef9980c04ebf69d00e) (.step 179 (.sum 43 14 0x7577c7c4b12c7d8414000b9fda6f92cc0d1fe6f8039dcd650000e1393f6a20101d5df1f102c3abbe3e206188011f18030eaef8f880a1d5df1f40184e88c7dc590068ff3801000000001024) (.step 180 (.sum 43 13 0x22512aef8140eaef8fa018620047d05a0c4008f8c03163ec20a0003b9aca00038620047d00600d1fe6f8077f7ab06d16600d1fe700402727ed44040c4008fa00500000000824) (.step 181 (.sum 14 5 0x80845a982825a2002) (.step 182 (.sum 15 7 0x1a5b280a2818802ca028cb4416a) (.step 183 (.step 184 (.sum 44 13 0x1dcd650001c7f7ab06d16e188011f400a22512aef81400000000824188011f180607577c7d00c01a3fcdf00e163ec20a0008944abbe0100068ff38020188011f4018188011f4170) (.step 185 (.sum 15 9 0x51706051a5c940a20162010810900cc002) (.step 186 (.sum 45 14 0x4b7328ac00125f29c1d174188011f400b00833f060080f500b36f00c188011f4008125ab7388060c3c7a25404093006bb8030498035dc00a1981589800e126563b765c81067e0b601c00000002824) (.step 187 (.sum 15 11 0x405a8bb20023050c05040428133030a018c057174) (.step 188 (.sum 43 12 0x773594000380d1fe6f803988011f40090eaef8fa00c0000000a0680347f9c008112177cccbc620047d017658fb08280001393f6a205000000008121393f6a2010) (.step 189 (.sum 44 14 0x8865c5a000204e4fda881400000001024310023e800a0347f9be00e310023e30060eaef8fa00c620047d017a6682e7a40281393f6a201000d1fe70020310023e8008310023e80183fbd5836978) (.step 190 (.sum 16 9 0x4013200a1978217a40062016817c28142018) (.step 191 (.step 192 (.sum 44 13 0x188011f180607577c7d00c188011f4180000000008240068ff38020188011f4018163ec20a0008944abbe01001a3fcdf00e188011f400a22512aef8141dcd650001c7f7ab06d17e) (.step 193 (.sum 45 14 0x3abbe3e2030620047c600600d1fe700105f94e6a7c60844a255df010120f17be0020347f9be007126563b766001bf0f14d0501d5df1f100a0000000101207577c7d00308944abbe02c2727ed44010) (.step 194 (.sum 15 9 0x71823050602900110165308606180a0808) (.step 195 (.sum 13 4 0x4c2461900c813) (.step 196 (.step 197 (.sum 44 13 0x68ff3802022512aef814188011f400a163ec20a000188011f180607577c7d00c188011f40180000000082401a3fcdf00e1dcd650001c7f7ab06d1888944abbe010188011f418a) (.step 198 (.sum 15 9 0x518a605080650212814d31900088042016) (.step 199 (.sum 44 14 0x10248865c5a0002310023e801804e4fda8814310023e3006310023e800a310023e8008620047d018e3fbd583698c1393f6a201000d1fe700200347f9be00e0eaef8fa00c6682e7a4028) (.step 200 (.sum 43 14 0x620047d00c09d118fb98c00d1fe70040620047c6018b1f6105000470a28331900eaef8fa018310023e86384e4fda88080c4008fa00a3b9aca0003800000002090620047d00b01a3fcdf00e) (.step 201 (.sum 43 14 0x347f9c010310023e8192310023e8010620047c601bfbd58368c8334173d2028310023e80302727ed440400d1fe6f807188011f400a0000000104910cb8b400091289577c0a07577c7d00c) (.step 202 (.sum 14 9 0x80a4051990206101320589928651006) (.step 203 (.sum 43 12 0xc4008fa0328b1f61050001dcd650000e1393f6a20101d5df1f40180347f9c008188011f4009000000010240000000a0680d1fe6f803912177ccccb04e4fda8814) (.step 204 (.sum 15 9 0x39965029000a8cc1008402cc0298143018) (.step 205 (.sum 13 4 0x8cd204d330806) (.step 206 (.sum 44 15 0x49958edd8122c0ceaee00c596ba152800932b1dbb19a09d7ed3a00e1d5df1f1016000000030243abbe3e60102c0ceae9818496adccb80678147a1e01ccd919d9b19c2c0ceae980a0275fb500200eaef8f8808) (.step 207 (.sum 43 14 0xc4008fa00c22512aef8141393f6a202000000002093fbd58368ce188011f400800d1fe70040620047d00283abbe3e806334173d2028310023e300c068ff37c03988011f40cf4432e2d0002) (.step 208 (.sum 42 14 0x4e4fda88040347f9be00e3f8b888a683b9aca0001c620047d067ac7d84140008e14506605310023e3006620047d006188011f4016000000040900d1fe700203abbe3e803188011f400a) (.step 209 (.sum 15 9 0x51a27340402200128146014805980c3028) (.step 210 (.step 211 (.sum 44 13 0x7577c7d00c0068ff3802001a3fcdf00e22512aef81400000000824188011f41a6188011f400a1dcd650001c188011f1806163ec20a0008944abbe0107f7ab06d1a4188011f4018) (.step 212 (.sum 45 14 0xd1fe6f801c620047c600600d1fe7001007577c7d003044a255df010120f17be0021393f6a20085f94e6a7c6a0000000040480df878a68280eaef8f880c07577c7c4028932b1dbb34c44a255df016) (.step 213 (.sum 15 9 0x8084004a6ab8d43014202c60a0c0c180a) (.step 214 (.sum 43 14 0x10122242ef9980a4e4fda88020fef560da6a80d1fe700102242ef998081b9b8d490502727ed4405310023e30031d5df1f400c4485df330304758a998008347f9be0074485df331ac) (.step 215 (.step 216 (.sum 44 13 0x163ec20a000188011f1806188011f400a188011f40188944abbe010188011f41b01dcd650001c7f7ab06d1ae0068ff3802001a3fcdf00e0000000082407577c7d00c22512aef814) (.step 217 (.sum 15 9 0x1008402d46c34d92814605100090212019) (.step 218 (.sum 16 11 0x39b23018500610084002a1b45013300a281420163028) (.step 219 (.sum 44 15 0xcd919d9b1b62c0ceae980a496adccb8060eaef8f88081d5df1f101678147a1e01c09d7ed3a00e3abbe3e601049958edd812596ba1528002c0ceae98182c0ceaee00c000000030240275fb50020932b1dbb1b4) (.sum 43 14 0xc4008fa004498035dc00a93006bb8031ea0166de0192dcca2b0000833f05b00e660562600380000000a091878f44a80849958edd8140419f830040018e7d646d988011f400b24b56e7100c))))) (.sum 45 14 0x16a787b4c0301553d75300e4ea4926500001553d7600800000000d0485f71525900c3fa0e18e8d72d4f0f69802862ab0fdc3582bf791e80089f4074a1c0334e3f6580071572bad5b0288944abbe016)))))) (.sum 44 14 0x18aac3f71a24485df371a43364676b00c496adcda8143abbe3e20160b7bea1900e439d78730005819d5d300a5819d5d301802defa880201d5df1f100800000003824ab807d9a8065b25fb3c01c))))))))))))))) (.sum 44 15 0x92d5b9a38060b7bea1900e439d78730005819d5d3018496adcda814315587ee1865b25fb3c01c4485df371883364676b00c5819d5d300a3abbe3e2016000000038241d5df1f100802defa8802018aac3f7012)))))) (.sum 44 15 0x1d5df1f10085819d5d301802defa880204485df3717e000000038245b25fb3c01c18aac3f70125819d5d300a439d7873000496adcda81492d5b9a3806315587ee17c0b7bea1900e3abbe3e20163364676b00c))))))))) (.sum 44 14 0x4485df3716e439d78730000000000382418aac3f716c0b7bea1900e5819d5d30183abbe3e2016ab807d9a8063364676b00c5819d5d300a02defa88020496adcda8141d5df1f10085b25fb3c01c)))))))) (.sum 43 14 0x1067e0c010498035dc018496adce2019ea0166de019ea0167100a498035dc00a00000005048cc0ac4c0070419f82d80730f1e895160620047d002c620047d00212dcca2b0000c5561fb95e))))))) (.sum 45 14 0xbee2a4b2018315587ee15202aa7aec01022512aef80596a787b4c014d38fd96001c55caeb56c0a2d4f0f698060fe83863a2a89d4924ca000000000034124fa03a50e0182aa7aea601c2bf791e8008))))))) (.sum 44 14 0x3abbe3e20165b25fb3c01c439d78730005819d5d300a496adcda8141d5df1f10085819d5d301802defa88020000000038243364676b00cab807d9a8064485df371480b7bea1900e18aac3f7146))))))))))))))) (.sum 44 15 0x3abbe3e201602defa88020315587ee12a5819d5d3018439d78730005b25fb3c01c4485df3712c0000000382492d5b9a380618aac3f70121d5df1f10083364676b00c5819d5d300a496adcda8140b7bea1900e)))))) (.sum 43 14 0x1067e0c0100833f05b00e4b7328ac000c4008fa005862ab0fdc903d402ce2014310023e8010cc0ac4c00724c01aee0057a8059b780693006bb80300000000a09125ab73880630f1e895122)))))) (.sum 43 14 0x14127a8059b7806620047d002cc3c7a25446062ab0fdc8b498035dc00a1067e0b601cf500b38805125ab738806188011f4008660562600380833f0600824c01aee00c25b99456000)))))))) (.sum 44 15 0xb7bea1900e3364676b00c3abbe3e201692d5b9a38060000000382402defa8802018aac3f70121d5df1f10085b25fb3c01c5819d5d3018439d7873000315587ee1085819d5d300a496adcda8144485df3710a)))))))))))) (.sum 43 14 0x419f82d80724b56e7100c620047d002c620047d0021878f44a87a000000028244b7328ac001ea0166de01862ab0fdc79498035dc00a0419f8300412600d770061981589800e3d402ce2014)))))))) (.sum 44 15 0x3364676b00c1d5df1f10083abbe3e20165b25fb3c01c0b7bea1900e5819d5d30185819d5d300a439d7873000496adcda8144485df370e6315587ee0e402defa880200000000382492d5b9a380618aac3f7012)))))))))))) (.sum 43 14 0x62ab0fdc677a8059b780661e3d12a1a12600d77002988011f400b188011f400893006bb80300833f060081ea0167100a24b56e7100c0000000504820cfc16c039981589800e25b99456000)))))))) (.sum 43 14 0x3d402cdbc03188011f4008000000050492600d770061878f44a861310023e80160419f83004092d5b9c40324c01aee00525b9945600018aac3f7180cc0ac4c0070419f82d8073d402ce2014)))))))))))) (.sum 43 14 0xc4008fa0043302b13001c620047d002dea0166de01a4c01aee00c25b9945600018aac3f71552600d770028419f82d80724b56e7100c61e3d12a1580000000a091ea0167100a020cfc18020)))))))) (.sum 44 14 0x18aac3f709c02defa88020496adcda8141d5df1f10080b7bea1900e3364676b00c00000003824ab807d9a806439d78730005819d5d300a3abbe3e20164485df3709e5819d5d30185b25fb3c01c))))))))) (.sum 43 14 0xc4008fa0043302b13001c00000005048c3c7a25423bd402cdbc030833f05b00e93006bb8014f500b3880524c01aee00c310023e801618aac3f711892d5b9c40312dcca2b000020cfc18020))))))))) (.sum 45 14 0x11289577c02c0000000682455caeb56c0a34e3f65800727d01d28700cb53c3da601818aac3f703e1fd070c741f96a787b4c0145f71525900c0aa9eba980701553d76008057ef23d00109d4924ca000)))))))))) (.sum 44 15 0xb7bea1900e496adcda814315587ee06a439d78730005b25fb3c01c4485df3706c5819d5d300a02defa8802092d5b9a38065819d5d30183364676b00c18aac3f7012000000038243abbe3e20161d5df1f1008)))))))))))) (.sum 45 14 0x1a71fb2c00385f71525900c0aa9eba98072ae575ab605062ab0fdc0a87f41c31d0560000000341227524932800057ef23d00108944abbe0169f4074a1c032d4f0f6980296a787b4c0300554f5d8020))))))))))) (.sum 43 14 0x1981589800e24b56e7100cf500b36f00d26563b760501067e0c010188011f40081067e0b601cc5561fb8040000000141200639f5903e93006bb8030c4008fa005a4c01aee02125b99456000)) (.sum 43 14 0x419f82d807310023e801600000005049ea0166de0192dcca2b01400639f5903e310023e80100833f0600824cac76ec0a498035dc0186605626003892d5b9c40324c01aee005315587ee010))) (.sum 45 14 0x2aa7aea601c2bf791e800855caeb56c0a2752493280016a787b4c0145f71525900c44a255df00b2d4f0f698060fe83863a07c0000000682402aa7aec0104fa03a50e01862ab0fdc078d38fd96001c)))))))) (.sum 44 15 0x382418aac3f701292d5b9a38063364676b00c5819d5d30183abbe3e20160b7bea1900e1d5df1f1008496adcda8145819d5d300a02defa880205b25fb3c01c315587ee02e4485df37030439d7873000))))) (.sum 46 14 0xc4008f8c0018dfac4dd80023abbe3e200282799c7f40160aca275d007926563b7601a3abbe3e80031393f6a200100d1fe6f8003804f338fe8223abbe3e2006000000010024020b2b806081080e1ef8800))))) (.step 23 (.step 11 (.sum 43 13 0x13afda80202c0ceaee018620047d006951e1a15000188011f401c113031a000428ef5804078275fb4e807188011f401809e671fd02c000000060924c01aea4031d5df1f3010) (.step 11 (.sum 43 13 0x188011f401c09e671fd028620047d006a4c01aea40304ebf69d00e113031a00044f338fe807809d7ed40101606757700c00000003048a8f0d0a8000c4008fa00c1d5df1f3016) (.step 11 (.sum 45 15 0x2c5e22c300ba0879864100c0000000382405bdf50c807001b49b60010d0309c2802c9c24751e01868c00db840a27091d478070890bbe6e0203364676b00c1a0613850043e404209c078b1788b0c02602defa88020) (.sum 46 14 0xaca275d0078082cae0182049958edd8068000000100243abbe3e80030dfac4dd8002c4008f8c0019393f6a200100d1fe6f80038eaef8f88018013cce3fa088eaef8f8801c420387be20002799c7f4016)))) (.step 11 (.sum 43 13 0x498035d48061477ac0203c13afda74038c4008fa00d1d5df1f3010113031a000404ebf6a00800000000c1204f338fe8162c0ceaee018620047d0070c4008fa00c2a3c342a000) (.step 11 (.sum 42 13 0xeaef8f88182799c7f40b80dee61e0043abbe3e2071393f6a20160347f9c00804f338fe8123abbe3e8031ead7139800b033ab92018347f9be00e00000004090eaef8f881a) (.step 11 (.step 24 (.sum 43 14 0x24c01aee00e315587ee0106605626000926563b760501067e0c01000000002824b1788b0c00020cfc16c03925ab738806498035dc018620047d002c018e7d640c0c4008fa0047a8059b7806) (.sum 44 15 0x4485df370309ec373af00092d5b9a38065b25fb3c0041d5df1f10080b7bea1900e5819d5d30183364676b00c18aac3f70123abbe3e20165819d5d301c0000000382402defa88020496adcda814315587ee02e)) (.sum 46 14 0x3abbe3e20060eaef8f8801c013cce3fa088eaef8fa000c0aca275d007926563b7601a09e671fd0059393f6a20010420387be200310023e300060d1fe6f800380000001002437eb13760008082cae01820))))))
  h (by decide +kernel)
end G75E15z03
def edgeNew75_14_0:EdgeRate70:=⟨112382796,737218620,-849601416,-505722582,1075959872,-1699202832,337148388,1586820036,252861291,56191398⟩
theorem z6z {h:ℤ} (hh:h=256): edgeNew75_14_0.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,ab,aw,ak,aD,aK,av⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_14_0,if_neg hg]
  clear * - t0 t2 t4 t5 t6 t7 t9 a7 t11 t12 t13 t14 t15 a8 ab ak aD aK av
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,ab,aw,ak,aD,aK,av,aQ,a9,ai,aY,t27,aZ⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_14_0,if_pos hg]
  clear * - t0 t2 t3 t6 t9 a7 t11 t13 a9
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,ab,aw,ak,aD,aK,av,aQ,a9,ai,aY,t27,aZ,t29,a_⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_14_0,if_pos hg]
  clear * - t0 t2 t3 t5 t7 t8 t9 a7 t13 t14 t15 a8 ab a9 ai t27 aZ a_
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,ab,aw,ak,aD,aK,av,aQ,a9,ai,aY,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_14_0,if_pos hg]
  by_contra! bad
  have aX:0<=i:=by clear * - t0;omega
  have aV:0<=v:=by clear * - t1;omega
  have aO:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aS:0<=e:=by clear * - t3;omega
  have aW:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - t7;omega
  have aP:0<=a:=by clear * - t8;omega
  have aU:0<=c:=by clear * - t9;omega
  have aT:0<=x:=by clear * - a7;omega
  have aN:0<=256+D:=by clear * - t11;omega
  have aR:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have aF:0<=(-1024)+g:=by clear * - t13;omega
  have aG:0<=e+(-v):=by clear * - t14;omega
  have ap:(0<=(-2048)+g\/0<=1024+(-g)):=by clear * - t15;omega
  have aH:(0<=(-2048)+g\/(0<=D\/(0<=1280+(-k)+r+(-w)\/0<=(-2304)+k+(-r)+w))):=by clear * - aw;omega
  have aq:(0<=(-2048)+g\/(0<=D\/(0<=256+(-k)+r+(-w)\/0<=(-1280)+k+(-r)+w))):=by clear * - aQ;omega
  have aM:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - a9;omega
  have aC:0<=i+(2)*r+(-4)*v+(-w):=by clear * - ai;omega
  have aI:0<=(-1)+(-337148388)*D+(-252861291)*c+(-737218620)*e+(505722582)*g+(-1075959872)*i+(-112382796)*k+(-737218620)*r+(1699202832)*v+(-56191398)*x:=by clear * - bad;omega
  have al:(0<=664+(-k)\/0<=(-665)+k):=by omega
  have aJ:(0<=(-a)\/0<=(-1)+a):=by omega
  have ao:(0<=716+(-r)\/0<=(-717)+r):=by omega
  have aB:(0<=358+(-((r-e)/2))\/0<=(-359)+((r-e)/2)):=by omega
  have aA:(0<=(-v)\/0<=(-1)+v):=by omega
  have aL:(0<=1+(-e)\/0<=(-2)+e):=by omega
  have aj:(0<=1330+(-w)\/0<=(-1331)+w):=by omega
  have am:(0<=1331+(-w)\/0<=(-1332)+w):=by omega
  exact G75E14z03.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf a) (.leaf c))) (.branch 4 (.leaf e) (.branch 5 (.leaf g) (.leaf ((r-e)/2))))) (.branch 9 (.branch 7 (.leaf i) (.branch 8 (.leaf k) (.leaf r))) (.branch 10 (.leaf v) (.branch 11 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aX,⟨aV,aO⟩⟩,⟨aS,⟨aW,aP⟩⟩⟩,⟨⟨aU,⟨aT,aN⟩⟩,⟨⟨aR,aF⟩,⟨aG,ap⟩⟩⟩⟩,⟨⟨⟨aH,⟨aq,aM⟩⟩,⟨aC,⟨aI,al⟩⟩⟩,⟨⟨aJ,⟨ao,aB⟩⟩,⟨⟨aA,aL⟩,⟨aj,am⟩⟩⟩⟩⟩
def edgeNew75_14_1:EdgeRate70:=⟨0,823237217,-823237212,-494228106,847932684,-1000000000,329485405,1000000001,247114054,55219813⟩
theorem z6A {h:ℤ} (hh:h=256): edgeNew75_14_1.Good72 13804954 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aT,aR,aO,aU,aW,aQ⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_14_1,if_neg hg]
  by_contra! bad
  have aJ:0<=i:=by clear * - t0;omega
  have aG:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aw:0<=1+(-e):=by clear * - t4;omega
  have aC:0<=r:=by clear * - t5;omega
  have aI:0<=i+k:=by clear * - t6;omega
  have aA:0<=c:=by clear * - t9;omega
  have aF:0<=x:=by clear * - aH;omega
  have aD:0<=256+D:=by clear * - t11;omega
  have av:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have aB:(0<=g/\0<=(-g)):=by clear * - t13;omega
  have ak:0<=i+r+(-w):=by clear * - t14;omega
  have al:(0<=w\/0<=k+w):=by clear * - t15;omega
  have a9:(0<=(-v)\/(0<=(-2)+r/\0<=(-w))):=by clear * - aK;omega
  have am:(0<=(-2)+r\/(0<=(-r)\/(0<=(-2)+w\/0<=(-w)))):=by clear * - aO;omega
  have ab:(0<=D\/(0<=(-256)+(-k)+r+(-w)\/(0<=(-768)+k+(-r)+w\/0<=(-1024)+x))):=by clear * - aU;omega
  have aq:(0<=D\/(0<=(-256)+(-k)+r+(-w)\/0<=(-256)+k+(-r)+w)):=by clear * - aQ;omega
  have aj:0<=fund:=by clear * - pos;omega
  have ao:0<=34+fund+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have a7:0<=(-1)+(-329485405)*D+(-247114054)*c+(-13804954)*fund+(823237212)*e+(494228106)*g+(-847932684)*i+(-823237217)*r+(1000000000)*v+(-55219813)*x:=by clear * - bad;omega
  have ap:(0<=(-e)\/0<=(-1)+e):=by omega
  have a8:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have ai:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by omega
  exact G75E14z10.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf c) (.leaf fund))) (.branch 4 (.leaf e) (.branch 5 (.leaf g) (.leaf ((r-e)/2))))) (.branch 9 (.branch 7 (.leaf i) (.branch 8 (.leaf k) (.leaf r))) (.branch 10 (.leaf v) (.branch 11 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aJ,aG⟩,⟨aw,⟨aC,aI⟩⟩⟩,⟨⟨aA,⟨aF,aD⟩⟩,⟨av,⟨aB,ak⟩⟩⟩⟩,⟨⟨⟨al,a9⟩,⟨am,⟨ab,aq⟩⟩⟩,⟨⟨aj,⟨ao,a7⟩⟩,⟨ap,⟨a8,ai⟩⟩⟩⟩⟩
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aT,aR,aO,aU,aW,aQ,aY,aL,aM,aX,t27,aZ⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_14_1,if_pos hg]
  clear * - t0 t2 t3 t9 aH t11 t13 aL pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aT,aR,aO,aU,aW,aQ,aY,aL,aM,aX,t27,aZ,t29,a_⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_14_1,if_pos hg]
  clear * - t0 t2 t3 t5 t7 t8 t9 aH t13 t14 t15 aK aT aL aM t27 a_ pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aT,aR,aO,aU,aW,aQ,aY,aL,aM,aX,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_14_1,if_pos hg]
  by_contra! bad
  have aJ:0<=i:=by clear * - t0;omega
  have aG:0<=v:=by clear * - t1;omega
  have aw:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aC:0<=e:=by clear * - t3;omega
  have aI:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - t7;omega
  have aA:0<=a:=by clear * - t8;omega
  have aF:0<=c:=by clear * - t9;omega
  have aD:0<=x:=by clear * - aH;omega
  have av:0<=256+D:=by clear * - t11;omega
  have aB:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have ak:0<=(-1024)+g:=by clear * - t13;omega
  have al:0<=e+(-v):=by clear * - t14;omega
  have a9:0<=1024+c+(-g):=by clear * - aK;omega
  have am:(0<=(-2048)+g\/(0<=D\/(0<=1280+(-k)+r+(-w)\/0<=(-2304)+k+(-r)+w))):=by clear * - aR;omega
  have ab:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - aL;omega
  have aq:0<=i+(2)*r+(-4)*v+(-w):=by clear * - aM;omega
  have aj:0<=fund:=by clear * - pos;omega
  have ao:0<=34+fund+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have a7:0<=(-1)+(-329485405)*D+(-247114054)*c+(-13804954)*fund+(-176762789)*e+(494228106)*g+(-847932684)*i+(-823237217)*r+(1000000000)*v+(-55219813)*x:=by clear * - bad;omega
  have ap:(0<=665+(-k)\/0<=(-666)+k):=by omega
  have a8:(0<=(-i)\/0<=(-1)+i):=by omega
  have ai:(0<=358+(-((r-e)/2))\/0<=(-359)+((r-e)/2)):=by omega
  have aS:(0<=1+(-e)\/0<=(-2)+e):=by omega
  have aV:(0<=(-v)\/0<=(-1)+v):=by omega
  have aN:(0<=717+(-r)\/0<=(-718)+r):=by omega
  have aP:(0<=1330+(-w)\/0<=(-1331)+w):=by omega
  exact G75E14z13.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf a) (.leaf c))) (.branch 4 (.leaf fund) (.branch 5 (.leaf e) (.leaf g)))) (.branch 9 (.branch 7 (.leaf ((r-e)/2)) (.branch 8 (.leaf i) (.leaf k))) (.branch 11 (.branch 10 (.leaf r) (.leaf v)) (.branch 12 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aJ,⟨aG,aw⟩⟩,⟨aC,⟨aI,aA⟩⟩⟩,⟨⟨aF,⟨aD,av⟩⟩,⟨⟨aB,ak⟩,⟨al,a9⟩⟩⟩⟩,⟨⟨⟨am,⟨ab,aq⟩⟩,⟨aj,⟨ao,a7⟩⟩⟩,⟨⟨ap,⟨a8,ai⟩⟩,⟨⟨aS,aV⟩,⟨aN,aP⟩⟩⟩⟩⟩
def edgeNew75_14_2:EdgeRate70:=⟨4872348,31962060,-36834408,-21925566,47495000,-73668816,14617044,68796468,10962783,2436174⟩
theorem z6B {h:ℤ} (hh:h=256): edgeNew75_14_2.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,ab,aw,ak,aD,aK,av⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_14_2,if_neg hg]
  clear * - t0 t2 t4 t5 t6 t7 t9 a7 t11 t12 t13 t14 t15 a8 ab ak aD aK av
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,ab,aw,ak,aD,aK,av,aR,a9,ai,aO,t27,aZ⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_14_2,if_pos hg]
  clear * - t0 t2 t3 t6 t9 a7 t11 t13 a9
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,ab,aw,ak,aD,aK,av,aR,a9,ai,aO,t27,aZ,t29,a_⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_14_2,if_pos hg]
  clear * - t0 t2 t5 t7 t8 t9 a7 t13 t14 t15 a8 ab a9 ai aO t27 a_
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,a7,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,a8,ab,aw,ak,aD,aK,av,aR,a9,ai,aO,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_14_2,if_pos hg]
  by_contra! bad
  have aY:0<=i:=by clear * - t0;omega
  have aW:0<=v:=by clear * - t1;omega
  have aP:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aT:0<=e:=by clear * - t3;omega
  have aX:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - t7;omega
  have aQ:0<=a:=by clear * - t8;omega
  have aV:0<=c:=by clear * - t9;omega
  have aU:0<=x:=by clear * - a7;omega
  have aN:0<=256+D:=by clear * - t11;omega
  have aS:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have aF:0<=(-1024)+g:=by clear * - t13;omega
  have aG:0<=e+(-v):=by clear * - t14;omega
  have ap:(0<=(-2048)+g\/0<=1024+(-g)):=by clear * - t15;omega
  have aH:(0<=(-2048)+g\/(0<=D\/(0<=1280+(-k)+r+(-w)\/0<=(-2304)+k+(-r)+w))):=by clear * - aw;omega
  have aq:(0<=(-2048)+g\/(0<=D\/(0<=256+(-k)+r+(-w)\/0<=(-1280)+k+(-r)+w))):=by clear * - aR;omega
  have aM:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - a9;omega
  have aC:0<=i+(2)*r+(-4)*v+(-w):=by clear * - ai;omega
  have aI:0<=(-1)+(-14617044)*D+(-10962783)*c+(-31962060)*e+(21925566)*g+(-47495000)*i+(-4872348)*k+(-31962060)*r+(73668816)*v+(-2436174)*x:=by clear * - bad;omega
  have al:(0<=664+(-k)\/0<=(-665)+k):=by omega
  have aJ:(0<=716+(-r)\/0<=(-717)+r):=by omega
  have ao:(0<=358+(-((r-e)/2))\/0<=(-359)+((r-e)/2)):=by omega
  have aB:(0<=(-a)\/0<=(-1)+a):=by omega
  have aA:(0<=(-v)\/0<=(-1)+v):=by omega
  have aL:(0<=1+(-e)\/0<=(-2)+e):=by omega
  have aj:(0<=1330+(-w)\/0<=(-1331)+w):=by omega
  have am:(0<=2+(-a)\/0<=(-3)+a):=by omega
  exact G75E14z23.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf a) (.leaf c))) (.branch 4 (.leaf e) (.branch 5 (.leaf g) (.leaf ((r-e)/2))))) (.branch 9 (.branch 7 (.leaf i) (.branch 8 (.leaf k) (.leaf r))) (.branch 10 (.leaf v) (.branch 11 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aY,⟨aW,aP⟩⟩,⟨aT,⟨aX,aQ⟩⟩⟩,⟨⟨aV,⟨aU,aN⟩⟩,⟨⟨aS,aF⟩,⟨aG,ap⟩⟩⟩⟩,⟨⟨⟨aH,⟨aq,aM⟩⟩,⟨aC,⟨aI,al⟩⟩⟩,⟨⟨aJ,⟨ao,aB⟩⟩,⟨⟨aA,aL⟩,⟨aj,am⟩⟩⟩⟩⟩
theorem kCe {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=1024/\2048<=y/\y<=2048/\1*m<=1+0*y)) :
 961984212*db+849601416*dp<=112382796*(x 10/2)+737218620*x_C x-849601416*xKB x-505722582*x_B x+1075959872*(x 4+x 5)-1699202832*x 6-86309987328*(1)+1586820036*(1)+252861291*((x 18-x 19)/2+xKB x/4)+56191398*((6*(x 18-x 19)+xKB x)/8)/\
 823237217*db+823237217*dp<=823237217*x_C x-823237212*xKB x-494228106*x_B x+847932684*(x 4+x 5)-1000000000*x 6-84348263680*(1)+1000000001*(1)+247114054*((x 18-x 19)/2+xKB x/4)+55219813*((6*(x 18-x 19)+xKB x)/8)+13804954*fund/\
 41706756*db+36834408*dp<=4872348*(x 10/2)+31962060*x_C x-36834408*xKB x-21925566*x_B x+47495000*(x 4+x 5)-73668816*x 6-3741963264*(1)+68796468*(1)+10962783*((x 18-x 19)/2+xKB x/4)+2436174*((6*(x 18-x 19)+xKB x)/8):=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 refine ⟨?_,?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 edgeNew75_14_0 0 (z6z (by omega))
  simp only[EdgeRate70.due,edgeNew75_14_0] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  push_cast at cap ds
  linear_combination cap+(56191398)*acct.ik+(737218620)*acct.ir - (849601416)*acct.ie - (505722582)*acct.ig+(1075959872)*acct.ii - (1699202832)*acct.iv+(337148388)*ds+(1586820036)*fee+(252861291/4)*acct.ic+(28095699/4)*bcap
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 edgeNew75_14_1 13804954 (z6A (by omega))
  simp only[EdgeRate70.due,edgeNew75_14_1] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  push_cast at cap ds
  linear_combination cap+(823237217)*acct.ir - (823237212)*acct.ie - (494228106)*acct.ig+(847932684)*acct.ii - (1000000000)*acct.iv+(329485405)*ds+(1000000001)*fee+(123557027/2)*acct.ic+(55219813/8)*bcap+(13804954)*refund
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 edgeNew75_14_2 0 (z6B (by omega))
  simp only[EdgeRate70.due,edgeNew75_14_2] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  push_cast at cap ds
  linear_combination cap+(2436174)*acct.ik+(31962060)*acct.ir - (36834408)*acct.ie - (21925566)*acct.ig+(47495000)*acct.ii - (73668816)*acct.iv+(14617044)*ds+(68796468)*fee+(10962783/4)*acct.ic+(1218087/4)*bcap
def edgeNew75_2_0:EdgeRate70:=⟨0,884020327,-884020322,-520940547,826471080,-1000000000,347293699,0,260470275,70337965⟩
theorem z6G {h:ℤ} (hh:h=8): edgeNew75_2_0.Good72 17584492 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aJ,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aU,aS,aP,aX,a_,aR⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_2_0,if_neg hg]
  by_contra! bad
  have aI:0<=i:=by clear * - t0;omega
  have aG:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aw:0<=1+(-e):=by clear * - t4;omega
  have aC:0<=r:=by clear * - t5;omega
  have aH:0<=i+k:=by clear * - t6;omega
  have aA:0<=c:=by clear * - t9;omega
  have aF:0<=x:=by clear * - aJ;omega
  have aD:0<=8+D:=by clear * - t11;omega
  have av:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have aB:(0<=g/\0<=(-g)):=by clear * - t13;omega
  have ak:0<=i+r+(-w):=by clear * - t14;omega
  have al:(0<=w\/0<=k+w):=by clear * - t15;omega
  have a9:(0<=(-v)\/(0<=(-2)+r/\0<=(-w))):=by clear * - aK;omega
  have am:(0<=(-2)+r\/(0<=(-r)\/(0<=(-2)+w\/0<=(-w)))):=by clear * - aP;omega
  have ab:(0<=D\/(0<=(-8)+(-k)+r+(-w)\/(0<=(-24)+k+(-r)+w\/0<=(-32)+x))):=by clear * - aX;omega
  have aq:(0<=D\/(0<=(-8)+(-k)+r+(-w)\/0<=(-8)+k+(-r)+w)):=by clear * - aR;omega
  have aj:0<=fund:=by clear * - pos;omega
  have ao:0<=34+fund+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have a7:0<=(-1)+(-347293699)*D+(-260470275)*c+(-17584492)*fund+(884020322)*e+(520940547)*g+(-826471080)*i+(-884020327)*r+(1000000000)*v+(-70337965)*x:=by clear * - bad;omega
  have ap:(0<=(-e)\/0<=(-1)+e):=by omega
  have a8:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have ai:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by omega
  exact G75E2z00.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf c) (.leaf fund))) (.branch 4 (.leaf e) (.branch 5 (.leaf g) (.leaf ((r-e)/2))))) (.branch 9 (.branch 7 (.leaf i) (.branch 8 (.leaf k) (.leaf r))) (.branch 10 (.leaf v) (.branch 11 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aI,aG⟩,⟨aw,⟨aC,aH⟩⟩⟩,⟨⟨aA,⟨aF,aD⟩⟩,⟨av,⟨aB,ak⟩⟩⟩⟩,⟨⟨⟨al,a9⟩,⟨am,⟨ab,aq⟩⟩⟩,⟨⟨aj,⟨ao,a7⟩⟩,⟨ap,⟨a8,ai⟩⟩⟩⟩⟩
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aJ,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aU,aS,aP,aX,a_,aR,b7,aL,aM,aZ,t27,b9⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_2_0,if_pos hg]
  clear * - t0 t2 t4 t9 aJ t11 t13 aL pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aJ,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aU,aS,aP,aX,a_,aR,b7,aL,aM,aZ,t27,b9,t29,ba⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_2_0,if_pos hg]
  by_contra! bad
  have aI:0<=i:=by clear * - t0;omega
  have aG:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aw:0<=1+(-e):=by clear * - t4;omega
  have aC:0<=r:=by clear * - t5;omega
  have aH:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - t7;omega
  have aA:0<=a:=by clear * - t8;omega
  have aF:0<=x:=by clear * - aJ;omega
  have aD:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have av:0<=(-32)+g:=by clear * - t13;omega
  have aB:0<=e+(-v):=by clear * - t14;omega
  have ak:0<=32+c+(-g):=by clear * - aK;omega
  have al:(0<=(-96)+g\/(0<=32+(-g)\/0<=c+(-g))):=by clear * - aU;omega
  have a9:(0<=k+(-r)+w/\0<=(-k)+r+(-w)):=by clear * - aL;omega
  have am:0<=D+(-g)+i+r:=by clear * - aM;omega
  have ab:(0<=D+(-g)\/0<=(-8)+i+r):=by clear * - aZ;omega
  have aq:(0<=(-v)\/0<=(-2)+r):=by clear * - t27;omega
  have aj:(0<=(-64)+g\/(0<=(-48)+D\/(0<=24+(-a)+(-2)*g+r+w\/0<=48+(-2)*g+i+r))):=by clear * - ba;omega
  have ao:0<=fund:=by clear * - pos;omega
  have a7:0<=(-1)+(-347293699)*D+(-260470275)*c+(-17584492)*fund+(884020322)*e+(520940547)*g+(-826471080)*i+(-884020327)*r+(1000000000)*v+(-70337965)*x:=by clear * - bad;omega
  have ap:(0<=(-e)\/0<=(-1)+e):=by omega
  have a8:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have ai:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by omega
  exact G75E2z02.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf a) (.leaf c))) (.branch 4 (.leaf fund) (.branch 5 (.leaf e) (.leaf g)))) (.branch 9 (.branch 7 (.leaf ((r-e)/2)) (.branch 8 (.leaf i) (.leaf k))) (.branch 11 (.branch 10 (.leaf r) (.leaf v)) (.branch 12 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aI,aG⟩,⟨aw,⟨aC,aH⟩⟩⟩,⟨⟨aA,⟨aF,aD⟩⟩,⟨av,⟨aB,ak⟩⟩⟩⟩,⟨⟨⟨al,a9⟩,⟨am,⟨ab,aq⟩⟩⟩,⟨⟨aj,⟨ao,a7⟩⟩,⟨ap,⟨a8,ai⟩⟩⟩⟩⟩
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aJ,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aU,aS,aP,aX,a_,aR,b7,aL,aM,aZ,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_2_0,if_pos hg]
  by_contra! bad
  have aI:0<=i:=by clear * - t0;omega
  have aG:0<=v:=by clear * - t1;omega
  have aw:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aC:0<=1+(-e):=by clear * - t4;omega
  have aH:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - t7;omega
  have aA:0<=a:=by clear * - t8;omega
  have aF:0<=c:=by clear * - t9;omega
  have aD:0<=x:=by clear * - aJ;omega
  have av:0<=8+D:=by clear * - t11;omega
  have aB:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have ak:0<=(-32)+g:=by clear * - t13;omega
  have al:0<=32+c+(-g):=by clear * - aK;omega
  have a9:(0<=(-64)+g\/(0<=D\/(0<=40+(-k)+r+(-w)\/0<=(-72)+k+(-r)+w))):=by clear * - aS;omega
  have am:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - aL;omega
  have ab:0<=i+(2)*r+(-4)*v+(-w):=by clear * - aM;omega
  have aq:0<=fund:=by clear * - pos;omega
  have aj:0<=34+fund+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have ao:0<=(-1)+(-347293699)*D+(-260470275)*c+(-17584492)*fund+(884020322)*e+(520940547)*g+(-826471080)*i+(-884020327)*r+(1000000000)*v+(-70337965)*x:=by clear * - bad;omega
  have a7:(0<=11+(-((r-e)/2))\/0<=(-12)+((r-e)/2)):=by omega
  have ap:(0<=20+(-k)\/0<=(-21)+k):=by omega
  have a8:(0<=(-i)\/0<=(-1)+i):=by omega
  have ai:(0<=22+(-r)\/0<=(-23)+r):=by omega
  have aT:(0<=(-e)\/0<=(-1)+e):=by omega
  have aY:(0<=(-8)+(-D)\/0<=7+D):=by omega
  have aN:(0<=10+(-((r-e)/2))\/0<=(-11)+((r-e)/2)):=by omega
  have aQ:(0<=(-v)\/0<=(-1)+v):=by omega
  have aW:(0<=41+(-w)\/0<=(-42)+w):=by omega
  have aV:(0<=(-a)\/0<=(-1)+a):=by omega
  have aO:(0<=(-c)\/0<=(-1)+c):=by omega
  exact G75E2z03.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf a) (.leaf c))) (.branch 4 (.leaf fund) (.branch 5 (.leaf e) (.leaf g)))) (.branch 9 (.branch 7 (.leaf ((r-e)/2)) (.branch 8 (.leaf i) (.leaf k))) (.branch 11 (.branch 10 (.leaf r) (.leaf v)) (.branch 12 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aI,⟨aG,aw⟩⟩,⟨⟨aC,aH⟩,⟨aA,aF⟩⟩⟩,⟨⟨aD,⟨av,aB⟩⟩,⟨⟨ak,al⟩,⟨a9,am⟩⟩⟩⟩,⟨⟨⟨ab,⟨aq,aj⟩⟩,⟨⟨ao,a7⟩,⟨ap,a8⟩⟩⟩,⟨⟨⟨ai,aT⟩,⟨aY,aN⟩⟩,⟨⟨aQ,aW⟩,⟨aV,aO⟩⟩⟩⟩⟩
theorem kCj {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=32/\18624<=y)) :
 884020327*db+884020327*dp<=884020327*x_C x-884020322*xKB x-520940547*x_B x+826471080*(x 4+x 5)-1000000000*x 6-2778349592*(1)+260470275*((x 18-x 19)/2+xKB x/4)+70337965*((6*(x 18-x 19)+xKB x)/8)+17584492*fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 edgeNew75_2_0 17584492 (z6G (by omega))
  simp only[EdgeRate70.due,edgeNew75_2_0] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  push_cast at cap ds
  linear_combination cap+(884020327)*acct.ir - (884020322)*acct.ie - (520940547)*acct.ig+(826471080)*acct.ii - (1000000000)*acct.iv+(347293699)*ds+(260470275/4)*acct.ic+(70337965/8)*bcap+(17584492)*refund
def edgeNew75_4_0:EdgeRate70:=⟨0,21488899000800,-21488899000800,-0xc0a5fd07f3a,19359915601600,-26142401208000,8825797803900,42977798001600,6619348352925,1613860169856⟩
theorem z6H {h:ℤ} (hh:h=16): edgeNew75_4_0.Good72 403465042464 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aR,aP,aN,aS,aU,aO⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_4_0,if_neg hg]
  by_contra! bad
  have aJ:0<=i:=by clear * - t0;omega
  have aG:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aw:0<=1+(-e):=by clear * - t4;omega
  have aC:0<=r:=by clear * - t5;omega
  have aI:0<=i+k:=by clear * - t6;omega
  have aA:0<=c:=by clear * - t9;omega
  have aF:0<=x:=by clear * - aH;omega
  have aD:0<=16+D:=by clear * - t11;omega
  have av:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have aB:(0<=g/\0<=(-g)):=by clear * - t13;omega
  have ak:0<=i+r+(-w):=by clear * - t14;omega
  have al:(0<=w\/0<=k+w):=by clear * - t15;omega
  have a9:(0<=(-v)\/(0<=(-2)+r/\0<=(-w))):=by clear * - aK;omega
  have am:(0<=(-2)+r\/(0<=(-r)\/(0<=(-2)+w\/0<=(-w)))):=by clear * - aN;omega
  have ab:(0<=D\/(0<=(-16)+(-k)+r+(-w)\/(0<=(-48)+k+(-r)+w\/0<=(-64)+x))):=by clear * - aS;omega
  have aq:(0<=D\/(0<=(-16)+(-k)+r+(-w)\/0<=(-16)+k+(-r)+w)):=by clear * - aO;omega
  have aj:0<=fund:=by clear * - pos;omega
  have ao:0<=34+fund+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have a7:0<=(-1)+(-8825797803900)*D+(-6619348352925)*c+(-403465042464)*fund+(21488899000800)*e+(0xc0a5fd07f3a)*g+(-19359915601600)*i+(-21488899000800)*r+(26142401208000)*v+(-1613860169856)*x:=by clear * - bad;omega
  have ap:(0<=(-e)\/0<=(-1)+e):=by omega
  have a8:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have ai:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by omega
  exact G75E4z00.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf c) (.leaf fund))) (.branch 4 (.leaf e) (.branch 5 (.leaf g) (.leaf ((r-e)/2))))) (.branch 9 (.branch 7 (.leaf i) (.branch 8 (.leaf k) (.leaf r))) (.branch 10 (.leaf v) (.branch 11 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aJ,aG⟩,⟨aw,⟨aC,aI⟩⟩⟩,⟨⟨aA,⟨aF,aD⟩⟩,⟨av,⟨aB,ak⟩⟩⟩⟩,⟨⟨⟨al,a9⟩,⟨am,⟨ab,aq⟩⟩⟩,⟨⟨aj,⟨ao,a7⟩⟩,⟨ap,⟨a8,ai⟩⟩⟩⟩⟩
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aR,aP,aN,aS,aU,aO,aW,aL,aM,aV,t27,aX⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_4_0,if_pos hg]
  clear * - t0 t2 t3 t9 aH t11 t13 aL pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aR,aP,aN,aS,aU,aO,aW,aL,aM,aV,t27,aX,t29,aY⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_4_0,if_pos hg]
  clear * - t0 t1 t2 t3 t5 t7 t8 t9 aH t13 t14 t15 aK aR aL aM t27 aY pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aR,aP,aN,aS,aU,aO,aW,aL,aM,aV,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_4_0,if_pos hg]
  by_contra! bad
  have aJ:0<=i:=by clear * - t0;omega
  have aG:0<=v:=by clear * - t1;omega
  have aw:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aC:0<=1+(-e):=by clear * - t4;omega
  have aI:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - t7;omega
  have aA:0<=a:=by clear * - t8;omega
  have aF:0<=x:=by clear * - aH;omega
  have aD:0<=16+D:=by clear * - t11;omega
  have av:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have aB:0<=(-64)+g:=by clear * - t13;omega
  have ak:0<=e+(-v):=by clear * - t14;omega
  have al:(0<=(-128)+g\/0<=64+(-g)):=by clear * - t15;omega
  have a9:0<=64+c+(-g):=by clear * - aK;omega
  have am:(0<=(-128)+g\/(0<=D\/(0<=80+(-k)+r+(-w)\/0<=(-144)+k+(-r)+w))):=by clear * - aP;omega
  have ab:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - aL;omega
  have aq:0<=i+(2)*r+(-4)*v+(-w):=by clear * - aM;omega
  have aj:0<=fund:=by clear * - pos;omega
  have ao:0<=34+fund+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have a7:0<=(-1)+(-8825797803900)*D+(-6619348352925)*c+(-403465042464)*fund+(-21488899000800)*e+(0xc0a5fd07f3a)*g+(-19359915601600)*i+(-21488899000800)*r+(26142401208000)*v+(-1613860169856)*x:=by clear * - bad;omega
  have ap:(0<=22+(-((r-e)/2))\/0<=(-23)+((r-e)/2)):=by omega
  have a8:(0<=41+(-k)\/0<=(-42)+k):=by omega
  have ai:(0<=(-i)\/0<=(-1)+i):=by omega
  have aQ:(0<=(-e)\/0<=(-1)+e):=by omega
  have aT:(0<=(-v)\/0<=(-1)+v):=by omega
  exact G75E4z03.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf a) (.leaf c))) (.branch 4 (.leaf fund) (.branch 5 (.leaf e) (.leaf g)))) (.branch 9 (.branch 7 (.leaf ((r-e)/2)) (.branch 8 (.leaf i) (.leaf k))) (.branch 11 (.branch 10 (.leaf r) (.leaf v)) (.branch 12 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aJ,⟨aG,aw⟩⟩,⟨aC,⟨aI,aA⟩⟩⟩,⟨⟨aF,⟨aD,av⟩⟩,⟨aB,⟨ak,al⟩⟩⟩⟩,⟨⟨⟨a9,⟨am,ab⟩⟩,⟨aq,⟨aj,ao⟩⟩⟩,⟨⟨a7,⟨ap,a8⟩⟩,⟨ai,⟨aQ,aT⟩⟩⟩⟩⟩
theorem kCk {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64/\2560<=y/\y<=9344/\20*m<=0+11*y)) :
 21488899000800*db+21488899000800*dp<=21488899000800*x_C x-21488899000800*xKB x-0xc0a5fd07f3a*x_B x+19359915601600*(x 4+x 5)-26142401208000*x 6-0x806ea8aff7c0*(1)+42977798001600*(11*xKB x/20)+6619348352925*((x 18-x 19)/2+xKB x/4)+1613860169856*((6*(x 18-x 19)+xKB x)/8)+403465042464*fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 edgeNew75_4_0 403465042464 (z6H (by omega))
  simp only[EdgeRate70.due,edgeNew75_4_0] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cap ds
  linear_combination cap+(21488899000800)*acct.ir - (21488899000800)*acct.ie - (0xc0a5fd07f3a)*acct.ig+(19359915601600)*acct.ii - (26142401208000)*acct.iv+(8825797803900)*ds+(2148889900080)*fee+(23637788900880)*yd+(6619348352925/4)*acct.ic+(201732521232)*bcap+(403465042464)*refund
def edgeNew75_5_0:EdgeRate70:=⟨0,21488899000800,-21488899000800,-0xc0a5fd07f3a,19359915601600,-26142401208000,8825797803900,42977798001600,6619348352925,1613860169856⟩
theorem z6I {h:ℤ} (hh:h=16): edgeNew75_5_0.Good72 403465042464 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aS,aQ,aO,aT,aW,aP⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_5_0,if_neg hg]
  by_contra! bad
  have aJ:0<=i:=by clear * - t0;omega
  have aG:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aw:0<=1+(-e):=by clear * - t4;omega
  have aC:0<=r:=by clear * - t5;omega
  have aI:0<=i+k:=by clear * - t6;omega
  have aA:0<=c:=by clear * - t9;omega
  have aF:0<=x:=by clear * - aH;omega
  have aD:0<=16+D:=by clear * - t11;omega
  have av:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have aB:(0<=g/\0<=(-g)):=by clear * - t13;omega
  have ak:0<=i+r+(-w):=by clear * - t14;omega
  have al:(0<=w\/0<=k+w):=by clear * - t15;omega
  have a9:(0<=(-v)\/(0<=(-2)+r/\0<=(-w))):=by clear * - aK;omega
  have am:(0<=(-2)+r\/(0<=(-r)\/(0<=(-2)+w\/0<=(-w)))):=by clear * - aO;omega
  have ab:(0<=D\/(0<=(-16)+(-k)+r+(-w)\/(0<=(-48)+k+(-r)+w\/0<=(-64)+x))):=by clear * - aT;omega
  have aq:(0<=D\/(0<=(-16)+(-k)+r+(-w)\/0<=(-16)+k+(-r)+w)):=by clear * - aP;omega
  have aj:0<=fund:=by clear * - pos;omega
  have ao:0<=34+fund+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have a7:0<=(-1)+(-8825797803900)*D+(-6619348352925)*c+(-403465042464)*fund+(21488899000800)*e+(0xc0a5fd07f3a)*g+(-19359915601600)*i+(-21488899000800)*r+(26142401208000)*v+(-1613860169856)*x:=by clear * - bad;omega
  have ap:(0<=(-e)\/0<=(-1)+e):=by omega
  have a8:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have ai:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by omega
  exact G75E5z00.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf c) (.leaf fund))) (.branch 4 (.leaf e) (.branch 5 (.leaf g) (.leaf ((r-e)/2))))) (.branch 9 (.branch 7 (.leaf i) (.branch 8 (.leaf k) (.leaf r))) (.branch 10 (.leaf v) (.branch 11 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aJ,aG⟩,⟨aw,⟨aC,aI⟩⟩⟩,⟨⟨aA,⟨aF,aD⟩⟩,⟨av,⟨aB,ak⟩⟩⟩⟩,⟨⟨⟨al,a9⟩,⟨am,⟨ab,aq⟩⟩⟩,⟨⟨aj,⟨ao,a7⟩⟩,⟨ap,⟨a8,ai⟩⟩⟩⟩⟩
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aS,aQ,aO,aT,aW,aP,aX,aL,aM,aV,t27,aY⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_5_0,if_pos hg]
  clear * - t0 t2 t3 t9 aH t11 t13 aL pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aS,aQ,aO,aT,aW,aP,aX,aL,aM,aV,t27,aY,t29,aZ⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_5_0,if_pos hg]
  clear * - t0 t1 t2 t5 t7 t8 t9 aH t13 t14 t15 aK aS aL aM aV t27 aZ pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aS,aQ,aO,aT,aW,aP,aX,aL,aM,aV,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_5_0,if_pos hg]
  by_contra! bad
  have aJ:0<=i:=by clear * - t0;omega
  have aG:0<=v:=by clear * - t1;omega
  have aw:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aC:0<=e:=by clear * - t3;omega
  have aI:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - t7;omega
  have aA:0<=a:=by clear * - t8;omega
  have aF:0<=x:=by clear * - aH;omega
  have aD:0<=16+D:=by clear * - t11;omega
  have av:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have aB:0<=(-64)+g:=by clear * - t13;omega
  have ak:0<=e+(-v):=by clear * - t14;omega
  have al:(0<=(-128)+g\/0<=64+(-g)):=by clear * - t15;omega
  have a9:0<=64+c+(-g):=by clear * - aK;omega
  have am:(0<=(-128)+g\/(0<=D\/(0<=80+(-k)+r+(-w)\/0<=(-144)+k+(-r)+w))):=by clear * - aQ;omega
  have ab:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - aL;omega
  have aq:0<=i+(2)*r+(-4)*v+(-w):=by clear * - aM;omega
  have aj:0<=fund:=by clear * - pos;omega
  have ao:0<=34+fund+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have a7:0<=(-1)+(-8825797803900)*D+(-6619348352925)*c+(-403465042464)*fund+(-21488899000800)*e+(0xc0a5fd07f3a)*g+(-19359915601600)*i+(-21488899000800)*r+(26142401208000)*v+(-1613860169856)*x:=by clear * - bad;omega
  have ap:(0<=45+(-r)\/0<=(-46)+r):=by omega
  have a8:(0<=22+(-((r-e)/2))\/0<=(-23)+((r-e)/2)):=by omega
  have ai:(0<=(-e)\/0<=(-1)+e):=by omega
  have aR:(0<=41+(-k)\/0<=(-42)+k):=by omega
  have aU:(0<=(-i)\/0<=(-1)+i):=by omega
  have aN:(0<=(-v)\/0<=(-1)+v):=by omega
  exact G75E5z03.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf a) (.leaf c))) (.branch 4 (.leaf fund) (.branch 5 (.leaf e) (.leaf g)))) (.branch 9 (.branch 7 (.leaf ((r-e)/2)) (.branch 8 (.leaf i) (.leaf k))) (.branch 11 (.branch 10 (.leaf r) (.leaf v)) (.branch 12 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aJ,⟨aG,aw⟩⟩,⟨aC,⟨aI,aA⟩⟩⟩,⟨⟨aF,⟨aD,av⟩⟩,⟨aB,⟨ak,al⟩⟩⟩⟩,⟨⟨⟨a9,⟨am,ab⟩⟩,⟨aq,⟨aj,ao⟩⟩⟩,⟨⟨a7,⟨ap,a8⟩⟩,⟨⟨ai,aR⟩,⟨aU,aN⟩⟩⟩⟩⟩
theorem kCl {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64/\9472<=y/\y<=11904/\25*m<=0+13*y)) :
 21488899000800*db+21488899000800*dp<=21488899000800*x_C x-21488899000800*xKB x-0xc0a5fd07f3a*x_B x+19359915601600*(x 4+x 5)-26142401208000*x 6-0x806ea8aff7c0*(1)+42977798001600*(13*xKB x/25)+6619348352925*((x 18-x 19)/2+xKB x/4)+1613860169856*((6*(x 18-x 19)+xKB x)/8)+403465042464*fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 edgeNew75_5_0 403465042464 (z6I (by omega))
  simp only[EdgeRate70.due,edgeNew75_5_0] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cap ds
  linear_combination cap+(21488899000800)*acct.ir - (21488899000800)*acct.ie - (0xc0a5fd07f3a)*acct.ig+(19359915601600)*acct.ii - (26142401208000)*acct.iv+(8825797803900)*ds+(1719111920064)*fee+(22348454960832)*yd+(6619348352925/4)*acct.ic+(201732521232)*bcap+(403465042464)*refund
def edgeNew75_6_0:EdgeRate70:=⟨2128890,498935561,-501064445,-308577441,455024357,-1000000000,205718295,1000000001,154288721,37513657⟩
theorem z6J {h:ℤ} (hh:h=16): edgeNew75_6_0.Good72 9112304 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aJ,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aM,aU,aT,aQ,aV,aW,aS⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_6_0,if_neg hg]
  by_contra! bad
  have aL:0<=i:=by clear * - t0;omega
  have aI:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aB:0<=1+(-e):=by clear * - t4;omega
  have aF:0<=r:=by clear * - t5;omega
  have aK:0<=i+k:=by clear * - t6;omega
  have aC:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - t7;omega
  have aH:0<=c:=by clear * - t9;omega
  have aG:0<=x:=by clear * - aJ;omega
  have aA:0<=16+D:=by clear * - t11;omega
  have aD:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have al:(0<=g/\0<=(-g)):=by clear * - t13;omega
  have am:0<=i+r+(-w):=by clear * - t14;omega
  have a9:(0<=w\/0<=k+w):=by clear * - t15;omega
  have ao:(0<=(-v)\/(0<=(-2)+r/\0<=(-w))):=by clear * - aM;omega
  have ab:(0<=(-2)+r\/(0<=(-r)\/(0<=(-2)+w\/0<=(-w)))):=by clear * - aQ;omega
  have aw:(0<=D\/(0<=(-16)+(-k)+r+(-w)\/(0<=(-48)+k+(-r)+w\/0<=(-64)+x))):=by clear * - aV;omega
  have ak:(0<=(-16)+(-k)+r+(-w)\/(0<=(-16)+k+(-r)+w\/(0<=k+(-r)+w/\0<=(-k)+r+(-w)))):=by clear * - aW;omega
  have ap:(0<=D\/(0<=(-16)+(-k)+r+(-w)\/0<=(-16)+k+(-r)+w)):=by clear * - aS;omega
  have a7:0<=fund:=by clear * - pos;omega
  have aq:0<=34+fund+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have a8:0<=(-1)+(-205718295)*D+(-154288721)*c+(-9112304)*fund+(501064445)*e+(308577441)*g+(-455024357)*i+(-2128890)*k+(-498935561)*r+(1000000000)*v+(-37513657)*x:=by clear * - bad;omega
  have aj:(0<=(-e)\/0<=(-1)+e):=by omega
  have ai:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have av:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by omega
  exact G75E6z00.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf c) (.leaf fund))) (.branch 4 (.leaf e) (.branch 5 (.leaf g) (.leaf ((r-e)/2))))) (.branch 9 (.branch 7 (.leaf i) (.branch 8 (.leaf k) (.leaf r))) (.branch 10 (.leaf v) (.branch 11 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aL,⟨aI,aB⟩⟩,⟨aF,⟨aK,aC⟩⟩⟩,⟨⟨aH,⟨aG,aA⟩⟩,⟨aD,⟨al,am⟩⟩⟩⟩,⟨⟨⟨a9,⟨ao,ab⟩⟩,⟨aw,⟨ak,ap⟩⟩⟩,⟨⟨a7,⟨aq,a8⟩⟩,⟨aj,⟨ai,av⟩⟩⟩⟩⟩
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aJ,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aM,aU,aT,aQ,aV,aW,aS,aX,aN,aO,aY,t27,aZ⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_6_0,if_pos hg]
  clear * - t0 t2 t3 t6 t9 aJ t11 t13 aN pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aJ,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aM,aU,aT,aQ,aV,aW,aS,aX,aN,aO,aY,t27,aZ,t29,a_⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_6_0,if_pos hg]
  clear * - t0 t2 t3 t5 t7 t8 t9 aJ t13 t14 t15 aM aU aN aO t27 a_ pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aJ,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aM,aU,aT,aQ,aV,aW,aS,aX,aN,aO,aY,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_6_0,if_pos hg]
  by_contra! bad
  have aL:0<=i:=by clear * - t0;omega
  have aI:0<=v:=by clear * - t1;omega
  have aB:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aF:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - t7;omega
  have aK:0<=a:=by clear * - t8;omega
  have aC:0<=c:=by clear * - t9;omega
  have aH:0<=x:=by clear * - aJ;omega
  have aG:0<=16+D:=by clear * - t11;omega
  have aA:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have aD:0<=(-64)+g:=by clear * - t13;omega
  have al:0<=e+(-v):=by clear * - t14;omega
  have am:(0<=(-128)+g\/0<=64+(-g)):=by clear * - t15;omega
  have a9:0<=64+c+(-g):=by clear * - aM;omega
  have ao:(0<=(-128)+g\/(0<=D\/(0<=80+(-k)+r+(-w)\/0<=(-144)+k+(-r)+w))):=by clear * - aT;omega
  have ab:(0<=(-128)+g\/(0<=D\/(0<=16+(-k)+r+(-w)\/0<=(-80)+k+(-r)+w))):=by clear * - aX;omega
  have aw:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - aN;omega
  have ak:0<=i+(2)*r+(-4)*v+(-w):=by clear * - aO;omega
  have ap:0<=fund:=by clear * - pos;omega
  have a7:0<=34+fund+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have aq:0<=(-1)+(-205718295)*D+(-154288721)*c+(-9112304)*fund+(-498935556)*e+(308577441)*g+(-455024357)*i+(-2128890)*k+(-498935561)*r+(1000000000)*v+(-37513657)*x:=by clear * - bad;omega
  have a8:(0<=22+(-((r-e)/2))\/0<=(-23)+((r-e)/2)):=by omega
  have aj:(0<=(-e)\/0<=(-1)+e):=by omega
  have ai:(0<=41+(-k)\/0<=(-42)+k):=by omega
  have av:(0<=(-i)\/0<=(-1)+i):=by omega
  have aP:(0<=(-v)\/0<=(-1)+v):=by omega
  have aR:(0<=45+(-r)\/0<=(-46)+r):=by omega
  exact G75E6z03.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf a) (.leaf c))) (.branch 4 (.leaf fund) (.branch 5 (.leaf e) (.leaf g)))) (.branch 9 (.branch 7 (.leaf ((r-e)/2)) (.branch 8 (.leaf i) (.leaf k))) (.branch 11 (.branch 10 (.leaf r) (.leaf v)) (.branch 12 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aL,⟨aI,aB⟩⟩,⟨aF,⟨aK,aC⟩⟩⟩,⟨⟨aH,⟨aG,aA⟩⟩,⟨⟨aD,al⟩,⟨am,a9⟩⟩⟩⟩,⟨⟨⟨ao,⟨ab,aw⟩⟩,⟨ak,⟨ap,a7⟩⟩⟩,⟨⟨aq,⟨a8,aj⟩⟩,⟨⟨ai,av⟩,⟨aP,aR⟩⟩⟩⟩⟩
theorem kCm {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64/\12032<=y/\y<=14208/\255*m<=13056+128*y)) :
 503193341*db+501064451*dp<=2128890*(x 10/2)+498935561*x_C x-501064445*xKB x-308577441*x_B x+455024357*(x 4+x 5)-1000000000*x 6-3291492720*(1)+1000000001*((4550+xKB x)/3)+154288721*((x 18-x 19)/2+xKB x/4)+37513657*((6*(x 18-x 19)+xKB x)/8)+9112304*fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr (ac.triple75 (by omega))
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 edgeNew75_6_0 9112304 (z6J (by omega))
  simp only[EdgeRate70.due,edgeNew75_6_0] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cap ds
  linear_combination cap+(1064445)*acct.ik+(498935561)*acct.ir - (501064445)*acct.ie - (308577441)*acct.ig+(455024357)*acct.ii - (1000000000)*acct.iv+(205718295)*ds+(1000000001/3)*fee+(1000000001/3)*yd+(154288721/4)*acct.ic+(37513657/8)*bcap+(9112304)*refund
def edgeNew75_7_0:EdgeRate70:=⟨1720979,799340776,-801061750,-485377956,727768803,-974380117,323585305,1000000001,242688979,59086295⟩
theorem z6K {h:ℤ} (hh:h=16): edgeNew75_7_0.Good72 14556452 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aJ,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aM,aU,aT,aQ,aV,aW,aS⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_7_0,if_neg hg]
  by_contra! bad
  have aL:0<=i:=by clear * - t0;omega
  have aI:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aB:0<=1+(-e):=by clear * - t4;omega
  have aF:0<=r:=by clear * - t5;omega
  have aK:0<=i+k:=by clear * - t6;omega
  have aC:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - t7;omega
  have aH:0<=c:=by clear * - t9;omega
  have aG:0<=x:=by clear * - aJ;omega
  have aA:0<=16+D:=by clear * - t11;omega
  have aD:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have al:(0<=g/\0<=(-g)):=by clear * - t13;omega
  have am:0<=i+r+(-w):=by clear * - t14;omega
  have a9:(0<=w\/0<=k+w):=by clear * - t15;omega
  have ao:(0<=(-v)\/(0<=(-2)+r/\0<=(-w))):=by clear * - aM;omega
  have ab:(0<=(-2)+r\/(0<=(-r)\/(0<=(-2)+w\/0<=(-w)))):=by clear * - aQ;omega
  have aw:(0<=D\/(0<=(-16)+(-k)+r+(-w)\/(0<=(-48)+k+(-r)+w\/0<=(-64)+x))):=by clear * - aV;omega
  have ak:(0<=(-16)+(-k)+r+(-w)\/(0<=(-16)+k+(-r)+w\/(0<=k+(-r)+w/\0<=(-k)+r+(-w)))):=by clear * - aW;omega
  have ap:(0<=D\/(0<=(-16)+(-k)+r+(-w)\/0<=(-16)+k+(-r)+w)):=by clear * - aS;omega
  have a7:0<=fund:=by clear * - pos;omega
  have aq:0<=34+fund+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have a8:0<=(-1)+(-323585305)*D+(-242688979)*c+(-14556452)*fund+(801061750)*e+(485377956)*g+(-727768803)*i+(-1720979)*k+(-799340776)*r+(974380117)*v+(-59086295)*x:=by clear * - bad;omega
  have aj:(0<=(-e)\/0<=(-1)+e):=by omega
  have ai:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have av:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by omega
  exact G75E7z00.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf c) (.leaf fund))) (.branch 4 (.leaf e) (.branch 5 (.leaf g) (.leaf ((r-e)/2))))) (.branch 9 (.branch 7 (.leaf i) (.branch 8 (.leaf k) (.leaf r))) (.branch 10 (.leaf v) (.branch 11 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aL,⟨aI,aB⟩⟩,⟨aF,⟨aK,aC⟩⟩⟩,⟨⟨aH,⟨aG,aA⟩⟩,⟨aD,⟨al,am⟩⟩⟩⟩,⟨⟨⟨a9,⟨ao,ab⟩⟩,⟨aw,⟨ak,ap⟩⟩⟩,⟨⟨a7,⟨aq,a8⟩⟩,⟨aj,⟨ai,av⟩⟩⟩⟩⟩
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aJ,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aM,aU,aT,aQ,aV,aW,aS,aY,aN,aO,aX,t27,aZ⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_7_0,if_pos hg]
  clear * - t0 t2 t3 t6 t9 aJ t11 t13 aN pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aJ,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aM,aU,aT,aQ,aV,aW,aS,aY,aN,aO,aX,t27,aZ,t29,a_⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_7_0,if_pos hg]
  clear * - t0 t2 t5 t7 t8 t9 aJ t13 t14 t15 aM aU aN aO aX t27 aZ a_ pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aJ,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aM,aU,aT,aQ,aV,aW,aS,aY,aN,aO,aX,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_7_0,if_pos hg]
  by_contra! bad
  have aL:0<=i:=by clear * - t0;omega
  have aI:0<=v:=by clear * - t1;omega
  have aB:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aF:0<=e:=by clear * - t3;omega
  have aK:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - t7;omega
  have aC:0<=a:=by clear * - t8;omega
  have aH:0<=x:=by clear * - aJ;omega
  have aG:0<=16+D:=by clear * - t11;omega
  have aA:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have aD:0<=(-64)+g:=by clear * - t13;omega
  have al:0<=e+(-v):=by clear * - t14;omega
  have am:0<=64+c+(-g):=by clear * - aM;omega
  have a9:(0<=(-128)+g\/(0<=D\/(0<=80+(-k)+r+(-w)\/0<=(-144)+k+(-r)+w))):=by clear * - aT;omega
  have ao:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - aN;omega
  have ab:0<=i+(2)*r+(-4)*v+(-w):=by clear * - aO;omega
  have aw:0<=fund:=by clear * - pos;omega
  have ak:0<=34+fund+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have ap:0<=(-1)+(-323585305)*D+(-242688979)*c+(-14556452)*fund+(-198938251)*e+(485377956)*g+(-727768803)*i+(-1720979)*k+(-799340776)*r+(974380117)*v+(-59086295)*x:=by clear * - bad;omega
  have a7:(0<=22+(-((r-e)/2))\/0<=(-23)+((r-e)/2)):=by omega
  have aq:(0<=1+(-e)\/0<=(-2)+e):=by omega
  have a8:(0<=41+(-k)\/0<=(-42)+k):=by omega
  have aj:(0<=(-i)\/0<=(-1)+i):=by omega
  have ai:(0<=44+(-r)\/0<=(-45)+r):=by omega
  have av:(0<=(-v)\/0<=(-1)+v):=by omega
  have aP:(0<=45+(-r)\/0<=(-46)+r):=by omega
  have aR:(0<=82+(-w)\/0<=(-83)+w):=by omega
  exact G75E7z03.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf a) (.leaf c))) (.branch 4 (.leaf fund) (.branch 5 (.leaf e) (.leaf g)))) (.branch 9 (.branch 7 (.leaf ((r-e)/2)) (.branch 8 (.leaf i) (.leaf k))) (.branch 11 (.branch 10 (.leaf r) (.leaf v)) (.branch 12 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aL,⟨aI,aB⟩⟩,⟨aF,⟨aK,aC⟩⟩⟩,⟨⟨aH,⟨aG,aA⟩⟩,⟨⟨aD,al⟩,⟨am,a9⟩⟩⟩⟩,⟨⟨⟨ao,⟨ab,aw⟩⟩,⟨ak,⟨ap,a7⟩⟩⟩,⟨⟨aq,⟨a8,aj⟩⟩,⟨⟨ai,av⟩,⟨aP,aR⟩⟩⟩⟩⟩
theorem kCn {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64/\14336<=y)) :
 802782734*db+801061755*dp<=1720979*(x 10/2)+799340776*x_C x-801061750*xKB x-485377956*x_B x+727768803*(x 4+x 5)-974380117*x 6-5177364880*(1)+1000000001*((4550+xKB x)/3)+242688979*((x 18-x 19)/2+xKB x/4)+59086295*((6*(x 18-x 19)+xKB x)/8)+14556452*fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr (ac.triple75 (by omega))
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 edgeNew75_7_0 14556452 (z6K (by omega))
  simp only[EdgeRate70.due,edgeNew75_7_0] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cap ds
  linear_combination cap+(1720979/2)*acct.ik+(799340776)*acct.ir - (801061750)*acct.ie - (485377956)*acct.ig+(727768803)*acct.ii - (974380117)*acct.iv+(323585305)*ds+(1000000001/3)*fee+(1000000001/3)*yd+(242688979/4)*acct.ic+(59086295/8)*bcap+(14556452)*refund
def edgeNew75_8_0:EdgeRate70:=⟨0,824312873,-824312868,-496795702,977181815,-1000000000,331197136,1000000001,248397852,57756450⟩
theorem z6L {h:ℤ} (hh:h=32): edgeNew75_8_0.Good72 14439113 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aS,aQ,aO,aT,aV,aP⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_8_0,if_neg hg]
  by_contra! bad
  have aJ:0<=i:=by clear * - t0;omega
  have aG:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aw:0<=1+(-e):=by clear * - t4;omega
  have aC:0<=r:=by clear * - t5;omega
  have aI:0<=i+k:=by clear * - t6;omega
  have aA:0<=c:=by clear * - t9;omega
  have aF:0<=x:=by clear * - aH;omega
  have aD:0<=32+D:=by clear * - t11;omega
  have av:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have aB:(0<=g/\0<=(-g)):=by clear * - t13;omega
  have ak:0<=i+r+(-w):=by clear * - t14;omega
  have al:(0<=w\/0<=k+w):=by clear * - t15;omega
  have a9:(0<=(-v)\/(0<=(-2)+r/\0<=(-w))):=by clear * - aK;omega
  have am:(0<=(-2)+r\/(0<=(-r)\/(0<=(-2)+w\/0<=(-w)))):=by clear * - aO;omega
  have ab:(0<=D\/(0<=(-32)+(-k)+r+(-w)\/(0<=(-96)+k+(-r)+w\/0<=(-128)+x))):=by clear * - aT;omega
  have aq:(0<=D\/(0<=(-32)+(-k)+r+(-w)\/0<=(-32)+k+(-r)+w)):=by clear * - aP;omega
  have aj:0<=fund:=by clear * - pos;omega
  have ao:0<=34+fund+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have a7:0<=(-1)+(-331197136)*D+(-248397852)*c+(-14439113)*fund+(824312868)*e+(496795702)*g+(-977181815)*i+(-824312873)*r+(1000000000)*v+(-57756450)*x:=by clear * - bad;omega
  have ap:(0<=(-e)\/0<=(-1)+e):=by omega
  have a8:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have ai:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by omega
  exact G75E8z00.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf c) (.leaf fund))) (.branch 4 (.leaf e) (.branch 5 (.leaf g) (.leaf ((r-e)/2))))) (.branch 9 (.branch 7 (.leaf i) (.branch 8 (.leaf k) (.leaf r))) (.branch 10 (.leaf v) (.branch 11 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aJ,aG⟩,⟨aw,⟨aC,aI⟩⟩⟩,⟨⟨aA,⟨aF,aD⟩⟩,⟨av,⟨aB,ak⟩⟩⟩⟩,⟨⟨⟨al,a9⟩,⟨am,⟨ab,aq⟩⟩⟩,⟨⟨aj,⟨ao,a7⟩⟩,⟨ap,⟨a8,ai⟩⟩⟩⟩⟩
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aS,aQ,aO,aT,aV,aP,aX,aL,aM,aW,t27,aY⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_8_0,if_pos hg]
  clear * - t0 t2 t3 t9 aH t11 t13 aL pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aS,aQ,aO,aT,aV,aP,aX,aL,aM,aW,t27,aY,t29,aZ⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_8_0,if_pos hg]
  clear * - t0 t2 t5 t7 t8 t9 aH t13 t14 t15 aK aS aL aM t27 aY aZ pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aS,aQ,aO,aT,aV,aP,aX,aL,aM,aW,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_8_0,if_pos hg]
  by_contra! bad
  have aJ:0<=i:=by clear * - t0;omega
  have aG:0<=v:=by clear * - t1;omega
  have aw:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aC:0<=e:=by clear * - t3;omega
  have aI:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - t7;omega
  have aA:0<=a:=by clear * - t8;omega
  have aF:0<=c:=by clear * - t9;omega
  have aD:0<=x:=by clear * - aH;omega
  have av:0<=32+D:=by clear * - t11;omega
  have aB:0<=(-128)+g:=by clear * - t13;omega
  have ak:0<=e+(-v):=by clear * - t14;omega
  have al:0<=128+c+(-g):=by clear * - aK;omega
  have a9:(0<=(-256)+g\/(0<=D\/(0<=160+(-k)+r+(-w)\/0<=(-288)+k+(-r)+w))):=by clear * - aQ;omega
  have am:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - aL;omega
  have ab:0<=i+(2)*r+(-4)*v+(-w):=by clear * - aM;omega
  have aq:0<=fund:=by clear * - pos;omega
  have aj:0<=34+fund+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have ao:0<=(-1)+(-331197136)*D+(-248397852)*c+(-14439113)*fund+(-175687133)*e+(496795702)*g+(-977181815)*i+(-824312873)*r+(1000000000)*v+(-57756450)*x:=by clear * - bad;omega
  have a7:(0<=89+(-r)\/0<=(-90)+r):=by omega
  have ap:(0<=166+(-w)\/0<=(-167)+w):=by omega
  have a8:(0<=(-e)\/0<=(-1)+e):=by omega
  have ai:(0<=83+(-k)\/0<=(-84)+k):=by omega
  have aR:(0<=90+(-r)\/0<=(-91)+r):=by omega
  have aU:(0<=(-v)\/0<=(-1)+v):=by omega
  have aN:(0<=(-c)\/0<=(-1)+c):=by omega
  exact G75E8z03.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf a) (.leaf c))) (.branch 4 (.leaf fund) (.branch 5 (.leaf e) (.leaf g)))) (.branch 9 (.branch 7 (.leaf i) (.branch 8 (.leaf k) (.leaf r))) (.branch 10 (.leaf v) (.branch 11 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aJ,⟨aG,aw⟩⟩,⟨aC,⟨aI,aA⟩⟩⟩,⟨⟨aF,⟨aD,av⟩⟩,⟨aB,⟨ak,al⟩⟩⟩⟩,⟨⟨⟨a9,⟨am,ab⟩⟩,⟨aq,⟨aj,ao⟩⟩⟩,⟨⟨a7,⟨ap,a8⟩⟩,⟨⟨ai,aR⟩,⟨aU,aN⟩⟩⟩⟩⟩
theorem kCo {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=128/\256<=y/\y<=8192/\5*m<=400+2*y)) :
 824312873*db+824312873*dp<=824312873*x_C x-824312868*xKB x-496795702*x_B x+977181815*(x 4+x 5)-1000000000*x 6-10598308352*(1)+1000000001*((400+2*xKB x)/5)+248397852*((x 18-x 19)/2+xKB x/4)+57756450*((6*(x 18-x 19)+xKB x)/8)+14439113*fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 edgeNew75_8_0 14439113 (z6L (by omega))
  simp only[EdgeRate70.due,edgeNew75_8_0] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  push_cast at cap ds
  linear_combination cap+(824312873)*acct.ir - (824312868)*acct.ie - (496795702)*acct.ig+(977181815)*acct.ii - (1000000000)*acct.iv+(331197136)*ds+(1000000001/5)*fee+(2000000002/5)*yd+(62099463)*acct.ic+(28878225/4)*bcap+(14439113)*refund
def edgeNew75_9_0:EdgeRate70:=⟨0,824615359,-824615356,-490281576,1000000001,-1000000000,326854385,0,245140789,56999131⟩
theorem z6M {h:ℤ} (hh:h=32): edgeNew75_9_0.Good72 14249783 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aJ,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aR,aP,aN,aS,aV,aO⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_9_0,if_neg hg]
  by_contra! bad
  have aI:0<=i:=by clear * - t0;omega
  have aG:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aw:0<=1+(-e):=by clear * - t4;omega
  have aC:0<=r:=by clear * - t5;omega
  have aH:0<=i+k:=by clear * - t6;omega
  have aA:0<=c:=by clear * - t9;omega
  have aF:0<=x:=by clear * - aJ;omega
  have aD:0<=32+D:=by clear * - t11;omega
  have av:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have aB:(0<=g/\0<=(-g)):=by clear * - t13;omega
  have ak:0<=i+r+(-w):=by clear * - t14;omega
  have al:(0<=w\/0<=k+w):=by clear * - t15;omega
  have a9:(0<=(-v)\/(0<=(-2)+r/\0<=(-w))):=by clear * - aK;omega
  have am:(0<=(-2)+r\/(0<=(-r)\/(0<=(-2)+w\/0<=(-w)))):=by clear * - aN;omega
  have ab:(0<=D\/(0<=(-32)+(-k)+r+(-w)\/(0<=(-96)+k+(-r)+w\/0<=(-128)+x))):=by clear * - aS;omega
  have aq:(0<=D\/(0<=(-32)+(-k)+r+(-w)\/0<=(-32)+k+(-r)+w)):=by clear * - aO;omega
  have aj:0<=fund:=by clear * - pos;omega
  have ao:0<=34+fund+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have a7:0<=(-1)+(-326854385)*D+(-245140789)*c+(-14249783)*fund+(824615356)*e+(490281576)*g+(-1000000001)*i+(-824615359)*r+(1000000000)*v+(-56999131)*x:=by clear * - bad;omega
  have ap:(0<=(-e)\/0<=(-1)+e):=by omega
  have a8:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have ai:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by omega
  exact G75E9z00.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf c) (.leaf fund))) (.branch 4 (.leaf e) (.branch 5 (.leaf g) (.leaf ((r-e)/2))))) (.branch 9 (.branch 7 (.leaf i) (.branch 8 (.leaf k) (.leaf r))) (.branch 10 (.leaf v) (.branch 11 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aI,aG⟩,⟨aw,⟨aC,aH⟩⟩⟩,⟨⟨aA,⟨aF,aD⟩⟩,⟨av,⟨aB,ak⟩⟩⟩⟩,⟨⟨⟨al,a9⟩,⟨am,⟨ab,aq⟩⟩⟩,⟨⟨aj,⟨ao,a7⟩⟩,⟨ap,⟨a8,ai⟩⟩⟩⟩⟩
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aJ,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aR,aP,aN,aS,aV,aO,aW,aL,aM,aU,t27,aX⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_9_0,if_pos hg]
  clear * - t0 t2 t4 t9 aJ t11 t13 aL pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aJ,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aR,aP,aN,aS,aV,aO,aW,aL,aM,aU,t27,aX,t29,aY⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_9_0,if_pos hg]
  by_contra! bad
  have aI:0<=i:=by clear * - t0;omega
  have aG:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aw:0<=1+(-e):=by clear * - t4;omega
  have aC:0<=r:=by clear * - t5;omega
  have aH:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - t7;omega
  have aA:0<=a:=by clear * - t8;omega
  have aF:0<=x:=by clear * - aJ;omega
  have aD:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have av:0<=(-128)+g:=by clear * - t13;omega
  have aB:0<=e+(-v):=by clear * - t14;omega
  have ak:0<=128+c+(-g):=by clear * - aK;omega
  have al:(0<=(-384)+g\/(0<=128+(-g)\/0<=c+(-g))):=by clear * - aR;omega
  have a9:(0<=k+(-r)+w/\0<=(-k)+r+(-w)):=by clear * - aL;omega
  have am:0<=D+(-g)+i+r:=by clear * - aM;omega
  have ab:(0<=D+(-g)\/0<=(-32)+i+r):=by clear * - aU;omega
  have aq:(0<=(-v)\/0<=(-2)+r):=by clear * - t27;omega
  have aj:(0<=(-256)+g\/(0<=(-192)+D\/(0<=96+(-a)+(-2)*g+r+w\/0<=192+(-2)*g+i+r))):=by clear * - aY;omega
  have ao:0<=fund:=by clear * - pos;omega
  have a7:0<=(-1)+(-326854385)*D+(-245140789)*c+(-14249783)*fund+(824615356)*e+(490281576)*g+(-1000000001)*i+(-824615359)*r+(1000000000)*v+(-56999131)*x:=by clear * - bad;omega
  have ap:(0<=(-e)\/0<=(-1)+e):=by omega
  have a8:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have ai:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by omega
  exact G75E9z02.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf a) (.leaf c))) (.branch 4 (.leaf fund) (.branch 5 (.leaf e) (.leaf g)))) (.branch 9 (.branch 7 (.leaf ((r-e)/2)) (.branch 8 (.leaf i) (.leaf k))) (.branch 11 (.branch 10 (.leaf r) (.leaf v)) (.branch 12 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aI,aG⟩,⟨aw,⟨aC,aH⟩⟩⟩,⟨⟨aA,⟨aF,aD⟩⟩,⟨av,⟨aB,ak⟩⟩⟩⟩,⟨⟨⟨al,a9⟩,⟨am,⟨ab,aq⟩⟩⟩,⟨⟨aj,⟨ao,a7⟩⟩,⟨ap,⟨a8,ai⟩⟩⟩⟩⟩
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aJ,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aR,aP,aN,aS,aV,aO,aW,aL,aM,aU,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_9_0,if_pos hg]
  by_contra! bad
  have aI:0<=i:=by clear * - t0;omega
  have aG:0<=v:=by clear * - t1;omega
  have aw:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aC:0<=1+(-e):=by clear * - t4;omega
  have aH:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - t7;omega
  have aA:0<=a:=by clear * - t8;omega
  have aF:0<=c:=by clear * - t9;omega
  have aD:0<=x:=by clear * - aJ;omega
  have av:0<=32+D:=by clear * - t11;omega
  have aB:0<=(-128)+g:=by clear * - t13;omega
  have ak:0<=128+c+(-g):=by clear * - aK;omega
  have al:(0<=(-256)+g\/(0<=D\/(0<=160+(-k)+r+(-w)\/0<=(-288)+k+(-r)+w))):=by clear * - aP;omega
  have a9:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - aL;omega
  have am:0<=i+(2)*r+(-4)*v+(-w):=by clear * - aM;omega
  have ab:0<=fund:=by clear * - pos;omega
  have aq:0<=34+fund+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have aj:0<=(-1)+(-326854385)*D+(-245140789)*c+(-14249783)*fund+(824615356)*e+(490281576)*g+(-1000000001)*i+(-824615359)*r+(1000000000)*v+(-56999131)*x:=by clear * - bad;omega
  have ao:(0<=84+(-k)\/0<=(-85)+k):=by omega
  have a7:(0<=(-i)\/0<=(-1)+i):=by omega
  have ap:(0<=90+(-r)\/0<=(-91)+r):=by omega
  have a8:(0<=166+(-w)\/0<=(-167)+w):=by omega
  have ai:(0<=(-v)\/0<=(-1)+v):=by omega
  have aQ:(0<=165+(-w)\/0<=(-166)+w):=by omega
  have aT:(0<=128+(-g)\/0<=(-129)+g):=by omega
  exact G75E9z03.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf a) (.leaf c))) (.branch 4 (.leaf fund) (.branch 5 (.leaf e) (.leaf g)))) (.branch 9 (.branch 7 (.leaf i) (.branch 8 (.leaf k) (.leaf r))) (.branch 10 (.leaf v) (.branch 11 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aI,⟨aG,aw⟩⟩,⟨aC,⟨aH,aA⟩⟩⟩,⟨⟨aF,⟨aD,av⟩⟩,⟨aB,⟨ak,al⟩⟩⟩⟩,⟨⟨⟨a9,⟨am,ab⟩⟩,⟨aq,⟨aj,ao⟩⟩⟩,⟨⟨a7,⟨ap,a8⟩⟩,⟨ai,⟨aQ,aT⟩⟩⟩⟩⟩
theorem kCp {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=128/\8448<=y)) :
 824615359*db+824615359*dp<=824615359*x_C x-824615356*xKB x-490281576*x_B x+1000000001*(x 4+x 5)-1000000000*x 6-10459340320*(1)+245140789*((x 18-x 19)/2+xKB x/4)+56999131*((6*(x 18-x 19)+xKB x)/8)+14249783*fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 edgeNew75_9_0 14249783 (z6M (by omega))
  simp only[EdgeRate70.due,edgeNew75_9_0] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  push_cast at cap ds
  linear_combination cap+(824615359)*acct.ir - (824615356)*acct.ie - (490281576)*acct.ig+(1000000001)*acct.ii - (1000000000)*acct.iv+(326854385)*ds+(245140789/4)*acct.ic+(56999131/8)*bcap+(14249783)*refund
def edgeNew75_10_0:EdgeRate70:=⟨0,822104036,-822104031,-495464483,746642639,-1000000000,330309656,1000000001,247732243,56297785⟩
theorem z6C {h:ℤ} (hh:h=64): edgeNew75_10_0.Good72 14074447 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aT,aR,aO,aW,aZ,aQ⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_10_0,if_neg hg]
  by_contra! bad
  have aJ:0<=i:=by clear * - t0;omega
  have aG:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aw:0<=1+(-e):=by clear * - t4;omega
  have aC:0<=r:=by clear * - t5;omega
  have aI:0<=i+k:=by clear * - t6;omega
  have aA:0<=c:=by clear * - t9;omega
  have aF:0<=x:=by clear * - aH;omega
  have aD:0<=64+D:=by clear * - t11;omega
  have av:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have aB:(0<=g/\0<=(-g)):=by clear * - t13;omega
  have ak:0<=i+r+(-w):=by clear * - t14;omega
  have al:(0<=w\/0<=k+w):=by clear * - t15;omega
  have a9:(0<=(-v)\/(0<=(-2)+r/\0<=(-w))):=by clear * - aK;omega
  have am:(0<=(-2)+r\/(0<=(-r)\/(0<=(-2)+w\/0<=(-w)))):=by clear * - aO;omega
  have ab:(0<=D\/(0<=(-64)+(-k)+r+(-w)\/(0<=(-192)+k+(-r)+w\/0<=(-256)+x))):=by clear * - aW;omega
  have aq:(0<=D\/(0<=(-64)+(-k)+r+(-w)\/0<=(-64)+k+(-r)+w)):=by clear * - aQ;omega
  have aj:0<=fund:=by clear * - pos;omega
  have ao:0<=34+fund+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have a7:0<=(-1)+(-330309656)*D+(-247732243)*c+(-14074447)*fund+(822104031)*e+(495464483)*g+(-746642639)*i+(-822104036)*r+(1000000000)*v+(-56297785)*x:=by clear * - bad;omega
  have ap:(0<=(-e)\/0<=(-1)+e):=by omega
  have a8:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have ai:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by omega
  exact G75E10z00.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf c) (.leaf fund))) (.branch 4 (.leaf e) (.branch 5 (.leaf g) (.leaf ((r-e)/2))))) (.branch 9 (.branch 7 (.leaf i) (.branch 8 (.leaf k) (.leaf r))) (.branch 10 (.leaf v) (.branch 11 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aJ,aG⟩,⟨aw,⟨aC,aI⟩⟩⟩,⟨⟨aA,⟨aF,aD⟩⟩,⟨av,⟨aB,ak⟩⟩⟩⟩,⟨⟨⟨al,a9⟩,⟨am,⟨ab,aq⟩⟩⟩,⟨⟨aj,⟨ao,a7⟩⟩,⟨ap,⟨a8,ai⟩⟩⟩⟩⟩
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aT,aR,aO,aW,aZ,aQ,a_,aL,aM,aY,t27,b7⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_10_0,if_pos hg]
  clear * - t0 t2 t3 t9 aH t11 t13 aL pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aT,aR,aO,aW,aZ,aQ,a_,aL,aM,aY,t27,b7,t29,b9⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_10_0,if_pos hg]
  clear * - t0 t1 t2 t3 t5 t7 t8 t9 aH t13 t14 t15 aK aT aL aM aY t27 b9 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aT,aR,aO,aW,aZ,aQ,a_,aL,aM,aY,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_10_0,if_pos hg]
  by_contra! bad
  have aJ:0<=i:=by clear * - t0;omega
  have aG:0<=v:=by clear * - t1;omega
  have aw:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aC:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - t7;omega
  have aI:0<=a:=by clear * - t8;omega
  have aA:0<=c:=by clear * - t9;omega
  have aF:0<=x:=by clear * - aH;omega
  have aD:0<=64+D:=by clear * - t11;omega
  have av:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have aB:0<=(-256)+g:=by clear * - t13;omega
  have ak:0<=e+(-v):=by clear * - t14;omega
  have al:0<=256+c+(-g):=by clear * - aK;omega
  have a9:(0<=(-512)+g\/(0<=D\/(0<=320+(-k)+r+(-w)\/0<=(-576)+k+(-r)+w))):=by clear * - aR;omega
  have am:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - aL;omega
  have ab:0<=i+(2)*r+(-4)*v+(-w):=by clear * - aM;omega
  have aq:(0<=(-v)\/(0<=(-1)+a/\0<=1+(-a))):=by clear * - t27;omega
  have aj:0<=fund:=by clear * - pos;omega
  have ao:0<=34+fund+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have a7:0<=(-1)+(-330309656)*D+(-247732243)*c+(-14074447)*fund+(-177895970)*e+(495464483)*g+(-746642639)*i+(-822104036)*r+(1000000000)*v+(-56297785)*x:=by clear * - bad;omega
  have ap:(0<=89+(-((r-e)/2))\/0<=(-90)+((r-e)/2)):=by omega
  have a8:(0<=1+(-e)\/0<=(-2)+e):=by omega
  have ai:(0<=(-i)\/0<=(-1)+i):=by omega
  have aS:(0<=178+(-r)\/0<=(-179)+r):=by omega
  have aX:(0<=166+(-k)\/0<=(-167)+k):=by omega
  have aN:(0<=179+(-r)\/0<=(-180)+r):=by omega
  have aP:(0<=332+(-w)\/0<=(-333)+w):=by omega
  have aV:(0<=(-a)\/0<=(-1)+a):=by omega
  have aU:(0<=(-c)\/0<=(-1)+c):=by omega
  exact G75E10z03.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf a) (.leaf c))) (.branch 4 (.leaf fund) (.branch 5 (.leaf e) (.leaf g)))) (.branch 9 (.branch 7 (.leaf ((r-e)/2)) (.branch 8 (.leaf i) (.leaf k))) (.branch 11 (.branch 10 (.leaf r) (.leaf v)) (.branch 12 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aJ,⟨aG,aw⟩⟩,⟨⟨aC,aI⟩,⟨aA,aF⟩⟩⟩,⟨⟨aD,⟨av,aB⟩⟩,⟨⟨ak,al⟩,⟨a9,am⟩⟩⟩⟩,⟨⟨⟨ab,⟨aq,aj⟩⟩,⟨⟨ao,a7⟩,⟨ap,a8⟩⟩⟩,⟨⟨ai,⟨aS,aX⟩⟩,⟨⟨aN,aP⟩,⟨aV,aU⟩⟩⟩⟩⟩
theorem kCf {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=256/\512<=y/\y<=3584/\3*m<=0+1*y)) :
 822104036*db+822104036*dp<=822104036*x_C x-822104031*xKB x-495464483*x_B x+746642639*(x 4+x 5)-1000000000*x 6-21139817984*(1)+1000000001*(xKB x/3)+247732243*((x 18-x 19)/2+xKB x/4)+56297785*((6*(x 18-x 19)+xKB x)/8)+14074447*fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 edgeNew75_10_0 14074447 (z6C (by omega))
  simp only[EdgeRate70.due,edgeNew75_10_0] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at cap ds
  linear_combination cap+(822104036)*acct.ir - (822104031)*acct.ie - (495464483)*acct.ig+(746642639)*acct.ii - (1000000000)*acct.iv+(330309656)*ds+(1000000001/3)*fee+(1000000001/3)*yd+(247732243/4)*acct.ic+(56297785/8)*bcap+(14074447)*refund
def edgeNew75_12_0:EdgeRate70:=⟨0,816881682,-816881677,-491256094,1000000001,-990633171,327504064,1000000001,245628048,55194892⟩
theorem z6D {h:ℤ} (hh:h=128): edgeNew75_12_0.Good72 13798724 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aV,aT,aP,aY,b7,aS⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_12_0,if_neg hg]
  by_contra! bad
  have aJ:0<=i:=by clear * - t0;omega
  have aG:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aw:0<=1+(-e):=by clear * - t4;omega
  have aC:0<=r:=by clear * - t5;omega
  have aI:0<=i+k:=by clear * - t6;omega
  have aA:0<=c:=by clear * - t9;omega
  have aF:0<=x:=by clear * - aH;omega
  have aD:0<=128+D:=by clear * - t11;omega
  have av:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have aB:(0<=g/\0<=(-g)):=by clear * - t13;omega
  have ak:0<=i+r+(-w):=by clear * - t14;omega
  have al:(0<=w\/0<=k+w):=by clear * - t15;omega
  have a9:(0<=(-v)\/(0<=(-2)+r/\0<=(-w))):=by clear * - aK;omega
  have am:(0<=(-2)+r\/(0<=(-r)\/(0<=(-2)+w\/0<=(-w)))):=by clear * - aP;omega
  have ab:(0<=D\/(0<=(-128)+(-k)+r+(-w)\/(0<=(-384)+k+(-r)+w\/0<=(-512)+x))):=by clear * - aY;omega
  have aq:(0<=D\/(0<=(-128)+(-k)+r+(-w)\/0<=(-128)+k+(-r)+w)):=by clear * - aS;omega
  have aj:0<=fund:=by clear * - pos;omega
  have ao:0<=34+fund+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have a7:0<=(-1)+(-327504064)*D+(-245628048)*c+(-13798724)*fund+(816881677)*e+(491256094)*g+(-1000000001)*i+(-816881682)*r+(990633171)*v+(-55194892)*x:=by clear * - bad;omega
  have ap:(0<=(-e)\/0<=(-1)+e):=by omega
  have a8:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have ai:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by omega
  exact G75E12z00.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf c) (.leaf fund))) (.branch 4 (.leaf e) (.branch 5 (.leaf g) (.leaf ((r-e)/2))))) (.branch 9 (.branch 7 (.leaf i) (.branch 8 (.leaf k) (.leaf r))) (.branch 10 (.leaf v) (.branch 11 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aJ,aG⟩,⟨aw,⟨aC,aI⟩⟩⟩,⟨⟨aA,⟨aF,aD⟩⟩,⟨av,⟨aB,ak⟩⟩⟩⟩,⟨⟨⟨al,a9⟩,⟨am,⟨ab,aq⟩⟩⟩,⟨⟨aj,⟨ao,a7⟩⟩,⟨ap,⟨a8,ai⟩⟩⟩⟩⟩
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aV,aT,aP,aY,b7,aS,b9,aL,aM,a_,t27,ba⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_12_0,if_pos hg]
  clear * - t0 t2 t3 t9 aH t11 t13 aL pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aV,aT,aP,aY,b7,aS,b9,aL,aM,a_,t27,ba,t29,be⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_12_0,if_pos hg]
  clear * - t0 t1 t2 t3 t5 t7 t8 t9 aH t13 t14 t15 aK aV aL aM a_ t27 be pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aV,aT,aP,aY,b7,aS,b9,aL,aM,a_,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_12_0,if_pos hg]
  by_contra! bad
  have aJ:0<=i:=by clear * - t0;omega
  have aG:0<=v:=by clear * - t1;omega
  have aw:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aC:0<=e:=by clear * - t3;omega
  have aI:0<=1+(-e):=by clear * - t4;omega
  have aA:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - t7;omega
  have aF:0<=a:=by clear * - t8;omega
  have aD:0<=c:=by clear * - t9;omega
  have av:0<=x:=by clear * - aH;omega
  have aB:0<=128+D:=by clear * - t11;omega
  have ak:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have al:0<=(-512)+g:=by clear * - t13;omega
  have a9:0<=e+(-v):=by clear * - t14;omega
  have am:0<=512+c+(-g):=by clear * - aK;omega
  have ab:(0<=(-1024)+g\/(0<=D\/(0<=640+(-k)+r+(-w)\/0<=(-1152)+k+(-r)+w))):=by clear * - aT;omega
  have aq:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - aL;omega
  have aj:0<=i+(2)*r+(-4)*v+(-w):=by clear * - aM;omega
  have ao:0<=fund:=by clear * - pos;omega
  have a7:0<=34+fund+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have ap:0<=(-1)+(-327504064)*D+(-245628048)*c+(-13798724)*fund+(-183118324)*e+(491256094)*g+(-1000000001)*i+(-816881682)*r+(990633171)*v+(-55194892)*x:=by clear * - bad;omega
  have a8:(0<=179+(-((r-e)/2))\/0<=(-180)+((r-e)/2)):=by omega
  have ai:(0<=332+(-k)\/0<=(-333)+k):=by omega
  have aU:(0<=(-i)\/0<=(-1)+i):=by omega
  have aZ:(0<=357+(-r)\/0<=(-358)+r):=by omega
  have aN:(0<=666+(-w)\/0<=(-667)+w):=by omega
  have aQ:(0<=358+(-r)\/0<=(-359)+r):=by omega
  have aX:(0<=(-v)\/0<=(-1)+v):=by omega
  have aW:(0<=665+(-w)\/0<=(-666)+w):=by omega
  have aO:(0<=(-a)\/0<=(-1)+a):=by omega
  have aR:(0<=(-c)\/0<=(-1)+c):=by omega
  exact G75E12z03.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf a) (.leaf c))) (.branch 4 (.leaf fund) (.branch 5 (.leaf e) (.leaf g)))) (.branch 9 (.branch 7 (.leaf ((r-e)/2)) (.branch 8 (.leaf i) (.leaf k))) (.branch 11 (.branch 10 (.leaf r) (.leaf v)) (.branch 12 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aJ,⟨aG,aw⟩⟩,⟨⟨aC,aI⟩,⟨aA,aF⟩⟩⟩,⟨⟨⟨aD,av⟩,⟨aB,ak⟩⟩,⟨⟨al,a9⟩,⟨am,ab⟩⟩⟩⟩,⟨⟨⟨aq,⟨aj,ao⟩⟩,⟨⟨a7,ap⟩,⟨a8,ai⟩⟩⟩,⟨⟨⟨aU,aZ⟩,⟨aN,aQ⟩⟩,⟨⟨aX,aW⟩,⟨aO,aR⟩⟩⟩⟩⟩
theorem kCg {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=512/\1024<=y/\y<=3072/\8*m<=y-1016)) :
 816881682*db+816881682*dp<=816881682*x_C x-816881677*xKB x-491256094*x_B x+1000000001*(x 4+x 5)-990633171*x 6-41920520192*(1)+1000000001*((xKB x-1016)/8)+245628048*((x 18-x 19)/2+xKB x/4)+55194892*((6*(x 18-x 19)+xKB x)/8)+13798724*fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 edgeNew75_12_0 13798724 (z6D (by omega))
  simp only[EdgeRate70.due,edgeNew75_12_0] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  push_cast at cap ds
  linear_combination cap+(816881682)*acct.ir - (816881677)*acct.ie - (491256094)*acct.ig+(1000000001)*acct.ii - (990633171)*acct.iv+(327504064)*ds+(1000000001/8)*fee+(1000000001/8)*yd+(61407012)*acct.ic+(13798723/2)*bcap+(13798724)*refund
def edgeNew75_13_0:EdgeRate70:=⟨0,822095564,-822095559,-492706825,746477614,-1000000000,328471218,0,246353413,55357889⟩
theorem z6E {h:ℤ} (hh:h=128): edgeNew75_13_0.Good72 13839473 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aJ,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aU,aS,aP,aX,a_,aR⟩:=cur
  have hg:¬0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_13_0,if_neg hg]
  by_contra! bad
  have aH:0<=i:=by clear * - t0;omega
  have aF:0<=1+(-i)+(-v):=by clear * - t2;omega
  have av:0<=1+(-e):=by clear * - t4;omega
  have aB:0<=r:=by clear * - t5;omega
  have aG:0<=i+k:=by clear * - t6;omega
  have aw:0<=c:=by clear * - t9;omega
  have aD:0<=x:=by clear * - aJ;omega
  have aC:0<=128+D:=by clear * - t11;omega
  have aq:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have aA:(0<=g/\0<=(-g)):=by clear * - t13;omega
  have aj:0<=i+r+(-w):=by clear * - t14;omega
  have ak:(0<=w\/0<=k+w):=by clear * - t15;omega
  have a9:(0<=(-v)\/(0<=(-2)+r/\0<=(-w))):=by clear * - aK;omega
  have al:(0<=(-2)+r\/(0<=(-r)\/(0<=(-2)+w\/0<=(-w)))):=by clear * - aP;omega
  have ab:(0<=D\/(0<=(-128)+(-k)+r+(-w)\/(0<=(-384)+k+(-r)+w\/0<=(-512)+x))):=by clear * - aX;omega
  have ap:(0<=D\/(0<=(-128)+(-k)+r+(-w)\/0<=(-128)+k+(-r)+w)):=by clear * - aR;omega
  have ai:0<=fund:=by clear * - pos;omega
  have am:0<=34+fund+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have a7:0<=(-1)+(-328471218)*D+(-246353413)*c+(-13839473)*fund+(822095559)*e+(492706825)*g+(-746477614)*i+(-822095564)*r+(1000000000)*v+(-55357889)*x:=by clear * - bad;omega
  have ao:(0<=(-e)\/0<=(-1)+e):=by omega
  have a8:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have aI:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by omega
  exact G75E13z00.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf c) (.leaf fund))) (.branch 4 (.leaf e) (.branch 5 (.leaf g) (.leaf ((r-e)/2))))) (.branch 9 (.branch 7 (.leaf i) (.branch 8 (.leaf k) (.leaf r))) (.branch 10 (.leaf v) (.branch 11 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aH,aF⟩,⟨av,⟨aB,aG⟩⟩⟩,⟨⟨aw,⟨aD,aC⟩⟩,⟨aq,⟨aA,aj⟩⟩⟩⟩,⟨⟨⟨ak,a9⟩,⟨al,⟨ab,ap⟩⟩⟩,⟨⟨ai,⟨am,a7⟩⟩,⟨ao,⟨a8,aI⟩⟩⟩⟩⟩
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aJ,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aU,aS,aP,aX,a_,aR,b7,aL,aM,aZ,t27,b9⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_13_0,if_pos hg]
  clear * - t0 t2 t4 t9 aJ t11 t13 aL pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aJ,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aU,aS,aP,aX,a_,aR,b7,aL,aM,aZ,t27,b9,t29,ba⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_13_0,if_pos hg]
  by_contra! bad
  have aH:0<=i:=by clear * - t0;omega
  have aF:0<=1+(-i)+(-v):=by clear * - t2;omega
  have av:0<=1+(-e):=by clear * - t4;omega
  have aB:0<=r:=by clear * - t5;omega
  have aG:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - t7;omega
  have aw:0<=a:=by clear * - t8;omega
  have aD:0<=x:=by clear * - aJ;omega
  have aC:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have aq:0<=(-512)+g:=by clear * - t13;omega
  have aA:0<=512+c+(-g):=by clear * - aK;omega
  have aj:(0<=(-1536)+g\/(0<=512+(-g)\/0<=c+(-g))):=by clear * - aU;omega
  have ak:(0<=k+(-r)+w/\0<=(-k)+r+(-w)):=by clear * - aL;omega
  have a9:0<=D+(-g)+i+r:=by clear * - aM;omega
  have al:(0<=D+(-g)\/0<=(-128)+i+r):=by clear * - aZ;omega
  have ab:(0<=(-v)\/0<=(-2)+r):=by clear * - t27;omega
  have ap:(0<=(-1024)+g\/(0<=(-768)+D\/(0<=384+(-a)+(-2)*g+r+w\/0<=768+(-2)*g+i+r))):=by clear * - ba;omega
  have ai:0<=fund:=by clear * - pos;omega
  have am:0<=(-1)+(-328471218)*D+(-246353413)*c+(-13839473)*fund+(822095559)*e+(492706825)*g+(-746477614)*i+(-822095564)*r+(1000000000)*v+(-55357889)*x:=by clear * - bad;omega
  have a7:(0<=(-e)\/0<=(-1)+e):=by omega
  have ao:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have a8:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by omega
  exact G75E13z02.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf a) (.leaf c))) (.branch 4 (.leaf fund) (.branch 5 (.leaf e) (.leaf g)))) (.branch 9 (.branch 7 (.leaf ((r-e)/2)) (.branch 8 (.leaf i) (.leaf k))) (.branch 11 (.branch 10 (.leaf r) (.leaf v)) (.branch 12 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aH,aF⟩,⟨av,⟨aB,aG⟩⟩⟩,⟨⟨aw,aD⟩,⟨aC,⟨aq,aA⟩⟩⟩⟩,⟨⟨⟨aj,ak⟩,⟨a9,⟨al,ab⟩⟩⟩,⟨⟨ap,⟨ai,am⟩⟩,⟨a7,⟨ao,a8⟩⟩⟩⟩⟩
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aJ,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,aK,aU,aS,aP,aX,a_,aR,b7,aL,aM,aZ,t27⟩:=cur
  have hg:0<g:=by clear * - t13;omega
  simp only [EdgeRate70.value,edgeNew75_13_0,if_pos hg]
  by_contra! bad
  have aH:0<=i:=by clear * - t0;omega
  have aF:0<=v:=by clear * - t1;omega
  have av:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aB:0<=1+(-e):=by clear * - t4;omega
  have aG:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - t7;omega
  have aw:0<=a:=by clear * - t8;omega
  have aD:0<=c:=by clear * - t9;omega
  have aC:0<=x:=by clear * - aJ;omega
  have aq:0<=128+D:=by clear * - t11;omega
  have aA:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have aj:0<=(-512)+g:=by clear * - t13;omega
  have ak:0<=512+c+(-g):=by clear * - aK;omega
  have a9:(0<=(-1024)+g\/(0<=D\/(0<=640+(-k)+r+(-w)\/0<=(-1152)+k+(-r)+w))):=by clear * - aS;omega
  have al:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - aL;omega
  have ab:0<=i+(2)*r+(-4)*v+(-w):=by clear * - aM;omega
  have ap:0<=fund:=by clear * - pos;omega
  have ai:0<=34+fund+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have am:0<=(-1)+(-328471218)*D+(-246353413)*c+(-13839473)*fund+(822095559)*e+(492706825)*g+(-746477614)*i+(-822095564)*r+(1000000000)*v+(-55357889)*x:=by clear * - bad;omega
  have a7:(0<=179+(-((r-e)/2))\/0<=(-180)+((r-e)/2)):=by omega
  have ao:(0<=332+(-k)\/0<=(-333)+k):=by omega
  have a8:(0<=(-i)\/0<=(-1)+i):=by omega
  have aI:(0<=358+(-r)\/0<=(-359)+r):=by omega
  have aT:(0<=(-e)\/0<=(-1)+e):=by omega
  have aY:(0<=(-128)+(-D)\/0<=127+D):=by omega
  have aN:(0<=178+(-((r-e)/2))\/0<=(-179)+((r-e)/2)):=by omega
  have aQ:(0<=(-v)\/0<=(-1)+v):=by omega
  have aW:(0<=665+(-w)\/0<=(-666)+w):=by omega
  have aV:(0<=(-a)\/0<=(-1)+a):=by omega
  have aO:(0<=(-c)\/0<=(-1)+c):=by omega
  exact G75E13z03.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf a) (.leaf c))) (.branch 4 (.leaf fund) (.branch 5 (.leaf e) (.leaf g)))) (.branch 9 (.branch 7 (.leaf ((r-e)/2)) (.branch 8 (.leaf i) (.leaf k))) (.branch 11 (.branch 10 (.leaf r) (.leaf v)) (.branch 12 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aH,⟨aF,av⟩⟩,⟨⟨aB,aG⟩,⟨aw,aD⟩⟩⟩,⟨⟨aC,⟨aq,aA⟩⟩,⟨⟨aj,ak⟩,⟨a9,al⟩⟩⟩⟩,⟨⟨⟨ab,⟨ap,ai⟩⟩,⟨⟨am,a7⟩,⟨ao,a8⟩⟩⟩,⟨⟨⟨aI,aT⟩,⟨aY,aN⟩⟩,⟨⟨aQ,aW⟩,⟨aV,aO⟩⟩⟩⟩⟩
theorem kCh {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=512/\4096<=y)) :
 822095564*db+822095564*dp<=822095564*x_C x-822095559*xKB x-492706825*x_B x+746477614*(x 4+x 5)-1000000000*x 6-42044315904*(1)+246353413*((x 18-x 19)/2+xKB x/4)+55357889*((6*(x 18-x 19)+xKB x)/8)+13839473*fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 edgeNew75_13_0 13839473 (z6E (by omega))
  simp only[EdgeRate70.due,edgeNew75_13_0] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  push_cast at cap ds
  linear_combination cap+(822095564)*acct.ir - (822095559)*acct.ie - (492706825)*acct.ig+(746477614)*acct.ii - (1000000000)*acct.iv+(328471218)*ds+(246353413/4)*acct.ic+(55357889/8)*bcap+(13839473)*refund
def edgeNew75_15_0:EdgeRate70:=⟨0,822092776,-822092771,-492696049,746423316,-1000000000,328464034,0,246348026,55048638⟩
theorem z6F {h:ℤ} (hh:256<=h): edgeNew75_15_0.Good72 13762160 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aL,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,eB,g8,hS,hO,i9,iT,gp⟩:=cur
  have hg:¬0<g:=by clear * - hh t13;omega
  simp only [EdgeRate70.value,edgeNew75_15_0,if_neg hg]
  by_contra! bad
  have aA:0<=i:=by clear * - t0;omega
  have aF:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aB:0<=1+(-e):=by clear * - t4;omega
  have aI:0<=r:=by clear * - t5;omega
  have aG:0<=i+k:=by clear * - t6;omega
  have aC:0<=c:=by clear * - t9;omega
  have aD:0<=x:=by clear * - aL;omega
  have aJ:0<=D+h:=by clear * - t11;omega
  have aH:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have aw:(0<=g/\0<=(-g)):=by clear * - t13;omega
  have aq:0<=i+r+(-w):=by clear * - t14;omega
  have ao:(0<=w\/0<=k+w):=by clear * - t15;omega
  have ap:(0<=(-v)\/(0<=(-2)+r/\0<=(-w))):=by clear * - eB;omega
  have a9:(0<=(-2)+r\/(0<=(-r)\/(0<=(-2)+w\/0<=(-w)))):=by clear * - hO;omega
  have am:(0<=D\/(0<=(-h)+(-k)+r+(-w)\/(0<=(-3)*h+k+(-r)+w\/0<=(-4)*h+x))):=by clear * - i9;omega
  have al:(0<=D\/(0<=(-h)+(-k)+r+(-w)\/0<=(-h)+k+(-r)+w)):=by clear * - gp;omega
  have aj:0<=(-256)+h:=by clear * - hh;omega
  have av:0<=fund:=by clear * - pos;omega
  have a7:0<=34+fund+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have ak:0<=(-1)+(-328464034)*D+(-246348026)*c+(-13762160)*fund+(822092771)*e+(492696049)*g+(-746423316)*i+(-822092776)*r+(1000000000)*v+(-55048638)*x:=by clear * - bad;omega
  have a8:(0<=(-e)\/0<=(-1)+e):=by omega
  have ai:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have ab:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by omega
  exact G75E15z00.cert (.branch 6 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf c) (.leaf fund))) (.branch 4 (.leaf e) (.branch 5 (.leaf g) (.leaf h)))) (.branch 9 (.branch 7 (.leaf ((r-e)/2)) (.branch 8 (.leaf i) (.leaf k))) (.branch 11 (.branch 10 (.leaf r) (.leaf v)) (.branch 12 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aA,aF⟩,⟨aB,⟨aI,aG⟩⟩⟩,⟨⟨aC,⟨aD,aJ⟩⟩,⟨aH,⟨aw,aq⟩⟩⟩⟩,⟨⟨⟨ao,⟨ap,a9⟩⟩,⟨am,⟨al,aj⟩⟩⟩,⟨⟨av,⟨a7,ak⟩⟩,⟨a8,⟨ai,ab⟩⟩⟩⟩⟩
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aL,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,eB,g8,hS,hO,i9,iT,gp,iU,aT,g9,iS,t27,iW⟩:=cur
  have hg:0<g:=by clear * - hh t13;omega
  simp only [EdgeRate70.value,edgeNew75_15_0,if_pos hg]
  clear * - hh t0 t2 t4 t9 aL t11 t13 aT pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aL,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,eB,g8,hS,hO,i9,iT,gp,iU,aT,g9,iS,t27,iW,t29,iV⟩:=cur
  have hg:0<g:=by clear * - hh t13;omega
  simp only [EdgeRate70.value,edgeNew75_15_0,if_pos hg]
  by_contra! bad
  have aA:0<=i:=by clear * - t0;omega
  have aF:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aB:0<=1+(-e):=by clear * - t4;omega
  have aI:0<=r:=by clear * - t5;omega
  have aG:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - t7;omega
  have aC:0<=a:=by clear * - t8;omega
  have aD:0<=c:=by clear * - t9;omega
  have aJ:0<=x:=by clear * - aL;omega
  have aH:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have aw:0<=g+(-4)*h:=by clear * - t13;omega
  have aq:0<=e+(-v):=by clear * - t14;omega
  have ao:0<=c+(-g)+(4)*h:=by clear * - eB;omega
  have ap:(0<=g+(-12)*h\/(0<=(-g)+(4)*h\/0<=c+(-g))):=by clear * - g8;omega
  have a9:(0<=k+(-r)+w/\0<=(-k)+r+(-w)):=by clear * - aT;omega
  have am:0<=D+(-g)+i+r:=by clear * - g9;omega
  have al:(0<=D+(-g)\/0<=(-h)+i+r):=by clear * - iS;omega
  have aj:(0<=(-v)\/0<=(-2)+r):=by clear * - t27;omega
  have av:(0<=g+(-8)*h\/(0<=D+(-6)*h\/(0<=(-a)+(-2)*g+(3)*h+r+w\/0<=(-2)*g+(6)*h+i+r))):=by clear * - iV;omega
  have a7:0<=(-256)+h:=by clear * - hh;omega
  have ak:0<=fund:=by clear * - pos;omega
  have a8:0<=(-1)+(-328464034)*D+(-246348026)*c+(-13762160)*fund+(822092771)*e+(492696049)*g+(-746423316)*i+(-822092776)*r+(1000000000)*v+(-55048638)*x:=by clear * - bad;omega
  have ai:(0<=(-e)\/0<=(-1)+e):=by omega
  have ab:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have aK:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by omega
  exact G75E15z02.cert (.branch 7 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf a) (.leaf c))) (.branch 5 (.branch 4 (.leaf fund) (.leaf e)) (.branch 6 (.leaf g) (.leaf h)))) (.branch 10 (.branch 8 (.leaf ((r-e)/2)) (.branch 9 (.leaf i) (.leaf k))) (.branch 12 (.branch 11 (.leaf r) (.leaf v)) (.branch 13 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨aA,⟨aF,aB⟩⟩,⟨aI,⟨aG,aC⟩⟩⟩,⟨⟨aD,⟨aJ,aH⟩⟩,⟨aw,⟨aq,ao⟩⟩⟩⟩,⟨⟨⟨ap,⟨a9,am⟩⟩,⟨al,⟨aj,av⟩⟩⟩,⟨⟨a7,⟨ak,a8⟩⟩,⟨ai,⟨ab,aK⟩⟩⟩⟩⟩
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aL,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,eB,g8,hS,hO,i9,iT,gp,iU,aT,g9,iS,t27⟩:=cur
  have hg:0<g:=by clear * - hh t13;omega
  simp only [EdgeRate70.value,edgeNew75_15_0,if_pos hg]
  by_contra! bad
  have aA:0<=i:=by clear * - t0;omega
  have aF:0<=v:=by clear * - t1;omega
  have aB:0<=1+(-i)+(-v):=by clear * - t2;omega
  have aI:0<=1+(-e):=by clear * - t4;omega
  have aG:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - t7;omega
  have aC:0<=a:=by clear * - t8;omega
  have aD:0<=c:=by clear * - t9;omega
  have aJ:0<=x:=by clear * - aL;omega
  have aH:0<=D+h:=by clear * - t11;omega
  have aw:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - t12;omega
  have aq:0<=g+(-4)*h:=by clear * - t13;omega
  have ao:(0<=g+(-8)*h\/(0<=D\/(0<=(5)*h+(-k)+r+(-w)\/0<=(-9)*h+k+(-r)+w))):=by clear * - hS;omega
  have ap:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - aT;omega
  have a9:0<=i+(2)*r+(-4)*v+(-w):=by clear * - g9;omega
  have am:(0<=(-v)\/(0<=(-1)+a/\0<=1+(-a))):=by clear * - t27;omega
  have al:0<=(-256)+h:=by clear * - hh;omega
  have aj:0<=fund:=by clear * - pos;omega
  have av:0<=34+fund+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have a7:0<=(-1)+(-328464034)*D+(-246348026)*c+(-13762160)*fund+(822092771)*e+(492696049)*g+(-746423316)*i+(-822092776)*r+(1000000000)*v+(-55048638)*x:=by clear * - bad;omega
  have ak:(0<=665+(-k)\/0<=(-666)+k):=by omega
  have a8:(0<=(-i)\/0<=(-1)+i):=by omega
  have ai:(0<=1331+(-w)\/0<=(-1332)+w):=by omega
  have ab:(0<=717+(-r)\/0<=(-718)+r):=by omega
  have aK:(0<=358+(-((r-e)/2))\/0<=(-359)+((r-e)/2)):=by omega
  have ft:(0<=(-257)+(-D)\/0<=256+D):=by omega
  have im:(0<=359+(-((r-e)/2))\/0<=(-360)+((r-e)/2)):=by omega
  have i6:(0<=(-e)\/0<=(-1)+e):=by omega
  have fQ:(0<=257+(-h)\/0<=(-258)+h):=by omega
  have il:(0<=722+(-r)\/0<=(-723)+r):=by omega
  have ip:(0<=1032+(-g)\/0<=(-1033)+g):=by omega
  have hK:(0<=671+(-k)\/0<=(-672)+k):=by omega
  have fW:(0<=(-259)+(-D)\/0<=258+D):=by omega
  have hV:(0<=1346+(-w)\/0<=(-1347)+w):=by omega
  have i8:(0<=(-a)\/0<=(-1)+a):=by omega
  have hx:(0<=1036+(-g)\/0<=(-1037)+g):=by omega
  have gT:(0<=259+(-h)\/0<=(-260)+h):=by omega
  have fs:(0<=363+(-((r-e)/2))\/0<=(-364)+((r-e)/2)):=by omega
  have fz:(0<=1353+(-w)\/0<=(-1354)+w):=by omega
  have i2:(0<=260+(-h)\/0<=(-261)+h):=by omega
  have hB:(0<=678+(-k)\/0<=(-679)+k):=by omega
  have g7:(0<=731+(-r)\/0<=(-732)+r):=by omega
  have fv:(0<=365+(-((r-e)/2))\/0<=(-366)+((r-e)/2)):=by omega
  have fN:(0<=680+(-k)\/0<=(-681)+k):=by omega
  have hY:(0<=(-262)+(-D)\/0<=261+D):=by omega
  have iO:(0<=733+(-r)\/0<=(-734)+r):=by omega
  have i1:(0<=1048+(-g)\/0<=(-1049)+g):=by omega
  have gV:(0<=1363+(-w)\/0<=(-1364)+w):=by omega
  have iQ:(0<=262+(-h)\/0<=(-263)+h):=by omega
  have fM:(0<=736+(-r)\/0<=(-737)+r):=by omega
  have iz:(0<=1052+(-g)\/0<=(-1053)+g):=by omega
  have iL:(0<=684+(-k)\/0<=(-685)+k):=by omega
  have gx:(0<=263+(-h)\/0<=(-264)+h):=by omega
  have io:(0<=1372+(-w)\/0<=(-1373)+w):=by omega
  have hZ:(0<=369+(-((r-e)/2))\/0<=(-370)+((r-e)/2)):=by omega
  have i4:(0<=(-265)+(-D)\/0<=264+D):=by omega
  have hE:(0<=370+(-((r-e)/2))\/0<=(-371)+((r-e)/2)):=by omega
  have iK:(0<=1061+(-g)\/0<=(-1062)+g):=by omega
  have fu:(0<=265+(-h)\/0<=(-266)+h):=by omega
  have hU:(0<=691+(-k)\/0<=(-692)+k):=by omega
  have i7:(0<=1383+(-w)\/0<=(-1384)+w):=by omega
  have hN:(0<=745+(-r)\/0<=(-746)+r):=by omega
  have hP:(0<=372+(-((r-e)/2))\/0<=(-373)+((r-e)/2)):=by omega
  have hT:(0<=693+(-k)\/0<=(-694)+k):=by omega
  have gy:(0<=(-267)+(-D)\/0<=266+D):=by omega
  have gb:(0<=747+(-r)\/0<=(-748)+r):=by omega
  have gN:(0<=1068+(-g)\/0<=(-1069)+g):=by omega
  have gS:(0<=267+(-h)\/0<=(-268)+h):=by omega
  have i0:(0<=750+(-r)\/0<=(-751)+r):=by omega
  have gz:(0<=1394+(-w)\/0<=(-1395)+w):=by omega
  have gB:(0<=697+(-k)\/0<=(-698)+k):=by omega
  have hW:(0<=1073+(-g)\/0<=(-1074)+g):=by omega
  have hJ:(0<=(-269)+(-D)\/0<=268+D):=by omega
  have hR:(0<=376+(-((r-e)/2))\/0<=(-377)+((r-e)/2)):=by omega
  have gK:(0<=269+(-h)\/0<=(-270)+h):=by omega
  have i3:(0<=377+(-((r-e)/2))\/0<=(-378)+((r-e)/2)):=by omega
  have iJ:(0<=1405+(-w)\/0<=(-1406)+w):=by omega
  have gW:(0<=270+(-h)\/0<=(-271)+h):=by omega
  have gl:(0<=704+(-k)\/0<=(-705)+k):=by omega
  have go:(0<=759+(-r)\/0<=(-760)+r):=by omega
  have gm:(0<=(-272)+(-D)\/0<=271+D):=by omega
  have ij:(0<=380+(-((r-e)/2))\/0<=(-381)+((r-e)/2)):=by omega
  have hC:(0<=272+(-h)\/0<=(-273)+h):=by omega
  have gr:(0<=764+(-r)\/0<=(-765)+r):=by omega
  have gD:(0<=1420+(-w)\/0<=(-1421)+w):=by omega
  have iR:(0<=710+(-k)\/0<=(-711)+k):=by omega
  have g6:(0<=1093+(-g)\/0<=(-1094)+g):=by omega
  have gi:(0<=(-274)+(-D)\/0<=273+D):=by omega
  have gq:(0<=712+(-k)\/0<=(-713)+k):=by omega
  have fH:(0<=383+(-((r-e)/2))\/0<=(-384)+((r-e)/2)):=by omega
  have hI:(0<=1098+(-g)\/0<=(-1099)+g):=by omega
  have fD:(0<=769+(-r)\/0<=(-770)+r):=by omega
  have iM:(0<=384+(-((r-e)/2))\/0<=(-385)+((r-e)/2)):=by omega
  have iu:(0<=275+(-h)\/0<=(-276)+h):=by omega
  have iI:(0<=717+(-k)\/0<=(-718)+k):=by omega
  have i5:(0<=1435+(-w)\/0<=(-1436)+w):=by omega
  have hQ:(0<=773+(-r)\/0<=(-774)+r):=by omega
  have gh:(0<=1105+(-g)\/0<=(-1106)+g):=by omega
  have iy:(0<=(-277)+(-D)\/0<=276+D):=by omega
  have iN:(0<=387+(-((r-e)/2))\/0<=(-388)+((r-e)/2)):=by omega
  have iP:(0<=277+(-h)\/0<=(-278)+h):=by omega
  have be:(0<=778+(-r)\/0<=(-779)+r):=by omega
  have eK:(0<=1446+(-w)\/0<=(-1447)+w):=by omega
  have cH:(0<=723+(-k)\/0<=(-724)+k):=by omega
  have dB:(0<=1113+(-g)\/0<=(-1114)+g):=by omega
  have dY:(0<=(-279)+(-D)\/0<=278+D):=by omega
  have cv:(0<=725+(-k)\/0<=(-726)+k):=by omega
  have bZ:(0<=279+(-h)\/0<=(-280)+h):=by omega
  have bf:(0<=391+(-((r-e)/2))\/0<=(-392)+((r-e)/2)):=by omega
  have dC:(0<=1457+(-w)\/0<=(-1458)+w):=by omega
  have cj:(0<=280+(-h)\/0<=(-281)+h):=by omega
  have cW:(0<=786+(-r)\/0<=(-787)+r):=by omega
  have aO:(0<=1461+(-w)\/0<=(-1462)+w):=by omega
  have bl:(0<=1124+(-g)\/0<=(-1125)+g):=by omega
  have cN:(0<=787+(-r)\/0<=(-788)+r):=by omega
  have bj:(0<=393+(-((r-e)/2))\/0<=(-394)+((r-e)/2)):=by omega
  have bV:(0<=(-282)+(-D)\/0<=281+D):=by omega
  have bx:(0<=394+(-((r-e)/2))\/0<=(-395)+((r-e)/2)):=by omega
  have aP:(0<=282+(-h)\/0<=(-283)+h):=by omega
  have cO:(0<=792+(-r)\/0<=(-793)+r):=by omega
  have aW:(0<=1472+(-w)\/0<=(-1473)+w):=by omega
  have dD:(0<=736+(-k)\/0<=(-737)+k):=by omega
  have e5:(0<=1133+(-g)\/0<=(-1134)+g):=by omega
  have cs:(0<=(-284)+(-D)\/0<=283+D):=by omega
  have aX:(0<=738+(-k)\/0<=(-739)+k):=by omega
  have bA:(0<=284+(-h)\/0<=(-285)+h):=by omega
  have eM:(0<=398+(-((r-e)/2))\/0<=(-399)+((r-e)/2)):=by omega
  have dj:(0<=1483+(-w)\/0<=(-1484)+w):=by omega
  have dN:(0<=285+(-h)\/0<=(-286)+h):=by omega
  have aN:(0<=800+(-r)\/0<=(-801)+r):=by omega
  have dU:(0<=1487+(-w)\/0<=(-1488)+w):=by omega
  have eD:(0<=1144+(-g)\/0<=(-1145)+g):=by omega
  have aM:(0<=801+(-r)\/0<=(-802)+r):=by omega
  have e8:(0<=400+(-((r-e)/2))\/0<=(-401)+((r-e)/2)):=by omega
  have bo:(0<=(-287)+(-D)\/0<=286+D):=by omega
  have cT:(0<=401+(-((r-e)/2))\/0<=(-402)+((r-e)/2)):=by omega
  have cg:(0<=287+(-h)\/0<=(-288)+h):=by omega
  have el:(0<=806+(-r)\/0<=(-807)+r):=by omega
  have eg:(0<=1498+(-w)\/0<=(-1499)+w):=by omega
  have aV:(0<=749+(-k)\/0<=(-750)+k):=by omega
  have c9:(0<=1153+(-g)\/0<=(-1154)+g):=by omega
  have eL:(0<=(-289)+(-D)\/0<=288+D):=by omega
  have fh:(0<=751+(-k)\/0<=(-752)+k):=by omega
  have dF:(0<=289+(-h)\/0<=(-290)+h):=by omega
  have eF:(0<=405+(-((r-e)/2))\/0<=(-406)+((r-e)/2)):=by omega
  have ew:(0<=1161+(-g)\/0<=(-1162)+g):=by omega
  have e9:(0<=(-291)+(-D)\/0<=290+D):=by omega
  have cQ:(0<=1513+(-w)\/0<=(-1514)+w):=by omega
  have aQ:(0<=291+(-h)\/0<=(-292)+h):=by omega
  have eA:(0<=817+(-r)\/0<=(-818)+r):=by omega
  have cP:(0<=408+(-((r-e)/2))\/0<=(-409)+((r-e)/2)):=by omega
  have bW:(0<=(-293)+(-D)\/0<=292+D):=by omega
  have b9:(0<=1523+(-w)\/0<=(-1524)+w):=by omega
  have dQ:(0<=1172+(-g)\/0<=(-1173)+g):=by omega
  have ch:(0<=762+(-k)\/0<=(-763)+k):=by omega
  have cF:(0<=293+(-h)\/0<=(-294)+h):=by omega
  have cx:(0<=764+(-k)\/0<=(-765)+k):=by omega
  have fk:(0<=411+(-((r-e)/2))\/0<=(-412)+((r-e)/2)):=by omega
  have bB:(0<=1178+(-g)\/0<=(-1179)+g):=by omega
  have bC:(0<=825+(-r)\/0<=(-826)+r):=by omega
  have cy:(0<=412+(-((r-e)/2))\/0<=(-413)+((r-e)/2)):=by omega
  have ep:(0<=295+(-h)\/0<=(-296)+h):=by omega
  have cB:(0<=769+(-k)\/0<=(-770)+k):=by omega
  have aY:(0<=1184+(-g)\/0<=(-1185)+g):=by omega
  have dA:(0<=829+(-r)\/0<=(-830)+r):=by omega
  have eh:(0<=(-297)+(-D)\/0<=296+D):=by omega
  have bt:(0<=1544+(-w)\/0<=(-1545)+w):=by omega
  have bD:(0<=297+(-h)\/0<=(-298)+h):=by omega
  have dH:(0<=834+(-r)\/0<=(-835)+r):=by omega
  have cm:(0<=1550+(-w)\/0<=(-1551)+w):=by omega
  have cw:(0<=775+(-k)\/0<=(-776)+k):=by omega
  have aZ:(0<=(-299)+(-D)\/0<=298+D):=by omega
  have dk:(0<=418+(-((r-e)/2))\/0<=(-419)+((r-e)/2)):=by omega
  have aU:(0<=1198+(-g)\/0<=(-1199)+g):=by omega
  have eJ:(0<=299+(-h)\/0<=(-300)+h):=by omega
  have ba:(0<=419+(-((r-e)/2))\/0<=(-420)+((r-e)/2)):=by omega
  have dK:(0<=1201+(-g)\/0<=(-1202)+g):=by omega
  have eW:(0<=(-301)+(-D)\/0<=300+D):=by omega
  have aR:(0<=782+(-k)\/0<=(-783)+k):=by omega
  have eQ:(0<=843+(-r)\/0<=(-844)+r):=by omega
  have bu:(0<=301+(-h)\/0<=(-302)+h):=by omega
  have dP:(0<=1570+(-w)\/0<=(-1571)+w):=by omega
  have eT:(0<=785+(-k)\/0<=(-786)+k):=by omega
  have fb:(0<=846+(-r)\/0<=(-847)+r):=by omega
  have cU:(0<=(-303)+(-D)\/0<=302+D):=by omega
  have aS:(0<=1575+(-w)\/0<=(-1576)+w):=by omega
  have eV:(0<=1212+(-g)\/0<=(-1213)+g):=by omega
  have ee:(0<=303+(-h)\/0<=(-304)+h):=by omega
  have dL:(0<=425+(-((r-e)/2))\/0<=(-426)+((r-e)/2)):=by omega
  have cq:(0<=1218+(-g)\/0<=(-1219)+g):=by omega
  have di:(0<=792+(-k)\/0<=(-793)+k):=by omega
  have bP:(0<=426+(-((r-e)/2))\/0<=(-427)+((r-e)/2)):=by omega
  have ei:(0<=(-306)+(-D)\/0<=305+D):=by omega
  have dI:(0<=1591+(-w)\/0<=(-1592)+w):=by omega
  have bq:(0<=306+(-h)\/0<=(-307)+h):=by omega
  have b7:(0<=859+(-r)\/0<=(-860)+r):=by omega
  have bE:(0<=429+(-((r-e)/2))\/0<=(-430)+((r-e)/2)):=by omega
  have eC:(0<=(-308)+(-D)\/0<=307+D):=by omega
  have bH:(0<=1601+(-w)\/0<=(-1602)+w):=by omega
  have eN:(0<=1232+(-g)\/0<=(-1233)+g):=by omega
  have ef:(0<=801+(-k)\/0<=(-802)+k):=by omega
  have dV:(0<=308+(-h)\/0<=(-309)+h):=by omega
  have e7:(0<=803+(-k)\/0<=(-804)+k):=by omega
  have bm:(0<=432+(-((r-e)/2))\/0<=(-433)+((r-e)/2)):=by omega
  have dM:(0<=1238+(-g)\/0<=(-1239)+g):=by omega
  have dW:(0<=867+(-r)\/0<=(-868)+r):=by omega
  have eH:(0<=433+(-((r-e)/2))\/0<=(-434)+((r-e)/2)):=by omega
  have a_:(0<=310+(-h)\/0<=(-311)+h):=by omega
  have fo:(0<=808+(-k)\/0<=(-809)+k):=by omega
  have cZ:(0<=1244+(-g)\/0<=(-1245)+g):=by omega
  have fi:(0<=871+(-r)\/0<=(-872)+r):=by omega
  have dZ:(0<=(-312)+(-D)\/0<=311+D):=by omega
  have bQ:(0<=1622+(-w)\/0<=(-1623)+w):=by omega
  have eo:(0<=312+(-h)\/0<=(-313)+h):=by omega
  have ci:(0<=876+(-r)\/0<=(-877)+r):=by omega
  have bN:(0<=814+(-k)\/0<=(-815)+k):=by omega
  have eU:(0<=(-314)+(-D)\/0<=313+D):=by omega
  have e6:(0<=1632+(-w)\/0<=(-1633)+w):=by omega
  have es:(0<=1256+(-g)\/0<=(-1257)+g):=by omega
  have eR:(0<=439+(-((r-e)/2))\/0<=(-440)+((r-e)/2)):=by omega
  have dJ:(0<=314+(-h)\/0<=(-315)+h):=by omega
  exact G75E15z03.cert (.branch 7 (.branch 3 (.branch 1 (.leaf D) (.branch 2 (.leaf a) (.leaf c))) (.branch 5 (.branch 4 (.leaf fund) (.leaf e)) (.branch 6 (.leaf g) (.leaf h)))) (.branch 10 (.branch 8 (.leaf ((r-e)/2)) (.branch 9 (.leaf i) (.leaf k))) (.branch 12 (.branch 11 (.leaf r) (.leaf v)) (.branch 13 (.leaf w) (.leaf x))))) ⟨⟨⟨⟨⟨⟨⟨aA,⟨aF,aB⟩⟩,⟨aI,⟨aG,aC⟩⟩⟩,⟨⟨aD,⟨aJ,aH⟩⟩,⟨⟨aw,aq⟩,⟨ao,ap⟩⟩⟩⟩,⟨⟨⟨a9,⟨am,al⟩⟩,⟨⟨aj,av⟩,⟨a7,ak⟩⟩⟩,⟨⟨a8,⟨ai,ab⟩⟩,⟨⟨aK,ft⟩,⟨im,i6⟩⟩⟩⟩⟩,⟨⟨⟨⟨fQ,⟨il,ip⟩⟩,⟨⟨hK,fW⟩,⟨hV,i8⟩⟩⟩,⟨⟨hx,⟨gT,fs⟩⟩,⟨⟨fz,i2⟩,⟨hB,g7⟩⟩⟩⟩,⟨⟨⟨fv,⟨fN,hY⟩⟩,⟨⟨iO,i1⟩,⟨gV,iQ⟩⟩⟩,⟨⟨fM,⟨iz,iL⟩⟩,⟨⟨gx,io⟩,⟨hZ,i4⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨hE,⟨iK,fu⟩⟩,⟨hU,⟨i7,hN⟩⟩⟩,⟨⟨hP,⟨hT,gy⟩⟩,⟨⟨gb,gN⟩,⟨gS,i0⟩⟩⟩⟩,⟨⟨⟨gz,⟨gB,hW⟩⟩,⟨⟨hJ,hR⟩,⟨gK,i3⟩⟩⟩,⟨⟨iJ,⟨gW,gl⟩⟩,⟨⟨go,gm⟩,⟨ij,hC⟩⟩⟩⟩⟩,⟨⟨⟨⟨gr,⟨gD,iR⟩⟩,⟨⟨g6,gi⟩,⟨gq,fH⟩⟩⟩,⟨⟨hI,⟨fD,iM⟩⟩,⟨⟨iu,iI⟩,⟨i5,hQ⟩⟩⟩⟩,⟨⟨⟨gh,⟨iy,iN⟩⟩,⟨⟨iP,be⟩,⟨eK,cH⟩⟩⟩,⟨⟨dB,⟨dY,cv⟩⟩,⟨⟨bZ,bf⟩,⟨dC,cj⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨cW,⟨aO,bl⟩⟩,⟨cN,⟨bj,bV⟩⟩⟩,⟨⟨bx,⟨aP,cO⟩⟩,⟨⟨aW,dD⟩,⟨e5,cs⟩⟩⟩⟩,⟨⟨⟨aX,⟨bA,eM⟩⟩,⟨⟨dj,dN⟩,⟨aN,dU⟩⟩⟩,⟨⟨eD,⟨aM,e8⟩⟩,⟨⟨bo,cT⟩,⟨cg,el⟩⟩⟩⟩⟩,⟨⟨⟨⟨eg,⟨aV,c9⟩⟩,⟨⟨eL,fh⟩,⟨dF,eF⟩⟩⟩,⟨⟨ew,⟨e9,cQ⟩⟩,⟨⟨aQ,eA⟩,⟨cP,bW⟩⟩⟩⟩,⟨⟨⟨b9,⟨dQ,ch⟩⟩,⟨⟨cF,cx⟩,⟨fk,bB⟩⟩⟩,⟨⟨bC,⟨cy,ep⟩⟩,⟨⟨cB,aY⟩,⟨dA,eh⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bt,⟨bD,dH⟩⟩,⟨cm,⟨cw,aZ⟩⟩⟩,⟨⟨dk,⟨aU,eJ⟩⟩,⟨⟨ba,dK⟩,⟨eW,aR⟩⟩⟩⟩,⟨⟨⟨eQ,⟨bu,dP⟩⟩,⟨⟨eT,fb⟩,⟨cU,aS⟩⟩⟩,⟨⟨eV,⟨ee,dL⟩⟩,⟨⟨cq,di⟩,⟨bP,ei⟩⟩⟩⟩⟩,⟨⟨⟨⟨dI,⟨bq,b7⟩⟩,⟨⟨bE,eC⟩,⟨bH,eN⟩⟩⟩,⟨⟨ef,⟨dV,e7⟩⟩,⟨⟨bm,dM⟩,⟨dW,eH⟩⟩⟩⟩,⟨⟨⟨a_,⟨fo,cZ⟩⟩,⟨⟨fi,dZ⟩,⟨bQ,eo⟩⟩⟩,⟨⟨ci,⟨bN,eU⟩⟩,⟨⟨e6,es⟩,⟨eR,dJ⟩⟩⟩⟩⟩⟩⟩⟩
theorem kCi {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(1024<=H/\4096<=y)) :
 822092776*db+822092776*dp<=822092776*x_C x-822092771*xKB x-492696049*x_B x+746423316*(x 4+x 5)-1000000000*x 6-84086792704*(1)+246348026*((x 18-x 19)/2+xKB x/4)+55048638*((6*(x 18-x 19)+xKB x)/8)+13762160*fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 edgeNew75_15_0 13762160 (z6F (by omega))
  simp only[EdgeRate70.due,edgeNew75_15_0] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  push_cast at cap ds
  linear_combination cap+(822092776)*acct.ir - (822092771)*acct.ie - (492696049)*acct.ig+(746423316)*acct.ii - (1000000000)*acct.iv+(328464034)*ds+(123174013/2)*acct.ic+(27524319/4)*bcap+(13762160)*refund
end ProximityPrize.SubmissionBinaryLower.T60

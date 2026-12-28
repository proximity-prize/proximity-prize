import ProximityPrize.SubmissionBinaryLower.TEdgeLedger70
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def u6w : EdgeRate70 := ⟨1,4,0,-3,4,-7,2,0,2,1⟩
theorem uB86 {h:ℤ} (hh:h=8): u6w.Good72 0 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6w,if_neg hg]
  clear * - t0 t2 t5 t6 t7 t9 t10 t11 t13 t14 t15 t16 t20 t21 t22
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6w,if_pos hg]
  clear * - t0 t2 t6 t9 t10 t11 t13 t24
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6w,if_pos hg]
  clear * - t0 t1 t2 t5 t7 t8 t9 t10 t13 t15 t16 t17 t24 t25 t27 t28 t30
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6w,if_pos hg]
  clear * - t0 t1 t2 t4 t7 t8 t9 t10 t11 t13 t14 t15 t16 t18 t24 t25 t27
  grind -ring
def u6x : EdgeRate70 := ⟨1,4,-1,-3,4,-8,2,0,2,1⟩
theorem uB87 {h:ℤ} (hh:h=8): u6x.Good72 0 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6x,if_neg hg]
  clear * - t0 t2 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t20
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6x,if_pos hg]
  clear * - t0 t2 t4 t6 t9 t10 t11 t13 t24
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6x,if_pos hg]
  clear * - t0 t1 t2 t4 t5 t7 t8 t9 t10 t12 t13 t14 t15 t16 t24 t25 t26 t27 t28 t30
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6x,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t18 t23 t24 t25 t27
  grind -ring
def u6y : EdgeRate70 := ⟨1,4,-1,-3,4,-7,2,0,2,1⟩
theorem uB88 {h:ℤ} (hh:h=8): u6y.Good72 0 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6y,if_neg hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t20 t21
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6y,if_pos hg]
  clear * - t0 t2 t4 t6 t9 t10 t11 t13 t24
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6y,if_pos hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t8 t9 t10 t12 t13 t15 t16 t17 t24 t25 t26 t27 t28 t29 t30
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6y,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 t10 t11 t12 t13 t15 t16 t18 t23 t24 t25 t27
  grind -ring
def u6z : EdgeRate70 := ⟨1,4,-1,-3,4,-7,2,0,2,1⟩
theorem uB89 {h:ℤ} (hh:h=8): u6z.Good72 0 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6z,if_neg hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t20 t21 t22
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6z,if_pos hg]
  clear * - t0 t2 t4 t6 t9 t10 t11 t13 t24
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6z,if_pos hg]
  clear * - t0 t2 t4 t5 t7 t8 t10 t12 t13 t14 t15 t16 t24 t25 t26 t27 t28 t30
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6z,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 t10 t11 t12 t13 t15 t16 t18 t23 t24 t25 t26 t27
  grind -ring
def u60 : EdgeRate70 := ⟨1,4,-4,-3,4,-8,2,3,2,1⟩
theorem uB9A {h:ℤ} (hh:h=8): u60.Good72 0 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u60,if_neg hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t17 t20
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u60,if_pos hg]
  clear * - t0 t2 t4 t6 t9 t10 t11 t13 t24
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u60,if_pos hg]
  clear * - t0 t2 t3 t4 t5 t6 t7 t8 t10 t12 t13 t14 t15 t16 t24 t25 t26 t27 t30
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u60,if_pos hg]
  clear * - t0 t1 t2 t4 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t18 t23 t24 t25 t27
  grind -ring
def u61 : EdgeRate70 := ⟨0,30,-18,-18,12,-38,12,0,9,3⟩
theorem uB9B {h:ℤ} (hh:h=8): u61.Good72 1 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u61,if_neg hg]
  clear * - t0 t2 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t20 t22 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u61,if_pos hg]
  clear * - t0 t2 t4 t9 t10 t11 t13 t24 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u61,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 t10 t12 t13 t15 t16 t17 t24 t25 t26 t27 t28 t30 pos floor
  have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 \/ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u61,if_pos hg]
  clear * - t0 t1 t2 t4 t7 t8 t9 t10 t11 t12 t13 t15 t16 t18 t23 t24 t25 t27 pos floor
  grind -ring
def u62 : EdgeRate70 := ⟨1,4,0,-3,1,-9,2,2,2,1⟩
theorem uB9C {h:ℤ} (hh:h=16): u62.Good72 0 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u62,if_neg hg]
  clear * - t0 t2 t5 t6 t7 t9 t10 t11 t13 t14 t15 t16 t20 t21 t22
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u62,if_pos hg]
  clear * - t0 t2 t3 t6 t9 t10 t11 t13 t24
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u62,if_pos hg]
  clear * - t0 t2 t5 t7 t8 t9 t10 t13 t14 t16 t17 t24 t25 t27 t30
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u62,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t18 t23 t24 t25 t27
  grind -ring
def u63 : EdgeRate70 := ⟨0,39,-38,-24,0,-44,16,75,12,2⟩
theorem uB9D {h:ℤ} (hh:h=16): u63.Good72 4 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u63,if_neg hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t20 t22 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u63,if_pos hg]
  clear * - t0 t2 t3 t9 t10 t11 t13 t24 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u63,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 t10 t13 t14 t15 t16 t17 t24 t25 t26 t27 t30 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u63,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t18 t24 t25 t27 pos floor
  have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 \/ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> omega
def u66 : EdgeRate70 := ⟨0,39,-36,-24,0,-47,16,73,12,4⟩
theorem uB9E {h:ℤ} (hh:h=16): u66.Good72 1 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u66,if_neg hg]
  clear * - t0 t2 t4 t5 t6 t9 t10 t11 t12 t13 t14 t15 t16 t20 t22 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u66,if_pos hg]
  clear * - t0 t2 t3 t9 t10 t11 t13 t24 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u66,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 t10 t13 t14 t16 t17 t24 t25 t26 t27 t30 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u66,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t18 t24 t25 t27 pos floor
  have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 \/ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> omega
def u67 : EdgeRate70 := ⟨0,50,-50,-30,17,-61,20,40,15,4⟩
theorem uB9F {h:ℤ} (hh:h=16): u67.Good72 1 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u67,if_neg hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t19 t20 t21 t22 pos floor
  grind -ring
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u67,if_pos hg]
  clear * - t0 t2 t4 t9 t10 t11 t13 t24 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u67,if_pos hg]
  clear * - t0 t2 t4 t5 t7 t8 t10 t12 t13 t15 t16 t17 t24 t25 t26 t27 t28 t30 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u67,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t10 t11 t13 t15 t16 t18 t24 t25 t27 pos floor
  have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 \/ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> omega
def u68 : EdgeRate70 := ⟨0,107,-107,-63,66,-129,42,0,32,8⟩
theorem uB9G {h:ℤ} (hh:h=16): u68.Good72 2 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u68,if_neg hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t17 t20 t22 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u68,if_pos hg]
  clear * - t0 t2 t4 t9 t10 t11 t13 t24 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u68,if_pos hg]
  clear * - t0 t2 t4 t5 t7 t8 t9 t10 t12 t13 t15 t16 t17 t24 t25 t27 t28 t30 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u68,if_pos hg]
  clear * - t0 t1 t2 t4 t7 t8 t9 t10 t11 t13 t15 t16 t18 t24 t25 t27 pos floor
  grind -ring
def u69 : EdgeRate70 := ⟨1,54,-51,-33,44,-67,22,47,17,4⟩
theorem uB9H {h:ℤ} (hh:h=32): u69.Good72 1 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u69,if_neg hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t20 t21 t22 pos floor
  grind -ring
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u69,if_pos hg]
  clear * - t0 t2 t4 t6 t9 t10 t11 t13 t24 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u69,if_pos hg]
  clear * - t0 t2 t3 t4 t5 t6 t7 t8 t9 t10 t12 t13 t15 t16 t17 t24 t25 t27 t28 t30 pos floor
  grind -ring
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u69,if_pos hg]
  clear * - t0 t1 t2 t4 t7 t8 t9 t10 t11 t12 t13 t15 t16 t18 t24 t25 t27 pos floor
  grind -ring
def u6q : EdgeRate70 := ⟨1,49,-43,-30,40,-61,20,26,15,3⟩
theorem uB80 {h:ℤ} (hh:h=64): u6q.Good72 1 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6q,if_neg hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t17 t20 t22 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6q,if_pos hg]
  clear * - t0 t2 t4 t6 t9 t10 t11 t13 t24 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6q,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t8 t10 t12 t13 t16 t17 t24 t25 t26 t27 t30 pos floor
  have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 \/ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6q,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 t10 t11 t13 t15 t16 t18 t23 t24 t25 t27 pos floor
  have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 \/ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | (by_cases hk74:k<=166 <;> omega) | grind -ring
def u6t : EdgeRate70 := ⟨0,45,-36,-27,18,-55,18,9,14,3⟩
theorem uB83 {h:ℤ} (hh:h=128): u6t.Good72 1 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6t,if_neg hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t20 t22 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6t,if_pos hg]
  clear * - t0 t2 t4 t9 t10 t11 t13 t24 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6t,if_pos hg]
  clear * - t0 t2 t3 t4 t5 t7 t8 t9 t10 t12 t13 t15 t16 t17 t24 t25 t27 t30 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6t,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t18 t23 t24 t25 t27 pos floor
  have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 \/ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> omega
def u6u : EdgeRate70 := ⟨0,50,-30,-30,20,-56,20,0,15,4⟩
theorem uB84 {h:ℤ} (hh:h=128): u6u.Good72 1 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6u,if_neg hg]
  clear * - t0 t2 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t17 t20 t22 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6u,if_pos hg]
  clear * - t0 t2 t4 t9 t10 t11 t13 t24 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6u,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 t10 t12 t13 t15 t16 t17 t24 t25 t26 t27 t30 pos floor
  have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 \/ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6u,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t10 t11 t12 t13 t15 t16 t18 t23 t24 t25 t27 pos floor
  have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 \/ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> omega
def u6v : EdgeRate70 := ⟨0,35,-33,-21,0,-43,14,26,11,2⟩
theorem uB85 {h:ℤ} (hh:h=256): u6v.Good72 1 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6v,if_neg hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t19 t20 t22 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6v,if_pos hg]
  clear * - t0 t2 t4 t9 t10 t11 t13 t24 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6v,if_pos hg]
  clear * - t0 t1 t2 t4 t5 t7 t8 t9 t10 t12 t13 t14 t15 t16 t17 t24 t25 t27 t28 t30 pos floor
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6v,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 t10 t11 t13 t15 t16 t18 t24 t25 t26 t27 pos floor
  have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 \/ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> omega
def u6r : EdgeRate70 := ⟨716,4708,-4708,-3222,716,-4708,2148,4708,1611,358⟩
theorem uB81 {h:ℤ} (hh:h=64): u6r.Good72 0 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6r,if_neg hg]
  clear * - t0 t2 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t20 t21 t22
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6r,if_pos hg]
  clear * - t0 t2 t6 t9 t10 t11 t13 t24
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6r,if_pos hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t8 t9 t10 t13 t14 t16 t17 t24 t25 t26 t27 t30
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6r,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t18 t23 t24 t25 t27
  have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 \/ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | grind -ring
def u6s : EdgeRate70 := ⟨8188,54188,-62376,-36846,81699,-124752,24564,0,18423,4094⟩
theorem uB82 {h:ℤ} (hh:h=64): u6s.Good72 0 h := by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D fact fund pos floor
 subst h
 obtain ⟨base,cur|cur|cur|cur⟩:=fact
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
  have hg:¬0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6s,if_neg hg]
  clear * - t0 t1 t2 t4 t5 t6 t7 t9 t10 t11 t12 t13 t14 t15 t16 t19 t20 t21 t22
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6s,if_pos hg]
  clear * - t0 t2 t4 t6 t9 t10 t11 t13 t24
  omega
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6s,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t6 t7 t8 t10 t12 t13 t14 t15 t16 t17 t24 t25 t26 t27 t30
  have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 \/ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | grind -ring
 ·obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
  obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
  have hg:0<g:=by clear * - t13; omega
  simp only [EdgeRate70.value,u6s,if_pos hg]
  clear * - t0 t1 t2 t3 t4 t5 t7 t8 t9 t10 t11 t13 t16 t18 t23 t24 t25 t27
  have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0 := by clear * - t0 t1 t2; omega
  have he74:e=0 \/ e=1 := by clear * - t3 t4; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | grind -ring
theorem uCCV {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=32 /\ y<=18560 /\ 3*m<=17408+1*y)) :
 6*db+5*dp<=(x 10/2)+4*uDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) /\
 6*db+5*dp<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) /\
 6*db+5*dp<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) := by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 refine ⟨?_ ,?_ ,?_ ⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6w 0 (uB86 (by omega))
  simp only[EdgeRate70.due,u6w] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  push_cast at cap ds
  linear_combination cap + (1/2) * acct.ik + (4) * acct.ir - (3) * acct.ig + (4) * acct.ii - (7) * acct.iv + (2) * ds + (1/2) * acct.ic + (1/8) * bcap
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6x 0 (uB87 (by omega))
  simp only[EdgeRate70.due,u6x] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  push_cast at cap ds
  linear_combination cap + (1/2) * acct.ik + (4) * acct.ir - acct.ie - (3) * acct.ig + (4) * acct.ii - (8) * acct.iv + (2) * ds + (1/2) * acct.ic + (1/8) * bcap
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6y 0 (uB88 (by omega))
  simp only[EdgeRate70.due,u6y] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  push_cast at cap ds
  linear_combination cap + (1/2) * acct.ik + (4) * acct.ir - acct.ie - (3) * acct.ig + (4) * acct.ii - (7) * acct.iv + (2) * ds + (1/2) * acct.ic + (1/8) * bcap
theorem uCCb {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=32 /\ 18624<=y)) :
 6*db+5*dp<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) /\
 6*db+5*dp<=(x 10/2)+4*uDegree x-4*yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+3*yDegree x+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) /\
 30*db+30*dp<=30*uDegree x-18*yDegree x-18*qDegree x+12*(x 4+x 5)-38*x 6-96*(1)+9*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund := by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at fee
 refine ⟨?_ ,?_ ,?_ ⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6z 0 (uB89 (by omega))
  simp only[EdgeRate70.due,u6z] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  push_cast at cap ds
  linear_combination cap + (1/2) * acct.ik + (4) * acct.ir - acct.ie - (3) * acct.ig + (4) * acct.ii - (7) * acct.iv + (2) * ds + (1/2) * acct.ic + (1/8) * bcap
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u60 0 (uB9A (by omega))
  simp only[EdgeRate70.due,u60] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  push_cast at cap ds
  linear_combination cap + (1/2) * acct.ik + (4) * acct.ir - (4) * acct.ie - (3) * acct.ig + (4) * acct.ii - (8) * acct.iv + (2) * ds + (3) * fee + (3) * yd + (1/2) * acct.ic + (1/8) * bcap
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u61 1 (uB9B (by omega))
  simp only[EdgeRate70.due,u61] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  push_cast at cap ds
  linear_combination cap + (30) * acct.ir - (18) * acct.ie - (18) * acct.ig + (12) * acct.ii - (38) * acct.iv + (12) * ds + (9/4) * acct.ic + (3/8) * bcap + refund
theorem uCCc {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 /\ 2560<=y /\ y<=9344 /\ 20*m<=0+11*y)) :
 6*db+5*dp<=(x 10/2)+4*uDegree x-3*qDegree x+(x 4+x 5)-9*x 6-32*(1)+2*(11*yDegree x/20)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) /\
 39*db+39*dp<=39*uDegree x-38*yDegree x-24*qDegree x-44*x 6-256*(1)+75*(11*yDegree x/20)+12*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+4*fund := by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 refine ⟨?_ ,?_ ⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u62 0 (uB9C (by omega))
  simp only[EdgeRate70.due,u62] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cap ds
  linear_combination cap + (1/2) * acct.ik + (4) * acct.ir - (3) * acct.ig + acct.ii - (9) * acct.iv + (2) * ds + (1/10) * fee + (11/10) * yd + (1/2) * acct.ic + (1/8) * bcap
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u63 4 (uB9D (by omega))
  simp only[EdgeRate70.due,u63] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cap ds
  linear_combination cap + (39) * acct.ir - (38) * acct.ie - (24) * acct.ig - (44) * acct.iv + (16) * ds + (15/4) * fee + (165/4) * yd + (3) * acct.ic + (1/4) * bcap + (4) * refund
theorem uCCd {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 /\ 9472<=y /\ y<=11904 /\ 25*m<=0+13*y)) :
 39*db+39*dp<=39*uDegree x-36*yDegree x-24*qDegree x-47*x 6-256*(1)+73*(13*yDegree x/25)+12*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund := by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u66 1 (uB9E (by omega))
  simp only[EdgeRate70.due,u66] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cap ds
  linear_combination cap + (39) * acct.ir - (36) * acct.ie - (24) * acct.ig - (47) * acct.iv + (16) * ds + (73/25) * fee + (949/25) * yd + (3) * acct.ic + (1/2) * bcap + refund
theorem uCCe {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 /\ 12032<=y /\ y<=14208 /\ 255*m<=13056+128*y)) :
 50*db+50*dp<=50*uDegree x-50*yDegree x-30*qDegree x+17*(x 4+x 5)-61*x 6-320*(1)+40*((13056+128*yDegree x)/255)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund := by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u67 1 (uB9F (by omega))
  simp only[EdgeRate70.due,u67] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cap ds
  linear_combination cap + (50) * acct.ir - (50) * acct.ie - (30) * acct.ig + (17) * acct.ii - (61) * acct.iv + (20) * ds + (8/51) * fee + (1024/51) * yd + (15/4) * acct.ic + (1/2) * bcap + refund
theorem uCCf {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 /\ 14336<=y)) :
 107*db+107*dp<=107*uDegree x-107*yDegree x-63*qDegree x+66*(x 4+x 5)-129*x 6-672*(1)+32*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+2*fund := by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u68 2 (uB9G (by omega))
  simp only[EdgeRate70.due,u68] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cap ds
  linear_combination cap + (107) * acct.ir - (107) * acct.ie - (63) * acct.ig + (66) * acct.ii - (129) * acct.iv + (42) * ds + (8) * acct.ic + bcap + (2) * refund
theorem uCCg {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=128 /\ 256<=y /\ y<=8192 /\ 5*m<=400+2*y)) :
 56*db+55*dp<=(x 10/2)+54*uDegree x-51*yDegree x-33*qDegree x+44*(x 4+x 5)-67*x 6-704*(1)+47*((400+2*yDegree x)/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund := by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u69 1 (uB9H (by omega))
  simp only[EdgeRate70.due,u69] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  push_cast at cap ds
  linear_combination cap + (1/2) * acct.ik + (54) * acct.ir - (51) * acct.ie - (33) * acct.ig + (44) * acct.ii - (67) * acct.iv + (22) * ds + (47/5) * fee + (94/5) * yd + (17/4) * acct.ic + (1/2) * bcap + refund
theorem uCCW {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=256 /\ 512<=y /\ y<=3584 /\ 3*m<=0+1*y)) :
 51*db+50*dp<=(x 10/2)+49*uDegree x-43*yDegree x-30*qDegree x+40*(x 4+x 5)-61*x 6-1280*(1)+26*(yDegree x/3)+15*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund /\
 6140*db+5424*dp<=716*(x 10/2)+4708*uDegree x-4708*yDegree x-3222*qDegree x+716*(x 4+x 5)-4708*x 6-137472*(1)+4708*(yDegree x/3)+1611*((x 18-x 19)/2+yDegree x/4)+358*((6*(x 18-x 19)+yDegree x)/8) := by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 refine ⟨?_ ,?_ ⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6q 1 (uB80 (by omega))
  simp only[EdgeRate70.due,u6q] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at cap ds
  linear_combination cap + (1/2) * acct.ik + (49) * acct.ir - (43) * acct.ie - (30) * acct.ig + (40) * acct.ii - (61) * acct.iv + (20) * ds + (26/3) * fee + (26/3) * yd + (15/4) * acct.ic + (3/8) * bcap + refund
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6r 0 (uB81 (by omega))
  simp only[EdgeRate70.due,u6r] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at cap ds
  linear_combination cap + (358) * acct.ik + (4708) * acct.ir - (4708) * acct.ie - (3222) * acct.ig + (716) * acct.ii - (4708) * acct.iv + (2148) * ds + (4708/3) * fee + (4708/3) * yd + (1611/4) * acct.ic + (179/4) * bcap
theorem uCCY {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=512 /\ 1024<=y /\ y<=3072 /\ 8*m<=y-1016)) :
 45*db+45*dp<=45*uDegree x-36*yDegree x-27*qDegree x+18*(x 4+x 5)-55*x 6-2304*(1)+9*((yDegree x-1016)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund := by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6t 1 (uB83 (by omega))
  simp only[EdgeRate70.due,u6t] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  push_cast at cap ds
  linear_combination cap + (45) * acct.ir - (36) * acct.ie - (27) * acct.ig + (18) * acct.ii - (55) * acct.iv + (18) * ds + (9/8) * fee + (9/8) * yd + (7/2) * acct.ic + (3/8) * bcap + refund
theorem uCCZ {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=512 /\ 4096<=y)) :
 50*db+50*dp<=50*uDegree x-30*yDegree x-30*qDegree x+20*(x 4+x 5)-56*x 6-2560*(1)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund := by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6u 1 (uB84 (by omega))
  simp only[EdgeRate70.due,u6u] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  push_cast at cap ds
  linear_combination cap + (50) * acct.ir - (30) * acct.ie - (30) * acct.ig + (20) * acct.ii - (56) * acct.iv + (20) * ds + (15/4) * acct.ic + (1/2) * bcap + refund
theorem uCCa {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=1024 /\ 2048<=y /\ y<=2048 /\ 1*m<=1+0*y)) :
 35*db+35*dp<=35*uDegree x-33*yDegree x-21*qDegree x-43*x 6-3584*(1)+26*(1)+11*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+fund := by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6v 1 (uB85 (by omega))
  simp only[EdgeRate70.due,u6v] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  push_cast at cap ds
  linear_combination cap + (35) * acct.ir - (33) * acct.ie - (21) * acct.ig - (43) * acct.iv + (14) * ds + (26) * fee + (11/4) * acct.ic + (1/4) * bcap + refund
theorem uCCX {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=256 /\ 4096<=y)) :
 70564*db+62376*dp<=8188*(x 10/2)+54188*uDegree x-62376*yDegree x-36846*qDegree x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+yDegree x/4)+4094*((6*(x 18-x 19)+yDegree x)/8) := by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at fee
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,acct,dn,bcap,refund,pay⟩:=ac.due72 u6s 0 (uB82 (by omega))
  simp only[EdgeRate70.due,u6s] at pay
  have cap:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at cap ds
  linear_combination cap + (4094) * acct.ik + (54188) * acct.ir - (62376) * acct.ie - (36846) * acct.ig + (81699) * acct.ii - (124752) * acct.iv + (24564) * ds + (18423/4) * acct.ic + (2047/4) * bcap
end ProximityPrize.SubmissionBinaryLower.T60

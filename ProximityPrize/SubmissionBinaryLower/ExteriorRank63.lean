import ProximityPrize.SubmissionBinaryLower.ExteriorCoordinates63
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Rank63
open Polynomial B6444Field B6407SeedResidue B6445Zero Coordinates63
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

private theorem three (x y z:F[X])
    (xy:x≠0 → y≠0 → x.natDegree≠y.natDegree)
    (xz:x≠0 → z≠0 → x.natDegree≠z.natDegree)
    (yz:y≠0 → z≠0 → y.natDegree≠z.natDegree)
    (eq:x+y+z=0):x=0 ∧ y=0 ∧ z=0:=by
  have s:x+y=0:=by
    by_contra ns
    have nz:z≠0:=by intro h;rw[h,add_zero] at eq;exact ns eq
    have d:(x+y).natDegree=z.natDegree:=by
      rw[eq_neg_of_add_eq_zero_left eq,natDegree_neg]
    by_cases nx:x=0
    · rw[nx,zero_add] at ns d
      exact yz ns nz d
    by_cases ny:y=0
    · rw[ny,add_zero] at d
      exact xz nx nz d
    rcases lt_or_gt_of_ne (xy nx ny) with l|r
    · rw[natDegree_add_eq_right_of_natDegree_lt l] at d
      exact yz ny nz d
    rw[natDegree_add_eq_left_of_natDegree_lt r] at d
    exact xz nx nz d
  rw[s,zero_add] at eq
  have xz0:x=0:=by
    by_contra nx
    have ny:y≠0:=by intro h;rw[h,add_zero] at s;exact nx s
    exact xy nx ny (by rw[eq_neg_of_add_eq_zero_left s,natDegree_neg])
  rw[xz0,zero_add] at s
  exact ⟨xz0,s,eq⟩

def Exceptional (d t:ℕ):Prop:=t=d+4 ∨ (d+8≤t ∧ 8∣t-d)

private theorem split_rank {L e V W A B D:F[X]}
    (ok:Good L 16 16) (en:e≠0) (vn:V≠0) (wn:W≠0)
    {t:ℕ} (dv:V.natDegree=e.natDegree+max 8 (t-e.natDegree))
    (dw:(t≤e.natDegree+2 ∧ 2*e.natDegree<W.natDegree ∧ W.natDegree≤2*e.natDegree+4) ∨
        (e.natDegree+2<t ∧ W.natDegree=2*t))
    (generic:¬Exceptional e.natDegree t)
    (af:Fits L 15 A) (bf:Fits L 15 B) (df:Fits L 15 D)
    (h:e^2*A+V*e*B+W*D=0):A=0 ∧ B=0 ∧ D=0:=by
  have ac:=fits_degree ok af
  have bc:=fits_degree ok bf
  have dc:=fits_degree ok df
  unfold Exceptional at generic
  have ax (n:e^2*A≠0):(e^2*A).natDegree=2*e.natDegree+A.natDegree:=by
    rw[natDegree_mul (pow_ne_zero 2 en) (mul_ne_zero_iff.mp n).2,natDegree_pow]
  have bx (n:V*e*B≠0):(V*e*B).natDegree=V.natDegree+e.natDegree+B.natDegree:=by
    rw[natDegree_mul (mul_ne_zero vn en) (mul_ne_zero_iff.mp n).2,natDegree_mul vn en]
  have dx (n:W*D≠0):(W*D).natDegree=W.natDegree+D.natDegree:=by
    rw[natDegree_mul wn (mul_ne_zero_iff.mp n).2]
  obtain ⟨aa,bb,dd⟩:=three (e^2*A) (V*e*B) (W*D)
    (by intro x y;rw[ax x,bx y];omega)
    (by intro x y;rw[ax x,dx y];omega)
    (by intro x y;rw[bx x,dx y];omega) h
  exact ⟨(mul_eq_zero.mp aa).resolve_left (pow_ne_zero 2 en),
    (mul_eq_zero.mp bb).resolve_left (mul_ne_zero vn en),(mul_eq_zero.mp dd).resolve_left wn⟩

theorem corrected [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]}
    {T r:F[X]} (en:e≠0) (tf:Fits (linear η low6) 4 T) (step:r=p+e*T)
    (generic:¬Exceptional e.natDegree p.natDegree):
    Shift63.Independent e (e*linear η high6+r) (linear η low6):=by
  obtain ⟨ok,V₀,W₀,Zₓ,U,z,v₀,w₀,zf,uf,h1,h2,q,dq,hq⟩:=data63 η
  let V:=e*V₀+p
  let W:=e^2*W₀+p^2-C z*p*e
  have dv:V.natDegree=e.natDegree+max 8 (p.natDegree-e.natDegree):=by
    have n:V₀≠0:=by intro h;rw[h,natDegree_zero] at v₀;omega
    have d:=natDegree_mul en n
    unfold V
    unfold Exceptional at generic
    by_cases sm:p.natDegree<e.natDegree+8
    · rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
    rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
  have dw:(p.natDegree≤e.natDegree+2 ∧ 2*e.natDegree<W.natDegree ∧ W.natDegree≤2*e.natDegree+4) ∨
        (e.natDegree+2<p.natDegree ∧ W.natDegree=2*p.natDegree):=by
    let x:=p+e*q
    let y:=W₀+q^2+C z*q
    have ny:y≠0:=by intro h;change y.natDegree=1 at hq;rw[h,natDegree_zero] at hq;omega
    have id:W=e^2*y+x^2-C z*x*e:=by
      unfold W x y
      rw[add_pow_char _ _ 2,mul_pow]
      linear_combination -(e^2*q^2)*CharTwo.two_eq_zero (R:=F[X])
    have d0:=natDegree_mul (pow_ne_zero 2 en) ny
    change y.natDegree=1 at hq
    rw[natDegree_pow,hq] at d0
    have d1:=natDegree_pow x 2
    have d2:=natDegree_mul_le (p:=C z*x) (q:=e)
    have d3:=natDegree_C_mul_le z x
    have d4:=natDegree_mul_le (p:=e) (q:=q)
    have d5:x.natDegree≤max p.natDegree (e*q).natDegree:=natDegree_add_le _ _
    have dx:e.natDegree+2<p.natDegree → x.natDegree=p.natDegree:=by
      intro le
      exact natDegree_add_eq_left_of_natDegree_lt (by omega)
    have lead:(e^2*y+x^2).natDegree=max (2*e.natDegree+1) (2*x.natDegree):=by
      by_cases sm:x.natDegree≤e.natDegree
      · rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
      rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
    rw[id,natDegree_sub_eq_left_of_natDegree_lt (by omega),lead]
    by_cases le:e.natDegree+2<p.natDegree
    · have := dx le
      omega
    omega
  have vn:V≠0:=by intro h;rw[h,natDegree_zero] at dv;omega
  have wn:W≠0:=by intro h;rw[h,natDegree_zero] at dw;omega
  have zf':Fits (linear η low6) 8 (Zₓ+T):=addF zf (widen tf (by decide))
  have uf':Fits (linear η low6) 8 (U+T^2):=addF uf (by rw[pow_two];exact mulF tf tf)
  have rv:e*linear η high6+r=V+(Zₓ+T)*e:=by unfold V;rw[step,h1];ring
  have rw2:(e*linear η high6+r)^2=W+C z*(V*e)+(U+T^2)*e^2:=by
    unfold V W
    rw[step,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,mul_pow,h2]
    ring
  intro a b d eq
  let L:=linear η low6
  let A:=Shift63.eight L a
  let B:=Shift63.eight L b
  let D:=Shift63.eight L d
  have af:Fits L 7 A:=fits_eight L a
  have bf:Fits L 7 B:=fits_eight L b
  have df:Fits L 7 D:=fits_eight L d
  have a0:Fits L 15 (A+(Zₓ+T)*B+(U+T^2)*D):=
    addF (addF (widen af (by decide)) (mulF zf' bf)) (mulF uf' df)
  have b0:Fits L 15 (B+C z*D):=
    addF (widen bf (by decide)) (mulF (constF L z 8) df)
  have q:e^2*(A+(Zₓ+T)*B+(U+T^2)*D)+V*e*(B+C z*D)+W*D=0:=by
    change e^2*A+((e*linear η high6+r)*e)*B+(e*linear η high6+r)^2*D=0 at eq
    rw[rw2,rv] at eq
    linear_combination eq
  obtain ⟨aa,bb,dd⟩:=split_rank ok en vn wn dv dw generic a0 b0 (widen df (by decide)) q
  rw[dd,mul_zero,add_zero] at bb
  rw[bb,dd,mul_zero,mul_zero,add_zero,add_zero] at aa
  exact ⟨zero_eight ok a aa,zero_eight ok b bb,zero_eight ok d dd⟩

theorem independent [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]}
    (en:e≠0) (generic:¬Exceptional e.natDegree p.natDegree):
    Shift63.Independent e (e*linear η high6+p) (linear η low6):=by
  exact corrected η (p:=p) (T:=0) en ⟨0,by simp,by simp⟩ (by simp) generic

def Tail32 (η:BF64 →+* F) (e p:F[X]):Prop:=
 p.natDegree=e.natDegree+32 → ∃ T:F[X],Fits (linear η low6) 4 T ∧
   ((p-e*T).natDegree=e.natDegree+4 ∨
    (p-e*T).natDegree=e.natDegree+8 ∨
    (p-e*T).natDegree=e.natDegree+16 ∨
    (p-e*T).natDegree=e.natDegree+24)

theorem tail32 [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0)
    (dep:¬Shift63.Independent e (e*linear η high6+p) (linear η low6)):Tail32 η e p:=by
  intro top
  obtain ⟨Q,fq,dq⟩:=degree32 η
  have qn:Q≠0:=by intro z;rw[z,natDegree_zero] at dq;omega
  have dn:(e*Q).natDegree=p.natDegree:=by rw[natDegree_mul en qn,dq,top]
  let c:=p.leadingCoeff/(e*Q).leadingCoeff
  let T:=C c*Q
  have tf:Fits (linear η low6) 4 T:=mulF (constF _ c 0) fq
  have id:e*T=C c*(e*Q):=by unfold T;ring
  have nc:(e*Q).leadingCoeff≠0:=leadingCoeff_ne_zero.mpr (mul_ne_zero en qn)
  have eq:(p-e*T).coeff p.natDegree=0:=by
    have h:(e*Q).coeff p.natDegree=(e*Q).leadingCoeff:=by rw[←dn];rfl
    rw[id,coeff_sub,coeff_C_mul,h]
    exact sub_eq_zero.mpr (div_mul_cancel₀ p.leadingCoeff nc).symm
  have drop:(p-e*T).natDegree<p.natDegree:=by
    have le:(e*T).natDegree≤p.natDegree:=by rw[id];exact (natDegree_C_mul_le _ _).trans dn.le
    have d:=natDegree_sub_le p (e*T)
    by_contra! ge
    have same:p.natDegree=(p-e*T).natDegree:=by omega
    have zero:p-e*T=0:=by
      rw[same] at eq
      exact leadingCoeff_eq_zero.mp eq
    rw[zero,natDegree_zero] at ge
    omega
  have bad:Exceptional e.natDegree (p-e*T).natDegree:=by
    by_contra no
    exact dep (corrected η (p:=p-e*T) (r:=p) en tf (by rw[sub_add_cancel]) no)
  refine ⟨T,tf,?_⟩
  unfold Exceptional at bad
  rcases bad with h|⟨h,k,eqk⟩ <;> omega


private def Low (k:ℕ) (x:F[X]):Prop:=x=0 ∨ x.natDegree<k

private theorem low_sub {k:ℕ} {x y:F[X]} (a:Low k x) (b:Low k y):Low k (x-y):=by
  by_cases z:k=0
  · have hx:x=0:=a.resolve_right (by omega)
    have hy:y=0:=b.resolve_right (by omega)
    exact Or.inl (by rw[hx,hy,sub_zero])
  have nx:x.natDegree<k:=by rcases a with rfl|u;rw[natDegree_zero];omega;exact u
  have ny:y.natDegree<k:=by rcases b with rfl|u;rw[natDegree_zero];omega;exact u
  exact Or.inr ((natDegree_sub_le _ _).trans_lt (max_lt nx ny))

private theorem low_scale {k:ℕ} {x:F[X]} (c:F) (h:Low k x):Low k (C c*x):=by
  rcases h with rfl|d
  · exact Or.inl (mul_zero _)
  exact Or.inr ((natDegree_C_mul_le _ _).trans_lt d)

private theorem step_degree {k:ℕ} (pos:0<k) {x y t:F[X]} (dx:2*k ∣ x.natDegree)
    (dy:2*k ∣ y.natDegree) (dt:t.natDegree=k):
    k ∣ (x+t*y).natDegree ∧
    ∀ m:ℕ,(x+t*y).natDegree≤m → x.natDegree≤m ∧ Low m y:=by
  have a:=dvd_trans (dvd_mul_left k 2) dx
  have b:=dvd_trans (dvd_mul_left k 2) dy
  by_cases ny:y=0
  · rw[ny,mul_zero,add_zero]
    exact ⟨a,fun _ h=>⟨h,Or.inl rfl⟩⟩
  have tn:t≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
  have d:(t*y).natDegree=k+y.natDegree:=by rw[natDegree_mul tn ny,dt]
  have ne:x.natDegree≠(t*y).natDegree:=by
    intro eq
    rw[eq,d] at dx
    have bad:2*k∣k:=(Nat.dvd_add_iff_left dy).mpr dx
    exact (Nat.not_dvd_of_pos_of_lt pos (show k<2*k by omega)) bad
  rcases lt_or_gt_of_ne ne with l|r
  · rw[natDegree_add_eq_right_of_natDegree_lt l]
    exact ⟨by rw[d];exact dvd_add (dvd_refl _) b,fun _ h=>⟨by omega,Or.inr (by omega)⟩⟩
  rw[natDegree_add_eq_left_of_natDegree_lt r]
  exact ⟨a,fun _ h=>⟨h,Or.inr (by omega)⟩⟩

private theorem columns [IsAlgClosed F] {L e a V W Yₓ T A B D b d:F[X]} (en:e≠0)
    (da:a.natDegree≤e.natDegree) (ok:Good L 16 16)
    (dv:V.natDegree=8) (dw:W.natDegree=4) (dy:Yₓ.natDegree=2) (dt:T.natDegree=1)
    (af:Fits L 15 A) (bf:Fits L 7 B) (df:Fits L 7 D)
    (u:Fits L 7 b) (v:Fits L 7 d) (c₁ c₂ c₃ c₄ c₅ c₆:F)
    (h:e^2*(A+V*(B+C c₁*D+C c₂*b+C c₄*d)+W*(D+C c₃*b+C c₅*d)+Yₓ*(b+C c₆*d)+T*d)
       +(a*e*B+a^2*D)=0):B=0 ∧ D=0:=by
  let m:=max B.natDegree D.natDegree
  let I:=B+C c₁*D+C c₂*b+C c₄*d
  let J:=D+C c₃*b+C c₅*d
  let K:=b+C c₆*d
  let P:=A+V*I+W*J+Yₓ*K+T*d
  have limit:P.natDegree≤m:=by
    by_cases nz:P=0
    · rw[nz,natDegree_zero];omega
    change e^2*P+(a*e*B+a^2*D)=0 at h
    have bound:(e^2*P).natDegree≤max (a*e*B).natDegree (a^2*D).natDegree:=by
      rw[eq_neg_of_add_eq_zero_left h,natDegree_neg]
      exact natDegree_add_le _ _
    have n:=natDegree_mul_le (p:=a) (q:=e)
    have j:=natDegree_mul_le (p:=a*e) (q:=B)
    have l:=natDegree_mul_le (p:=a^2) (q:=D)
    rw[natDegree_pow] at l
    rw[natDegree_mul (pow_ne_zero 2 en) nz,natDegree_pow] at bound
    unfold m
    omega
  have field (c:F) {x:F[X]} (r:Fits L 7 x):Fits L 7 (C c*x):=mulF (constF L c 0) r
  have fi:Fits L 7 I:=addF (addF (addF bf (field _ df)) (field _ u)) (field _ v)
  have fj:Fits L 7 J:=addF (addF df (field _ u)) (field _ v)
  have fk:Fits L 7 K:=addF u (field _ v)
  have d16 {x:F[X]} (r:Fits L 7 x):16 ∣ x.natDegree:=fits_degree ok (widen r (by decide))
  have first:=step_degree (k:=8) (by decide) (fits_degree ok af) (d16 fi) dv
  have second:=step_degree (k:=4) (by decide) first.1 (dvd_trans (by decide:8 ∣ 16) (d16 fj)) dw
  have third:=step_degree (k:=2) (by decide) second.1 (dvd_trans (by decide:4 ∣ 16) (d16 fk)) dy
  have fourth:=step_degree (k:=1) (by decide) third.1 (dvd_trans (by decide:2 ∣ 16) (d16 v)) dt
  obtain ⟨p3,ld⟩:=fourth.2 m limit
  obtain ⟨p2,lk⟩:=third.2 m p3
  obtain ⟨p1,lj⟩:=second.2 m p2
  have li:=(first.2 m p1).2
  have lb:Low m b:=by
    have r:=low_sub lk (low_scale c₆ ld)
    unfold K at r
    rwa[add_sub_cancel_right] at r
  have lD:Low m D:=by
    have r:=low_sub (low_sub lj (low_scale c₅ ld)) (low_scale c₃ lb)
    unfold J at r
    rwa[add_sub_cancel_right,add_sub_cancel_right] at r
  have lB:Low m B:=by
    have r:=low_sub (low_sub (low_sub li (low_scale c₄ ld)) (low_scale c₂ lb)) (low_scale c₁ lD)
    unfold I at r
    rwa[add_sub_cancel_right,add_sub_cancel_right,add_sub_cancel_right] at r
  unfold Low m at lD lB
  rcases lB with bz|bl <;> rcases lD with dz|dl
  · exact ⟨bz,dz⟩
  · rw[bz,natDegree_zero] at dl;omega
  · rw[dz,natDegree_zero] at bl;omega
  · omega


theorem proper [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0) (c:F)
    (da:(p-C c*(e*linear η Narrow61.top61)).natDegree≤e.natDegree):
    Shift63.Independent e (e*linear η high6+p) (linear η low6):=by
  have ok:=(data63 η).1
  obtain ⟨V,W,Yₓ,T,U₀,U₁,U₂,U₃,c₁,c₂,c₃,c₄,c₅,c₆,dv,dw,dy,dt,u₀,u₁,u₂,u₃,h₀,h₁,h₂,h₃⟩:=
    four_rows η
  let L:=linear η low6
  let a:=p-C c*(e*linear η Narrow61.top61)
  change a.natDegree≤e.natDegree at da
  have shift:e*linear η high6+p=e*(linear η high6+C c*linear η Narrow61.top61)+a:=by
    unfold a;ring
  have sq:(e*linear η high6+p)^2=
      e^2*((linear η high6)^2+C (c^2)*(linear η Narrow61.top61)^2)+a^2:=by
    rw[shift,add_pow_char _ _ 2,mul_pow,add_pow_char _ _ 2,mul_pow,map_pow]
  intro u v w eq
  let A:=Shift63.eight L u
  let B:=Shift63.eight L v
  let D:=Shift63.eight L w
  let b:=C c*B
  let d:=C (c^2)*D
  let R:=A+U₀*B+U₁*D+U₂*b+U₃*d
  have af:Fits L 7 A:=fits_eight L u
  have bf:Fits L 7 B:=fits_eight L v
  have df:Fits L 7 D:=fits_eight L w
  have ub:Fits L 7 b:=mulF (constF L c 0) bf
  have ud:Fits L 7 d:=mulF (constF L (c^2) 0) df
  have rf:Fits L 15 R:=addF (addF (addF (addF (widen af (by decide)) (mulF u₀ bf))
    (mulF u₁ df)) (mulF u₂ ub)) (mulF u₃ ud)
  change e^2*A+((e*linear η high6+p)*e)*B+(e*linear η high6+p)^2*D=0 at eq
  have id:=eq
  rw[sq,shift,h₁,h₃,h₀,h₂] at id
  obtain ⟨bz,dz⟩:=columns en da ok dv dw dy dt rf bf df ub ud c₁ c₂ c₃ c₄ c₅ c₆ (by
    unfold R b d
    linear_combination id)
  rw[bz,dz,mul_zero,mul_zero,add_zero,add_zero] at eq
  have az:=(mul_eq_zero.mp eq).resolve_left (pow_ne_zero 2 en)
  exact ⟨zero_eight ok u az,zero_eight ok v bz,zero_eight ok w dz⟩


private theorem cancel_same {p Q:F[X]} (dn:Q.natDegree=p.natDegree) (pos:0<p.natDegree):
    ∃ c:F,(p-C c*Q).natDegree<p.natDegree:=by
  have qn:Q≠0:=by intro h;rw[h,natDegree_zero] at dn;omega
  let c:=p.leadingCoeff/Q.leadingCoeff
  have nc:Q.leadingCoeff≠0:=leadingCoeff_ne_zero.mpr qn
  have eq:(p-C c*Q).coeff p.natDegree=0:=by
    have h:Q.coeff p.natDegree=Q.leadingCoeff:=by rw[←dn];rfl
    rw[coeff_sub,coeff_C_mul,h]
    exact sub_eq_zero.mpr (div_mul_cancel₀ p.leadingCoeff nc).symm
  have le:(C c*Q).natDegree≤p.natDegree:=(natDegree_C_mul_le _ _).trans dn.le
  have d:=natDegree_sub_le p (C c*Q)
  refine ⟨c,?_⟩
  by_contra! ge
  have same:p.natDegree=(p-C c*Q).natDegree:=by omega
  have zero:p-C c*Q=0:=by
    rw[same] at eq
    exact leadingCoeff_eq_zero.mp eq
  rw[zero,natDegree_zero] at ge
  omega


theorem sparse_scale {P:F[X]} (c:F) (h:Sparse P):Sparse (C c*P):=by
  intro i hi ne
  rw[coeff_C_mul] at ne
  exact h i hi (right_ne_zero_of_mul ne)

private theorem halve [IsAlgClosed F] {L x:F[X]} (n:ℕ)
    (p:Pivot L (2^(n+1))) (s:Sparse x) (d:x.natDegree≤2^(n+1)):
    ∃ y z:F[X],Sparse y ∧ y.natDegree≤2^n ∧ Fits L 8 z ∧ x=y+z:=by
  have half {a:F[X]} (sp:Sparse a) (da:a.natDegree<2^(n+1)):a.natDegree≤2^n:=by
    by_contra! big
    have nz:a≠0:=by intro h;rw[h,natDegree_zero] at big;omega
    exact power_gap n _ big da (sp _ (by omega) (leadingCoeff_ne_zero.mpr nz))
  rcases d.eq_or_lt with same|lower
  · obtain ⟨T,dt,st,ft⟩:=p
    obtain ⟨c,lt⟩:=cancel_same (dt.trans same.symm) (by rw[same];positivity)
    have a:Sparse (x-C c*T):=by rw[CharTwo.sub_eq_add];exact s.add (sparse_scale c st)
    exact ⟨_,_,a,half a (lt.trans_eq same),mulF (constF L c 0) ft,(sub_add_cancel ..).symm⟩
  exact ⟨x,0,s,half s lower,⟨0,by simp,by simp⟩,(add_zero _).symm⟩

private theorem shrink [IsAlgClosed F] (η:BF64 →+* F) {x:F[X]} (sp:Sparse x)
    (cap:x.natDegree≤256):
    ∃ y z:F[X],Sparse y ∧ y.natDegree≤8 ∧ Fits (linear η low6) 8 z ∧ x=y+z:=by
  obtain ⟨t8,t7,t6,t5,t4⟩:=pivots η
  obtain ⟨x₁,a,j,k,fa,e₁⟩:=halve 7 t8 sp cap
  obtain ⟨x₂,b,l,m,fb,e₂⟩:=halve 6 t7 j k
  obtain ⟨x₃,c,n,o,fc,e₃⟩:=halve 5 t6 l m
  obtain ⟨x₄,d,u,v,fd,e₄⟩:=halve 4 t5 n o
  obtain ⟨x₅,e,w,y,fe,e₅⟩:=halve 3 t4 u v
  exact ⟨x₅,_,w,y,addF (addF (addF (addF fe fd) fc) fb) fa,by
    rw[e₁,e₂,e₃,e₄,e₅];ring⟩

private theorem reduced [IsAlgClosed F] (η:BF64 →+* F) {Q:F[X]} (sp:Sparse Q) (d:Q.natDegree≤32):
    ∃ (V W Zₓ U:F[X]),∃ c:F,Sparse V ∧ V.natDegree≤8 ∧ Sparse W ∧ W.natDegree≤8 ∧
      (V.natDegree=8 → W.natDegree<8) ∧ Fits (linear η low6) 8 Zₓ ∧ Fits (linear η low6) 8 U ∧
      linear η high6+Q=V+Zₓ ∧ (linear η high6+Q)^2=W+C c*V+U:=by
  let T:=linear η Narrow61.top61
  let X₀:=linear η Narrow61.base61+Q
  have bx:X₀.natDegree≤128:=(natDegree_add_le _ _).trans (max_le
    (linear_degree_le η Narrow61.base61 7 (by decide)) (by omega))
  have sx:Sparse X₀:=(sparse_linear _ _).add sp
  have h:linear η high6+Q=X₀+T^256:=by unfold X₀ T;rw[Narrow61.split61];ring
  obtain ⟨V,Zₓ,sv,dv,zf,v⟩:=shrink η sx (by omega)
  obtain ⟨Yₓ,D,sy,dy,df,y⟩:=shrink η (x:=X₀^2) (sx.twist 1) (by rw[natDegree_pow];omega)
  obtain ⟨c,lt⟩:∃ c:F,(Yₓ-C c*V).natDegree≤8 ∧ (V.natDegree=8 → (Yₓ-C c*V).natDegree<8):=by
    by_cases same:V.natDegree=8 ∧ Yₓ.natDegree=8
    · obtain ⟨c,dc⟩:=cancel_same (same.1.trans same.2.symm) (by omega)
      exact ⟨c,by omega,by omega⟩
    exact ⟨0,by rw[map_zero,zero_mul,sub_zero];exact dy,
      by rw[map_zero,zero_mul,sub_zero];omega⟩
  have sq:Sparse (Yₓ-C c*V):=by rw[CharTwo.sub_eq_add];exact sy.add (sparse_scale c sv)
  have pow (p:F[X]):Fits (linear η low6) 8 (p^256):=by
    refine ⟨C p,by rw[natDegree_C];omega,?_⟩
    unfold value
    rw[coe_eval₂RingHom,eval₂_C]
    rfl
  refine ⟨V,Yₓ-C c*V,_,_,c,sv,dv,sq,lt.1,lt.2,addF zf (pow T),addF df (pow (T^2)),?_,?_⟩
  · rw[h,v,add_assoc]
  rw[h,add_pow_char _ _ 2,y,sub_add_cancel,←pow_mul,←pow_mul]
  ring

private theorem sparse_deg {t:F[X]} (s:Sparse t) (d:t.natDegree≤8):
    t.natDegree≤2 ∨ t.natDegree=4 ∨ t.natDegree=8:=by
  by_cases lo:t.natDegree≤2
  · exact Or.inl lo
  have nz:t≠0:=by intro h;rw[h,natDegree_zero] at lo;omega
  have u:=s t.natDegree (by omega) (leadingCoeff_ne_zero.mpr nz)
  have a:t.natDegree<4 → False:=fun h=>power_gap 1 _ (by omega) h u
  have b:4<t.natDegree → t.natDegree<8 → False:=fun l h=>power_gap 2 _ l h u
  right
  rcases lt_trichotomy t.natDegree 4 with h|h|h
  · exact (a h).elim
  · exact Or.inl h
  · exact Or.inr (le_antisymm d (le_of_not_gt (b h)))
private theorem split_sparse {L e V W A B D:F[X]}
    (ok:Good L 16 16) (en:e≠0) (vn:V≠0) (wn:W≠0)
    {j v w:ℕ} (dv:V.natDegree=e.natDegree+max v j)
    (dw:W.natDegree=2*e.natDegree+max w (2*j))
    (sv:v≤2 ∨ v=4 ∨ v=8) (sw:w≤2 ∨ w=4 ∨ w=8) (sep:v=8 → w<8)
    (odd:j=3 ∨ (5≤j ∧ j≤7) ∨ (9≤j ∧ j≤15))
    (af:Fits L 15 A) (bf:Fits L 15 B) (df:Fits L 15 D)
    (h:e^2*A+V*e*B+W*D=0):A=0 ∧ B=0 ∧ D=0:=by
  have ac:=fits_degree ok af
  have bc:=fits_degree ok bf
  have dc:=fits_degree ok df
  have ax (n:e^2*A≠0):(e^2*A).natDegree=2*e.natDegree+A.natDegree:=by
    rw[natDegree_mul (pow_ne_zero 2 en) (mul_ne_zero_iff.mp n).2,natDegree_pow]
  have bx (n:V*e*B≠0):(V*e*B).natDegree=V.natDegree+e.natDegree+B.natDegree:=by
    rw[natDegree_mul (mul_ne_zero vn en) (mul_ne_zero_iff.mp n).2,natDegree_mul vn en]
  have dx (n:W*D≠0):(W*D).natDegree=W.natDegree+D.natDegree:=by
    rw[natDegree_mul wn (mul_ne_zero_iff.mp n).2]
  obtain ⟨aa,bb,dd⟩:=three (e^2*A) (V*e*B) (W*D)
    (by intro x y;rw[ax x,bx y];omega)
    (by intro x y;rw[ax x,dx y];omega)
    (by intro x y;rw[bx x,dx y];omega) h
  exact ⟨(mul_eq_zero.mp aa).resolve_left (pow_ne_zero 2 en),
    (mul_eq_zero.mp bb).resolve_left (mul_ne_zero vn en),(mul_eq_zero.mp dd).resolve_left wn⟩


private theorem nonpower [IsAlgClosed F] (η:BF64 →+* F) {e p Q r:F[X]} (en:e≠0)
    (sp:Sparse Q) (cap:Q.natDegree≤32) (pr:p=Q*e+r)
    {j:ℕ} (dr:r.natDegree=e.natDegree+j)
    (odd:j=3 ∨ (5≤j ∧ j≤7) ∨ (9≤j ∧ j≤15)):
    Shift63.Independent e (e*linear η high6+p) (linear η low6):=by
  have ok:=(data63 η).1
  obtain ⟨V₀,W₀,Zₓ,U,c,sv,dv,sw,dw,sep,zf,uf,h1,h2⟩:=reduced η sp cap
  have v:=sparse_deg sv dv
  have w:=sparse_deg sw dw
  let V:=e*V₀+r
  let W:=e^2*W₀+r^2-C c*r*e
  have vn:V.natDegree=e.natDegree+max V₀.natDegree j:=by
    unfold V
    by_cases nt:V₀=0
    · rw[nt,mul_zero,zero_add,natDegree_zero];omega
    have a:=natDegree_mul en nt
    by_cases high:V₀.natDegree<j
    · rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
    rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have wn:W.natDegree=2*e.natDegree+max W₀.natDegree (2*j):=by
    have dt:=natDegree_pow r 2
    have large:(e^2*W₀+r^2).natDegree=2*e.natDegree+max W₀.natDegree (2*j):=by
      by_cases nt:W₀=0
      · rw[nt,mul_zero,zero_add,natDegree_zero];omega
      have a:=natDegree_mul (pow_ne_zero 2 en) nt
      rw[natDegree_pow] at a
      by_cases high:W₀.natDegree<2*j
      · rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
      rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
    have d1:=natDegree_C_mul_le c r
    have d2:=natDegree_mul_le (p:=C c*r) (q:=e)
    unfold W
    rw[natDegree_sub_eq_left_of_natDegree_lt (by omega),large]
  have nv:V≠0:=by intro z;rw[z,natDegree_zero] at vn;omega
  have nw:W≠0:=by intro z;rw[z,natDegree_zero] at wn;omega
  have step:e*linear η high6+p=e*(linear η high6+Q)+r:=by rw[pr];ring
  have rv:e*linear η high6+p=V+Zₓ*e:=by unfold V;rw[step,h1];ring
  have rw2:(e*linear η high6+p)^2=W+C c*(V*e)+U*e^2:=by
    unfold V W
    rw[step,add_pow_char _ _ 2,mul_pow,h2]
    ring
  intro a b d eq
  let L:=linear η low6
  let A:=Shift63.eight L a
  let B:=Shift63.eight L b
  let D:=Shift63.eight L d
  have af:Fits L 7 A:=fits_eight L a
  have bf:Fits L 7 B:=fits_eight L b
  have df:Fits L 7 D:=fits_eight L d
  have a0:Fits L 15 (A+Zₓ*B+U*D):=
    addF (addF (widen af (by decide)) (mulF zf bf)) (mulF uf df)
  have b0:Fits L 15 (B+C c*D):=
    addF (widen bf (by decide)) (mulF (constF L c 8) df)
  have q:e^2*(A+Zₓ*B+U*D)+V*e*(B+C c*D)+W*D=0:=by
    change e^2*A+((e*linear η high6+p)*e)*B+(e*linear η high6+p)^2*D=0 at eq
    rw[rw2,rv] at eq
    linear_combination eq
  obtain ⟨aa,bb,dd⟩:=split_sparse ok en nv nw vn wn v w sep odd a0 b0 (widen df (by decide)) q
  rw[dd,mul_zero,add_zero] at bb
  rw[bb,dd,mul_zero,mul_zero,add_zero,add_zero] at aa
  exact ⟨zero_eight ok a aa,zero_eight ok b bb,zero_eight ok d dd⟩

def Normal (e p:F[X]) (k:ℕ):Prop:=
 ∃ Q r:F[X],Sparse Q ∧ AddPoly Q ∧ Q.natDegree≤32 ∧ p=Q*e+r ∧ r.natDegree≤e.natDegree+k

private theorem down [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0)
    (dep:¬Shift63.Independent e (e*linear η high6+p) (linear η low6))
    (n k:ℕ) (pos:0<n) (step:n=k+k ∨ (n=1 ∧ k=0)) (ix:∃ i:ℕ,n=2^i) (cap:n≤16)
    (u:Normal e p n):Normal e p k:=by
  obtain ⟨Q,r,sp,add,dq,pr,d⟩:=u
  obtain ⟨Yₓ,w,sy,ay,dy,py,dw⟩:∃ Yₓ w:F[X],Sparse Yₓ ∧ AddPoly Yₓ ∧ Yₓ.natDegree≤32 ∧
       p=Yₓ*e+w ∧ w.natDegree<e.natDegree+n:=by
    rcases d.eq_or_lt with eq|lt
    · have nx:(Polynomial.X:F[X])^n≠0:=pow_ne_zero _ X_ne_zero
      have dd:((Polynomial.X:F[X])^n*e).natDegree=r.natDegree:=by rw[natDegree_mul nx en,natDegree_X_pow,eq];omega
      obtain ⟨c,less⟩:=cancel_same dd (by omega)
      have sx:Sparse ((Polynomial.X:F[X])^n):=by
        obtain ⟨i,hi⟩:=ix
        rw[hi]
        exact (sparse_small (p:=(Polynomial.X:F[X])) (by rw[natDegree_X];decide)).twist i
      refine ⟨Q+C c*Polynomial.X^n,r-C c*(Polynomial.X^n*e),sp.add (sparse_scale c sx),?_,?_,?_,by omega⟩
      · intro R _ _ σ x y
        obtain ⟨i,hi⟩:=ix
        simp only [eval₂_add,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,add R σ x y,hi,add_pow_char_pow _ _ 2 i]
        ring
      · exact (natDegree_add_le _ _).trans (max_le dq ((natDegree_C_mul_le _ _).trans
          (by rw[natDegree_X_pow] <;> omega)))
      · rw[pr];ring
    exact ⟨Q,r,sp,add,dq,pr,lt⟩
  refine ⟨Yₓ,w,sy,ay,dy,py,?_⟩
  by_contra! extra
  let j:=w.natDegree-e.natDegree
  have eq:w.natDegree=e.natDegree+j:=by unfold j;omega
  have pows:n=1 ∨ n=2 ∨ n=4 ∨ n=8 ∨ n=16:=by
    obtain ⟨i,hi⟩:=ix
    have bound:i≤4:=by
      by_contra! big
      have h:(2:ℕ)^5≤2^i:=Nat.pow_le_pow_right (by decide) big
      omega
    interval_cases i <;> omega
  exact dep (nonpower η en sy dy py eq (by omega))

theorem normal [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0)
    (dep:¬Shift63.Independent e (e*linear η high6+p) (linear η low6))
    (u:Normal e p 16):Normal e p 0:=by
  have a:=down η en dep 16 8 (by decide) (by decide) ⟨4,rfl⟩ (by decide) u
  have b:=down η en dep 8 4 (by decide) (by decide) ⟨3,rfl⟩ (by decide) a
  have c:=down η en dep 4 2 (by decide) (by decide) ⟨2,rfl⟩ (by decide) b
  have d:=down η en dep 2 1 (by decide) (by decide) ⟨1,rfl⟩ (by decide) c
  exact down η en dep 1 0 (by decide) (by decide) ⟨0,rfl⟩ (by decide) d

theorem exceptional [IsAlgClosed F] {B J D:F[X]} {R:Finset F} {m ex v off ht:ℕ}
    (w:JetWindow63 B J D R m ex v off ht):
    ∃ (η:BF64 →+* F) (S:Source F) (p:F[X]), Split60 S η p ∧ Joint S R ∧
      3840≤S.U.natDegree ∧ S.U.natDegree≤17920 ∧ 2090+S.U.natDegree+m<4*R.card ∧
      256∣S.U.natDegree ∧ Exceptional S.e.natDegree p.natDegree:=by
  obtain ⟨η,S,p,f,joint,lo,hi,miss,dep⟩:=Shift63.dependent w
  have bad:Exceptional S.e.natDegree p.natDegree:=by
    by_contra no
    exact dep (independent η f.en no)
  refine ⟨η,S,p,f,joint,lo,hi,miss,?_,bad⟩
  have top:=f.top
  unfold Exceptional at bad
  omega
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Rank63

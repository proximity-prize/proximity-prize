import ProximityPrize.SubmissionLower.AnglePrimitive20
import ProximityPrize.SubmissionLower.Bilinear20
import ProximityPrize.SubmissionLower.CouponRoom20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3400000
set_option maxRecDepth 16000
section
namespace ahk.Geo.ahm.ahl.ahj
open Finset
/-- Time at which the next integer order strictly exceeds a rational quote. -/
def ahw(τ:ℕ)(r:ℚ):ℕ:=τ * ⌊r⌋₊
def waiting(τ n:ℕ)(r:ℚ):ℚ:=if n<ahw τ r then 1 else 0
def ahn(τ n:ℕ)(rho δ:ℚ):ℚ:=
 ∑j∈range 1024,(2*(j:ℚ)+1)*waiting τ n (rho*ahu j+δ)
def ahx(τ n:ℕ)(rho δ area edge:ℚ):ℚ:=
 area*ahn τ n rho δ+edge*waiting τ n (rho*ahu 0+δ/3)
theorem accepts{n τ:ℕ}{r:ℚ}(hτ:0<τ)(hn:ahw τ r≤n):
  r<((n/τ+1:ℕ):ℚ):=by
 have hi: ⌊r⌋₊ ≤ n/τ:=(Nat.le_div_iff_mul_le hτ).mpr (by
  simpa only[ahw,Nat.mul_comm] using hn)
 exact(Nat.lt_succ_floor r).trans_le (Nat.cast_le.mpr (Nat.succ_le_succ hi))
theorem ahs{τ n:ℕ}{rho δ:ℚ}(hτ:0<τ)
  (hρ:0≤rho)(hδ:δ<1):
  ∃l≤1024,rho*ahu l+δ<((n/τ+1:ℕ):ℚ) ∧
   ahn τ n rho δ=(l:ℚ)^2:=by
 classical
 let ahF (j:ℕ):Prop:=ahw τ (rho*ahu j+δ)≤n
 have tail:ahF 1024:=by
  have hf: ⌊δ⌋₊ = 0:=Nat.floor_eq_zero.mpr hδ
  simp only[ahF,tail_zero,mul_zero,zero_add,ahw,hf,mul_zero,Nat.zero_le]
 have existsUsable:∃j,ahF j:=⟨1024,tail⟩
 let l:=Nat.find existsUsable
 have hl:l≤1024:=Nat.find_min' existsUsable tail
 have good:ahF l:=Nat.find_spec existsUsable
 refine⟨l,hl,accepts hτ good,?_⟩
 have ahE (j:ℕ) (hj:j<1024):
   n<ahw τ (rho*ahu j+δ)↔j<l:=by
  constructor
  · intro hz
    by_contra! hd
    have hc:=mul_le_mul_of_nonneg_left (antitone hd hj.le) hρ
    have hn:ahF j:=by
     refine le_trans ?_ good
     unfold ahw
     exact Nat.mul_le_mul_left _ (Nat.floor_mono (by linarith only[hc]))
    omega
  · intro hjl
    exact lt_of_not_ge (Nat.find_min existsUsable hjl)
 have hs:((range 1024).filter (fun j=>n<ahw τ (rho*ahu j+δ)))=range l:=by
  ext j
  simp only[mem_filter,mem_range]
  constructor
  · exact fun h=>(ahE j h.1).mp h.2
  · exact fun h=>⟨h.trans_le hl,(ahE j (h.trans_le hl)).mpr h⟩
 unfold ahn
 simp only[waiting,mul_ite,mul_one,mul_zero,←sum_filter,hs,ahz]
theorem ahA{τ n:ℕ}{rho δ area edge:ℚ}(hτ:0<τ)
  (hρ:0≤rho)(hδ₀:0≤δ)(hδ:δ<1)
  (hA:0≤area)(hE:0≤edge):
  (rho*ahu 0+δ/3<((n/τ+1:ℕ):ℚ)∧0≤ahx τ n rho δ area edge) ∨
   ∃l:ℕ,0<l∧l≤1024∧rho*ahu l+δ<((n/τ+1:ℕ):ℚ) ∧
    area*(l:ℚ)^2+edge≤ahx τ n rho δ area edge:=by
 by_cases h:ahw τ (rho*ahu 0+δ/3)≤n
 · left
   refine⟨accepts hτ h,?_⟩
   unfold ahx ahn waiting
   have hn:∀a:ℚ,0≤(if n<ahw τ a then (1:ℚ) else 0):=by intro a;split<;>norm_num
   exact add_nonneg (mul_nonneg hA (sum_nonneg fun _ _=>mul_nonneg (by positivity) (hn _)))
    (mul_nonneg hE (hn _))
 · right
   obtain⟨l,hl,he,ad3⟩:=ahs hτ hρ hδ
   have hN:0<l:=by
    by_contra! hn
    have hlo:ahw τ (rho*ahu 0+δ/3)≤ahw τ (rho*ahu 0+δ):=by
     unfold ahw
     apply Nat.mul_le_mul_left
     apply Nat.floor_mono
     linarith
    have hu: ⌊rho*ahu 0+δ⌋₊ ≤ n/τ:=by
     have hx:rho*ahu 0+δ<(n/τ+1:ℕ):=by simpa only[Nat.eq_zero_of_le_zero hn] using he
     have hnn:=add_nonneg (mul_nonneg hρ (ahv 0)) hδ₀
     exact(Nat.floor_lt hnn).mpr hx |> Nat.le_of_lt_succ
    have hv:ahw τ (rho*ahu 0+δ)≤n:=by
     simpa only[ahw,Nat.mul_comm] using (Nat.le_div_iff_mul_le hτ).mp hu
    exact h (hlo.trans hv)
   refine⟨l,hN,hl,he,?_⟩
   unfold ahx
   rw[ad3,waiting,if_pos (lt_of_not_ge h),mul_one]
private theorem ahG(τ L U:ℕ)(a:ℚ):
  ∑n∈Ico L U,waiting τ n a=((min U (ahw τ a)-L:ℕ):ℚ):=by
 have h:((Ico L U).filter (fun n=>n<ahw τ a))=Ico L (min U (ahw τ a)):=by
  ext n
  simp only[mem_filter,mem_Ico,lt_min_iff]
  tauto
 unfold waiting
 rw[←sum_filter,h,sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one]
theorem aht{x lo hi:ℚ}(h:lo≤hi):
  max 0 (min hi x-lo)=max 0 (x-lo)-max 0 (x-hi):=by
 rcases le_or_gt x lo with a|a
 · rw[min_eq_right (a.trans h),max_eq_left (sub_nonpos.mpr a),max_eq_left (sub_nonpos.mpr (a.trans h))]
   simp
 rcases le_or_gt x hi with b|b
 · rw[min_eq_right b,max_eq_right (sub_nonneg.mpr a.le),max_eq_left (sub_nonpos.mpr b),sub_zero]
 · rw[min_eq_left b.le,max_eq_right (sub_nonneg.mpr h),max_eq_right (sub_nonneg.mpr a.le),
     max_eq_right (sub_nonneg.mpr b.le)]
   ring
private theorem ahD{scale:ℚ}(hs:0≤ scale)(x:ℚ):
  max 0 (scale*x)=scale*max 0 x:=by
 rcases le_or_gt x 0 with h|h
 · rw[max_eq_left (mul_nonpos_of_nonneg_of_nonpos hs h),max_eq_left h,mul_zero]
 · rw[max_eq_right (mul_nonneg hs h.le),max_eq_right h.le]
theorem ahH{τ L U:ℕ}{r:ℚ}(hτ:0<τ)(hLU:L≤U)(hr:0≤r):
  ∑n∈Ico L U,waiting τ n r≤(τ:ℚ)*
   (max 0 (r-(L:ℚ)/τ)-max 0 (r-(U:ℚ)/τ)):=by
 have ht:0<(τ:ℚ):=by exact_mod_cast hτ
 have hc:(ahw τ r:ℚ)≤(τ:ℚ)*r:=by
  unfold ahw
  push_cast
  gcongr
  exact Nat.floor_le hr
 have hs (v:ℕ):(τ:ℚ)*r-v=(τ:ℚ)*(r-(v:ℚ)/τ):=by
  field_simp
 rw[ahG]
 have hcap:((min U (ahw τ r):ℕ):ℚ)≤ min (U:ℚ) ((τ:ℚ)*r):=by
  push_cast
  exact min_le_min le_rfl hc
 have h₀:(((min U (ahw τ r)-L:ℕ):ℚ))≤ max 0 (min (U:ℚ) ((τ:ℚ)*r)-L):=by
  by_cases hex:L≤ min U (ahw τ r)
  · rw[Nat.cast_sub hex]
    exact(sub_le_sub_right hcap _).trans (le_max_right _ _)
  · rw[Nat.sub_eq_zero_of_le (by omega)]
    exact le_max_left _ _
 refine h₀.trans_eq ?_
 rw[aht (by exact_mod_cast hLU),hs,hs,ahD ht.le,ahD ht.le,mul_sub]
theorem ahp{τ L U:ℕ}{rho δ:ℚ}(hτ:0<τ)(hLU:L≤U)
  (hρ:0≤rho)(hδ:0≤δ):
  ∑n∈Ico L U,ahn τ n rho δ≤(τ:ℚ)*
   (primitive rho δ ((L:ℚ)/τ)-primitive rho δ ((U:ℚ)/τ)):=by
 unfold ahn primitive
 rw[sum_comm]
 simp_rw [←mul_sum]
 refine le_trans (sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left
  (ahH hτ hLU (add_nonneg (mul_nonneg hρ (ahv j)) hδ)) (by positivity))) ?_
 refine le_of_eq ?_
 conv_rhs=>rw[mul_sub,mul_sum,mul_sum, ←sum_sub_distrib]
 apply sum_congr rfl
 intro j _
 ring
theorem integrate{τ L U:ℕ}{rho δ area edge:ℚ}
  (hτ:0<τ)(hLU:L≤U)(hρ:0≤rho)(hδ:0≤δ)
  (hA:0≤area)(hE:0≤edge):
  ∑n∈Ico L U,ahx τ n rho δ area edge ≤
   area*(τ:ℚ)*(primitive rho δ ((L:ℚ)/τ)-primitive rho δ ((U:ℚ)/τ)) +
   edge*(τ:ℚ)*(max 0 (rho*ahu 0+δ/3-(L:ℚ)/τ)-
    max 0 (rho*ahu 0+δ/3-(U:ℚ)/τ)):=by
 unfold ahx
 rw[sum_add_distrib,←mul_sum,←mul_sum]
 simpa only[mul_assoc] using add_le_add (mul_le_mul_of_nonneg_left (ahp hτ hLU hρ hδ) hA)
  (mul_le_mul_of_nonneg_left (ahH hτ hLU (add_nonneg
   (mul_nonneg hρ (ahv 0)) (by positivity))) hE)
theorem ahB(rho δ:ℚ):Antitone (primitive rho δ):=by
 intro l u h
 unfold primitive
 gcongr
theorem ahr{τ L U:ℕ}{rho δ α β:ℚ}(hτ:0<τ)(hLU:L≤U)
  (hρ:0≤rho)(hδ:0≤δ)(hL:α≤(L:ℚ)/τ)(hU:(U:ℚ)/τ≤β):
  ∑n∈Ico L U,ahn τ n rho δ≤(τ:ℚ)*
   (primitive rho δ α-primitive rho δ β):=
 (ahp hτ hLU hρ hδ).trans (mul_le_mul_of_nonneg_left
  (sub_le_sub (ahB rho δ hL) (ahB rho δ hU)) (by positivity))
theorem aho(τ n:ℕ)(rho δ:ℚ):
  0≤ahn τ n rho δ:=by
 unfold ahn
 apply sum_nonneg
 intro j _
 apply mul_nonneg (by positivity)
 unfold waiting
 split<;>norm_num
theorem ahy{τ x:ℕ}{rho δ area edge:ℚ}
  (hδ:0≤δ)(he:0≤edge)(hcap:rho*ahu 0+δ≤400):
  ahx τ x rho δ area edge ≤
   area*ahn τ x rho δ+if x<τ*400 then edge else 0:=by
 unfold ahx
 apply add_le_add_right
 by_cases hx:x<τ*400
 · rw[if_pos hx]
   simpa only[mul_one] using mul_le_mul_of_nonneg_left
    (by unfold waiting;split<;>norm_num:waiting τ x (rho*ahu 0+δ/3)≤1) he
 · have hf: ⌊rho*ahu 0+δ/3⌋₊ ≤ 400:=Nat.floor_le_of_le (by linarith)
   have hcut:ahw τ (rho*ahu 0+δ/3)≤x:=
    (Nat.mul_le_mul_left τ hf).trans (le_of_not_gt hx)
   rw[if_neg hx,waiting,if_neg (not_lt_of_ge hcut),mul_zero]
theorem ahq{τ L U:ℕ}{rho δ α:ℚ}(hτ:0<τ)(hLU:L≤U)
  (hρ:0≤rho)(hδ:0≤δ)(hL:α≤(L:ℚ)/τ):
  ∑n∈Ico L U,ahn τ n rho δ≤(τ:ℚ)*primitive rho δ α:=by
 refine(ahp hτ hLU hρ hδ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
 linarith only[ahB rho δ hL,ahC rho δ ((U:ℚ)/τ)]
end ahk.Geo.ahm.ahl.ahj
end
section
namespace ahk.Geo.ahm.ahl.ahj
open Finset
/-- The four corner volumes and normalized order endpoints of a rectangular block.
    The radii and order endpoints use units of one millionth. -/
structure air where
 V:Bool→Bool→ℕ
 R:Bool→Bool→ℕ
 u:Bool→Bool→ℤ
 v:Bool→Bool→ℤ
 tail:Bool
structure Cut where
 k:Bool→Bool→ℕ
 j:ℕ
namespace Cut
/-- The four starting indices and the shared terminal index occupy 11 bits each. -/
def unpack(word:ℕ):Cut where
 k x y:=(word >>> (11*((if x then 2 else 0)+(if y then 1 else 0))))%2048
 j:=(word >>> 44)%2048
def Valid(c:Cut)(s:air):Prop:=
 c.j≤1024∧ ∀x y:Bool,
  let k:=c.k x y
  let r:=(s.R x y:ℤ)
  let u:=(s.u x y-125000)*2097152
  k≤1024∧(k=0∨u≤r*(aif (k-1):ℤ)) ∧
   (k=1024∨r*(aif k:ℤ)≤u)
instance (c:Cut) (s:air):Decidable (c.Valid s):=by
 unfold Valid
 infer_instance
private def aix(r:ℕ)(u:ℤ)(k:ℕ):ℤ:=
 (r:ℤ)*ail k+(125000-u)*2097152*(k:ℤ)^2
private def aiB(m:ℕ)(x y:Bool):ℕ:=
 if m≤1 then m else m*(if x=y then 2*m-1 else m-2)
private def aiz(m:ℕ):ℕ:=
 if m≤1 then 4 else 6*(m-1)
private def aiD(s:air)(c:Cut)(x y:Bool):ℤ:=
 aix (s.R x y) (s.u x y) (c.k x y) -
  if s.tail then 0 else aix (s.R x y) (s.v x y) c.j
private def abE(s:air)(c:Cut)(m n:ℕ):ℤ:=
 ∑x:Bool, ∑y:Bool, ∑u:Bool, ∑v:Bool,
  (aiB m x u:ℤ)*aiB n y v*s.V x y*aiD s c u v
private def denominator(m n:ℕ):ℕ:=
 1048576*2097152*1000000*aiz m*aiz n
/-- The block charge rounded up to a whole unit. -/
def fee(c:Cut)(s:air)(m n:ℕ):ℕ:=
 let d:=(denominator m n:ℤ)
 ((abE s c m n+d-1)/d).toNat
private theorem aiA(m:ℕ):0<aiz m:=by
 unfold aiz
 split<;>omega
private theorem aiC(m:ℕ)(x y:Bool):
  aiq.pair m x y=(aiB m x y:ℚ)/aiz m:=by
 by_cases h:m≤1
 · simp[aiq.pair,aiB,aiz,h]
 by_cases he:x=y
 · simp[aiq.pair,aiB,aiz,h,he,
    Nat.cast_sub (show 1≤ m by omega),Nat.cast_sub (show 1≤2*m by omega)]
 · simp[aiq.pair,aiB,aiz,h,he,
    Nat.cast_sub (show 1≤ m by omega),Nat.cast_sub (show 2≤ m by omega)]
private theorem aiy(r:ℕ)(u:ℤ)(k:ℕ):
  line ((r:ℚ)/1000000) (1/8) ((u:ℚ)/1000000) k =
   (aix r u k:ℚ)/2097152000000:=by
 unfold line aim aix
 push_cast
 ring
private theorem corner{s:air}{c:Cut}(hc:c.Valid s)(x y:Bool):
  primitive ((s.R x y:ℚ)/1000000) (1/8) ((s.u x y:ℚ)/1000000) =
   line ((s.R x y:ℚ)/1000000) (1/8) ((s.u x y:ℚ)/1000000) (c.k x y):=by
 obtain⟨hk,hl,hr⟩:=hc.2 x y
 apply lookup (by positivity) hk
 · rcases hl with hl|hl
   · exact Or.inl hl
   · right
     have h:((s.u x y:ℚ)-125000)*2097152≤(s.R x y:ℚ)*aif (c.k x y-1):=by
      exact_mod_cast hl
     unfold ahu
     linarith only[h]
 · rcases hr with hr|hr
   · exact Or.inl hr
   · right
     have h:(s.R x y:ℚ)*aif (c.k x y)≤((s.u x y:ℚ)-125000)*2097152:=by
      exact_mod_cast hr
     unfold ahu
     linarith only[h]
private theorem ais(N:ℤ){D:ℕ}(hD:0<D):
  (N:ℚ)/D≤((((N+(D:ℤ)-1)/(D:ℤ)).toNat:ℕ):ℚ):=by
 let q:=(N+(D:ℤ)-1)/(D:ℤ)
 have hD':0<(D:ℤ):=by exact_mod_cast hD
 have h₁:=Int.mul_ediv_add_emod (N+(D:ℤ)-1) (D:ℤ)
 have h₂:=Int.emod_lt_of_pos (N+(D:ℤ)-1) hD'
 change (D:ℤ)*q+(N+(D:ℤ)-1)%(D:ℤ)=N+(D:ℤ)-1 at h₁
 have hq:N≤(D:ℤ)*q:=by omega
 have hh:N≤(D:ℤ)*(q.toNat:ℤ):=hq.trans
  (mul_le_mul_of_nonneg_left (by omega) hD'.le)
 apply(div_le_iff₀ (by exact_mod_cast hD)).2
 have h:(N:ℚ)≤(D:ℚ)*(q.toNat:ℚ):=by exact_mod_cast hh
 simpa only[mul_comm] using h
private theorem aiE{s:air}{c:Cut}(hc:c.Valid s)(x y:Bool):
  primitive ((s.R x y:ℚ)/1000000) (1/8) ((s.u x y:ℚ)/1000000) -
   (if s.tail then 0 else line ((s.R x y:ℚ)/1000000) (1/8) ((s.v x y:ℚ)/1000000) c.j) =
  (aiD s c x y:ℚ)/2097152000000:=by
 rw[corner hc x y]
 unfold aiD
 cases h:s.tail<;>simp only[h,Bool.false_eq_true,↓reduceIte,Int.cast_sub,Int.cast_zero,
  aiy]<;>ring
theorem ait{m n:ℕ}{s:air}{c:Cut}(hc:c.Valid s):
  aiq.two m n (fun x y=>(s.V x y:ℚ))
   (fun x y=>primitive ((s.R x y:ℚ)/1000000) (1/8) ((s.u x y:ℚ)/1000000) -
    if s.tail then 0 else line ((s.R x y:ℚ)/1000000) (1/8) ((s.v x y:ℚ)/1000000) c.j)
   /1048576≤c.fee s m n:=by
 have hm:0<(aiz m:ℚ):=by exact_mod_cast aiA m
 have hn:0<(aiz n:ℚ):=by exact_mod_cast aiA n
 have hden:0<denominator m n:=Nat.mul_pos
  (Nat.mul_pos (by decide) (aiA m)) (aiA n)
 refine le_trans ?_ (ais (abE s c m n) hden)
 apply le_of_eq
 unfold aiq.two abE denominator
 push_cast
 simp only[sum_div,aiE hc,aiC]
 apply sum_congr rfl
 intro x _
 apply sum_congr rfl
 intro y _
 apply sum_congr rfl
 intro u _
 apply sum_congr rfl
 intro v _
 field_simp
 ring
private theorem aiF{m n i j:ℕ}:
  ∑x:Bool, ∑y:Bool,aiq.weight m i x*aiq.weight n j y=1:=by
 simp only[←mul_sum,aiq.weight_sum,mul_one]
private theorem aiu(m n i j k:ℕ)(R U:aiq.Corners):
  aiq.interp m n i j (fun x y=>line (R x y) (1/8) (U x y) k) =
   line (aiq.interp m n i j R) (1/8) (aiq.interp m n i j U) k:=by
 unfold aiq.interp line
 have h:=aiF (m:=m) (n:=n) (i:=i) (j:=j)
 simp only[Fintype.sum_bool] at h ⊢
 linear_combination ((k:ℚ)^2/8)*h
private theorem aiv(m n i j:ℕ)(A B:aiq.Corners):
  aiq.interp m n i j (fun x y=>A x y-B x y) =
   aiq.interp m n i j A-aiq.interp m n i j B:=by
 simp only[aiq.interp,mul_sub,sum_sub_distrib]
private theorem aiw{m n i j:ℕ}{rho u:ℚ}{R U:aiq.Corners}
  (hi:i< m)(hj:j<n)(hr:rho=aiq.interp m n i j R)
  (hu:aiq.interp m n i j U≤u):
  primitive rho (1/8) u ≤
   aiq.interp m n i j (fun x y=>primitive (R x y) (1/8) (U x y)):=by
 let Q:=(univ:Finset (Bool×Bool))
 let w (t:Bool×Bool):=aiq.weight m i t.1*aiq.weight n j t.2
 have hw (t:Bool×Bool) (_:t∈Q):0≤w t:=
  mul_nonneg (aiq.aiG hi _) (aiq.aiG hj _)
 have hs: ∑t∈Q,w t=1:=by simpa only[Q,Fintype.sum_prod_type,w] using
  (aiF (m:=m) (n:=n) (i:=i) (j:=j))
 have hx:rho≤ ∑t∈Q,w t*R t.1 t.2:=by
  simpa only[Q,Fintype.sum_prod_type,w,aiq.interp] using hr.le
 have hy:(∑t∈Q,w t*U t.1 t.2)≤u:=by
  simpa only[Q,Fintype.sum_prod_type,w,aiq.interp] using hu
 simpa only[Q,Fintype.sum_prod_type,w,aiq.interp] using aio hw hs hx hy
theorem interp{m n i j:ℕ}{rho u v:ℚ}{s:air}{c:Cut}
  (hc:c.j≤1024)(hi:i< m)(hj:j<n)
  (hr:rho=aiq.interp m n i j (fun x y=>(s.R x y:ℚ)/1000000))
  (hu:aiq.interp m n i j (fun x y=>(s.u x y:ℚ)/1000000)≤u)
  (hv:v≤aiq.interp m n i j (fun x y=>(s.v x y:ℚ)/1000000)):
  primitive rho (1/8) u-(if s.tail then 0 else primitive rho (1/8) v) ≤
   aiq.interp m n i j (fun x y=>
    primitive ((s.R x y:ℚ)/1000000) (1/8) ((s.u x y:ℚ)/1000000) -
     if s.tail then 0 else line ((s.R x y:ℚ)/1000000) (1/8) ((s.v x y:ℚ)/1000000) c.j):=by
 have upper:=aiw hi hj hr hu
 cases ht:s.tail
 · simp only[ht,Bool.false_eq_true,↓reduceIte,aiv,aiu,←hr]
   exact sub_le_sub upper ((aik hc).trans (ahB rho (1/8) hv))
 · simpa only[ht,↓reduceIte,sub_zero] using upper
end Cut
end ahk.Geo.ahm.ahl.ahj
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Gauss MvPolynomial abk.Geometry baw baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable{e:ℕ}
structure d4R(e:ℕ) (q:baG) (i τ t c n p M:ℕ) (μ:ℚ) where
 k:ℕ
 first:ℕ
 hfirst:first≤k+1
 m:ℕ→ℕ
 u:ℕ→ℚ
 s:ℕ→ℚ
 hd:k≤q.depth i
 hw:2*k≤q.agE i
 hx:∀j≤k,(j.factorial:Ω)≠0
 ht:∀j≤k,t*i+c*j+τ*(m j-1)<n
 ha:∀j≤k,sizes e q i (d4D (limit q i) k first j) j 1<p
 hm:∀j≤k,0< m j
 hu:∀j≤k,0≤u j
 hl:∀j≤k,u j<1
 hs:∀j≤k,μ*((1-(s j)^2)*(sizes e q i (d4D (limit q i) k first j) j 0))≤u j*m j
 cut:∀j≤k,let r:=sizes e q i (d4D (limit q i) k first j) j;
  aiS.aiR (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) M (u j)
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{d A B i τ t c n p M d₀ w₀ k:ℕ}
variable{μ:ℚ}{q:baG}{U:System}{P:Ideal R}
variable{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
def d4R.pay(r:d4R e q i τ t c n p M μ):=
 charge e (q.depth i) (q.agE i) (q.left i) (q.right i) q.a q.b (limit q i) r.k r.first p r.s
theorem d4Y(g:Data F H G (bbf F) (bbg F) L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (hp:d4P e L T den)(reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:dQF Y₂ Δ μ)(hμ:0≤μ)
  (hU:U≤bin (dRf F A B d₀ w₀) 0 0)
  (hon:∀v∈U, ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) v n)
  (r:d4R e (dRf F A B d₀ w₀) i τ t c n p Δ.card μ):
  (finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1)) ≤
   dZE e (dRf F A B d₀ w₀) i (r.k+1) r.first+r.pay:=by
 have hfin:=Submodule.finiteDimensional_of_le (d4V l hU (i+1))
 refine d8k g law l hp hU i r.k r.first r.hfirst r.pay ?_
 intro S inst hs Q hq hv hshort hdone
 have hd:=fun v=>(d8a (hq v)).1
 have hk:=fun v=>(d8a (hq v)).2
 let q:=dRf F A B d₀ w₀
 have hlim:r.k≤limit q i:=le_min r.hd (by have:=r.hw;change 2*r.k≤q.agE i at this;omega)
 have hcap:2*limit q i≤q.agE i:=by unfold limit;omega
 have hproj:=d4B (first:=r.first) g hp.1 law reg tag ht hc r.ht hlim (min_le_left ..) hcap r.hx Q hd hk hshort
  (fun v=>⟨(v:R),hv v,hon _ (hs v.property)⟩) r.ha he hy hi hprice hμ r.hm r.hu r.hl r.hs hdone r.cut
 have hker:=Nat.cast_le (α:=ℚ) |>.mpr (g.d8v law S hs Q hd hk hv)
 rw[Nat.cast_add] at hker
 exact hker.trans (add_le_add (le_refl _) hproj)
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Gauss MvPolynomial abk.Geometry baw baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
def dZt(e:ℕ)(q:baG)(i τ t c n p M:ℕ)(μ W:ℚ):Prop:=
 aha q i 0≤W∨ ∃r:d4R e q i τ t c (n+1) p M μ,
    dZE e q i (r.k+1) r.first+r.pay≤W
def dZr(e:ℕ)(q:baG)(τ t c p M I₀:ℕ)(μ aas:ℚ):Prop:=
 ∃W:ℕ→ℕ→ℚ,(∀i<I₀, ∀n,dZt e q i τ t c n p M μ (W i n)) ∧
  ∀H₀,(∑n∈range H₀, ∑i∈range I₀,W i n)≤aas
variable{e:ℕ}
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{d A B i τ t c n p M d₀ w₀ k cut R₀ I₀:ℕ}
variable{μ:ℚ}{q:baG}{U:System}{P:Ideal R}
variable{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
theorem d4X(g:Data F H G (bbf F) (bbg F) L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (hp:d4P e L T den)(reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:dQF Y₂ Δ μ)(hμ:0≤μ)
  (hU:U≤bin (dRf F A B d₀ w₀) 0 0)
  (hon:∀v∈U, ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) v (n+1))
  (hend:bin (dRf F A B d₀ w₀) I₀ 0= ⊥)
  (W:ℕ→ℕ→ℚ)
  (hpay:∀i<I₀, ∀m,dZt e (dRf F A B d₀ w₀) i τ t c m p Δ.card μ (W i m)):
  (finrank Ω U:ℚ)≤ ∑i∈range I₀,W i n:=by
 have hs:=le_bot_iff.mp ((d4V l hU I₀).trans_eq hend)
 let rank:=fun i=>(finrank Ω (bbj U F i):ℚ)
 have ht₀:(finrank Ω U:ℚ)= ∑i∈range I₀,(rank i-rank (i+1)):=by
  rw[sum_range_sub']
  unfold rank
  rw[d4W,hs,finrank_bot,Nat.cast_zero,sub_zero]
 rw[ht₀]
 apply sum_le_sum
 intro i hi'
 rcases hpay i (mem_range.mp hi') n with h|⟨r,hr⟩
 · exact(d4S law l hU i).trans h
 exact(d4Y g law l hp reg tag ht hc he hy hi hprice hμ hU hon r).trans hr
theorem total{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
  {d A B τ t c p d₀ w₀ I₀:ℕ}{μ:ℚ}{P:Ideal R}
  {Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d){L T den num:V₃}
  (g:Data F H G (bbf F) (bbg F) L T den num)(hx:bbh F=5)(hy:bbi F=1)(he₀:e=3∨e=4)(hden:e=degreeOf 0 den)
  (reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hY:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:dQF Y₂ Δ μ)(hμ:0≤μ)
  (U:ℕ→ System)(hU:∀n,U n≤bin (dRf F A B d₀ w₀) 0 0)
  (hon:∀n, ∀v∈U n, ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) v (n+1))
  (hend:bin (dRf F A B d₀ w₀) I₀ 0= ⊥)
  {aas:ℚ}(hpay:dZr e (dRf F A B d₀ w₀) τ t c p Δ.card I₀ μ aas)
  (H₀:ℕ):(∑n∈range H₀,(finrank Ω (U n):ℚ))≤aas:=by
 obtain⟨htop,hcop,hfull⟩:=g.d4T l hx hy
 have hp:d4P e L T den:=by
  refine⟨hden,?_⟩
  intro d w j hd
  rcases he₀ with rfl|rfl
  · exact a6D.d4Q.d32.d4U (d:=d) (w:=w) (j:=j) (den:=den) g.aGe htop hcop
     (g.d4v 0) (g.d4F 0) hfull hd hden.le
  · exact a6D.d4Q.d4U (d:=d) (w:=w) (j:=j) (den:=den) g.aGe htop hcop
     (g.d4v 0) (g.d4F 0) hfull hd hden.le
 obtain⟨W,hw,hW⟩:=hpay
 refine le_trans (sum_le_sum ?_) (hW H₀)
 intro n _
 exact d4X g law l hp reg tag hc₀ ht hc he hY hi hprice hμ (hU n) (hon n) hend W hw
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace baw.avW.Mixed
open baw.avW
open baw.Lift
open dZX.dZY (dZ1)
open a6C (L a7X)
open dZW (dZ0 dZR d0b)
open dZV (dZZ)
open dRp.adI (specialize mixed)
open Module Finset
open abk.Protocol abk.a5m abk.a5m.Orbit
variable{r:I→K}{g F:a5j}{t:Finset K}{B V:Polynomial K}
variable{a h τ C:ℕ}{w:K}{U:Submodule L dZ1}
variable{A₀ B₀:ℕ}
open baw.dZS baw.dZS.dZT dRo.dRq
theorem d0d(A₀ B₀:ℕ)
  (agree:∀z∈t,178276≤(marks r (g z)).card)
  (hlift:dQC g w t h τ C)
  {S D W P:ℕ}(fit:ajh S D W P h)(hsplitC:2*h≤C):
  ∃nh U,dZU D W (altitude S D W nh) A₀ B₀ g w t (2*nh-h) τ (2*h) C (aaP S D W P A₀ B₀ h) U:=by
 obtain⟨_,hcap,nh,hd,hh,hlower,hdegAll,Dpole,⟨Crt⟩,hnode,hres,q,hsize,hqsmall,hsplit,hroots⟩:=hlift
 have hshift:131071+(2*nh-h)-2*nh=131071+h-2*h:=by omega
 obtain⟨m₀⟩:=(hsplit 0).agt
 obtain⟨m₁⟩:=(hsplit 1).agt
 let word:I→ L:=fun i=>algebraMap K L (r i)
 have low:=fit.low
 have hi:=(dZ3 S D W hd).trans fit.high
 refine⟨nh,d0j Crt word S D W (altitude S D W nh) 0,low,hsplitC,hcap,hi,?_,?_⟩
 · have hk:=fit.stop
   have hp:nh<K1.p:=by change nh<2130706433;omega
   have hr:=d0a (by omega:0<nh) hp Dpole Crt word S 178276 (131071+(2*nh-h))
    D W (altitude S D W nh) 0 A₀ B₀ P fit.width fit.dZ6 fit.size
     (by rw[hshift];exact fit.start) (by omega)
   have hearn:=d0i nh S 178276 (131071+(2*nh-h)) D W W (W/2)
    (altitude S D W nh) A₀ B₀
   have hbalance:=dZ4 hd hh S 178276 D W A₀ B₀
   have ad3:((B₀:ℤ)+1)*nh*((A₀:ℤ)+1+D)*(d0k D W:ℤ) ≤
     ((B₀:ℤ)+1)*h*((A₀:ℤ)+1+D)*(d0k D W:ℤ):=by
    gcongr
   rw[hshift] at hr
   refine le_trans ?_ hr
   unfold aaP
   exact add_le_add (mul_le_mul_of_nonneg_left ((sub_le_sub hbalance ad3).trans hearn)
    (by decide:(0:ℤ)≤36)) le_rfl
 intro i ih P hP z hz u v m hm
 have hdeg:(a7X (g z)).natDegree≤131071+(2*nh-h):=by
  rw[a7X,Polynomial.natDegree_map]
  exact hdegAll z hz
 have hit:∀j∈marks r (g z),(a7X (g z)).eval (d0b j)=word j:=by
  intro j hj
  have hj':=(Finset.mem_filter.mp hj).2
  dsimp only[a7X,d0b,word]
  rw[Polynomial.eval_map_apply,hj']
 obtain⟨ha,⟨hp,h₀⟩,h₁⟩:=hP
 have hhfit:=fit.stop
 exact d0e m₀ m₁ ha (by omega) (by omega) hp hdeg (marks r (g z)) (agree z hz)
  hit (hres z hz) hnode h₀ h₁ hsize (by change nh<2130706433;omega)
  (by change 178276+2*q+2<2130706433;omega) hroots ih.le hlower (by omega) hcap (ih.trans_le hi)
  (Nat.sub_add_cancel ih.le).le
  ((Nat.add_le_add_right (Nat.add_le_add_left
   (Nat.mul_le_mul_right u (Nat.mul_le_mul_left 2 hd)) _) _).trans hm)
end baw.avW.Mixed
end
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Gauss MvPolynomial abk.Geometry baw baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ:Finset K}
variable{d A B τ t c d₀ w₀ cut R₀ I₀ M:ℕ}{μ:ℚ}
variable{e:ℕ}{aas:ℚ}
def Orthogonal(e:ℕ)(F:R)(H:Raw):Prop:=
 ∃G:Root F, ∃law:Law F (dZ8 H) (d0l H) (dZ5 H) G,
  letI:Fact (Irreducible (plane F)):=⟨law.dZ7⟩
  ∃L T den num:MvPolynomial (Fin 3) Ω,Data F H G (bbf F) (bbg F) L T den num ∧
   e=degreeOf 0 den
/-- A rank surplus excludes any system with at least M regular labels. The
exceptional labels pay a separate term linear in the second tag degree. -/
theorem bound(he₀:e=3∨e=4)(hor:Orthogonal e F H)(l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hx:bbh F=5)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)
  (U:ℕ→ System)(hU:∀n,U n≤bin (dRf F A B d₀ w₀) 0 0)
  (hon:∀n, ∀v∈U n, ∀z∈Γ,dZ2 (dZ9 τ t c) (point g s z) v (n+1))
  (hend:bin (dRf F A B d₀ w₀) I₀ 0= ⊥)
  (hpay:dZr e (dRf F A B d₀ w₀) τ t c bb9 M I₀ μ aas)(H₀:ℕ)
  (hsurplus:aas < ∑n∈range H₀,(finrank Ω (U n):ℚ)):
  Γ.card<M+2900*bb9*bbg F:=by
 obtain⟨G,law,Hg⟩:=hor
 letI:Fact (Irreducible (plane F)):=⟨law.dZ7⟩
 let ok (z:K):=Smooth F (dZ8 H) (dZ5 H) (point g s z)
 let good:=Γ.filter ok
 let bad:=Γ.filter fun z=> ¬ok z
 have hbad':=d0c hprice hμ hr (show bad⊆Γ from filter_subset _ _) l graph
  law asH (fun z hz=>on₀ z (mem_filter.mp hz).1) (fun z hz=>(mem_filter.mp hz).2) hx hy ha ha' hb
 have hbad:bad.card≤2900*bb9*bbg F:=by exact_mod_cast hbad'
 have hcount:good.card+bad.card=Γ.card:=card_filter_add_card_filter_not ok
 by_contra! hh
 obtain⟨Δ,hsub,hcard⟩:=exists_subset_card_eq (show M≤good.card by omega)
 have hΓ:Δ⊆Γ:=hsub.trans (filter_subset _ _)
 have hok (z:K) (hz:z∈Δ):Smooth F (dZ8 H) (dZ5 H) (point g s z):=
  (mem_filter.mp (hsub hz)).2
 apply hsurplus.not_ge
 obtain⟨L,T,den,num,gdata,hden⟩:=Hg
 exact total (Z₅:=point g s) (Y₂:=pair g s) (p:=bb9) law l gdata hx hy he₀ hden
  (fun z hz=>(hok z hz).1) (fun z hz=>(hok z hz).2) hc₀ ht hc (fun z _=>d0g g s z)
  (fun z _=>rfl) (pair_injective g s).injOn (d0f hprice hΓ) hμ U hU
  (fun n v hv z hz=>hon n v hv z (hΓ hz)) hend (by rw[hcard];exact hpay) H₀
open baw.Lift baw.avW.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ U₀:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
/-- A single mixed lift and the diagonal rank inequality supply all weighted
sections needed by the two-variable estimate. -/
theorem dQU(he₀:e=3∨e=4)(hor:Orthogonal e F H)(l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hx:bbh F=5)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (hlift:dQC g s U₀ h τ c)
  (fit:Mixed.ajh S d₀ w₀ J h)(ht:2*h≤c)(hA:0<A)(hB:0<B)
  (hi:d₀<5*I₀∨w₀<I₀∨A≤bbf F*I₀∨B≤bbg F*I₀)
  (hpay:dZr e (dRf F A B d₀ w₀) τ (2*h) c bb9 M I₀ μ aas)
  (hsurplus:36*aas<(Mixed.aaP S d₀ w₀ J (A-1) (B-1) h:ℚ)):
  Γ.card<M+2900*bb9*bbg F:=by
 obtain⟨nh,U,u⟩:=d0d (A-1) (B-1) agree hlift fit ht
 have hh:=fit.low
 refine bound he₀ hor l graph asH hx hy ha ha' hb on₀ hprice hμ hr (by omega) ht u.cap
  (aLv g s U₀ A B d₀ w₀ τ (2*h) c) (fun _=>dQQ F hA hB)
  (fun _ _ hv _ hz=>dQR _ hv _ (hs hz)) ?_ hpay (altitude S d₀ w₀ nh) ?_
 · apply dQL
   simpa only[dRf,hx,hy,one_mul,mul_zero,add_zero] using hi
 · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.dRb) (by norm_num)
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Gauss MvPolynomial abk.Geometry baw baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable{e i j k τ t c n p M N i₀:ℕ}{q:baG}{μ:ℚ}
def dZK(e:ℕ)(q:baG)(i j:ℕ):=dZE e q i j j
def bfY(e:ℕ)(q:baG)(i j:ℕ):=dZK e q i j-dZK e q i (j+1)
def rate(q:baG)(i:ℕ):ℚ:= ↑((q.A-q.a*i)*(q.B-q.b*i))
def d03(e:ℕ)(q:baG)(i k:ℕ):ℚ:=e*(limit q i-k:ℕ)*rate q i
lemma start_zero(e:ℕ)(q:baG)(i:ℕ):dZK e q i 0=aha q i 0:=by
 simp[dZK,dZE,aqm,d49]
lemma d5a(e:ℕ)(q:baG)(i k first:ℕ)(hf:first≤k+1):
  dZE e q i (k+1) first≤dZK e q i (k+1) +
   ∑j∈range (k+1),if j<first then 0 else d03 e q i k:=by
 have sw:(∑j∈range (k+1),if j<first then (0:ℚ) else d03 e q i k) =
   (k+1-first:ℕ)*d03 e q i k:=by
  rw[←Nat.add_sub_of_le hf,sum_range_add]
  rw[sum_eq_zero (fun j hj=>if_pos (mem_range.mp hj)),zero_add]
  simp[Nat.not_lt.mpr]
 have hw:aqm e q i (k+1) (k+1)≤aqm e q i (k+1) first +
   (k+1-first)*(e*(limit q i-k)*((q.A-q.a*i)*(q.B-q.b*i))):=by
  let t:=(e*(k+1-first))*((q.A-q.a*i)*(q.B-q.b*i))
  have bound (r:ℕ):
    d49 e q i (k+1) (k+1) r≤d49 e q i (k+1) first r +
     if k+1≤r then t else 0:=by
   unfold d49
   split
   next h=>
    rw[if_pos h.1] -- after splitting the shared test
    unfold t
    rw[←mul_assoc, ←add_mul, ←add_mul,Nat.mul_sub e (k+1) first]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by
     have:=Nat.mul_le_mul_left e hf;omega))
   next=>exact Nat.zero_le _
  unfold aqm
  refine(sum_le_sum (fun r _=>bound r)).trans ?_
  rw[sum_add_distrib,←sum_filter]
  have he:{r∈range (limit q i+1) | k+1≤r}=Ico (k+1) (limit q i+1):=by
   ext j;simp[and_comm,Nat.succ_le_iff]
  rw[he,sum_const,Nat.card_Ico,Nat.add_sub_add_right,smul_eq_mul]
  unfold t
  exact le_of_eq (by ring)
 rw[sw]
 unfold dZK dZE d03 rate
 have h:=Nat.cast_le (α:=ℚ) |>.mpr hw
 push_cast only[Nat.cast_add,Nat.cast_mul] at h ⊢
 linarith only[h]
lemma ayS(e:ℕ)(q:baG)(i:ℕ)(b:ℕ→ℚ)
  {m n:ℕ}(hm:m≤n)(h:∀j,m≤j→j<n→ bfY e q i j≤b j):
  dZK e q i m + ∑j∈range m,b j≤dZK e q i n + ∑j∈range n,b j:=by
 induction n,hm using Nat.le_induction with
 | base=>exact le_rfl
 | succ n hn ih=>
  have h':=h n hn (by omega)
  have h₀:=ih (fun j hj h'=>h j hj (by omega))
  rw[sum_range_succ]
  unfold bfY at h'
  linarith only[h',h₀]
lemma d5f{f:ℕ→ℕ}{N:ℕ}
  (h:∀j k,j≤k→k<N→f j≤f k)(n:ℕ):
  ∃b≤N, ∀j<N,f j≤n↔j<b:=by
 induction N with
 | zero=>exact⟨0,le_rfl,by intros;omega⟩
 | succ N ih=>
  by_cases hb:f N≤n
  · refine⟨N+1,le_rfl,?_⟩
    intro j hj
    exact iff_of_true ((h j N (by omega) (by omega)).trans hb) hj
  obtain⟨b,hn,hb'⟩:=ih (fun j k hj hk=>h j k hj (by omega))
  refine⟨b,by omega,?_⟩
  intro j hj
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
  · exact hb' j h
  · omega
structure dZs(K c:ℕ) where
 low:ℕ→ℕ
 high:ℕ→ℕ
 le:∀j≤K,low j≤high j
 mono₁:∀j k,j≤k→k≤K→c*j+low j≤c*k+low k
 mono₂:∀j k,j≤k→k≤K→c*j+high j≤c*k+high k
structure dZu(e:ℕ) (q:baG) (i τ c p M:ℕ) (μ:ℚ)
  (z:dZs (limit q i) c)(W:ℕ→ℕ→ℚ):Prop where
 factorial:∀j≤limit q i,(j.factorial:Ω)≠0
 a4b:∀j≤limit q i, ∀x<z.low j,bfY e q i j≤W j x
 d5e:∀j k,j≤k→k≤limit q i→ ∀x,
  z.low j≤x→c*(k-j)+z.low k≤x →
  (k<limit q i→x<c*(k+1-j)+z.low (k+1)) →
  let r:=sizes e q i (if x<z.high j then k else limit q i) j
  r 1<p∧aiT μ (r 0) (r 1+p*r 2) (x/τ+1) M
   (W j x-if x<z.high j then d03 e q i k else 0)
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Gauss MvPolynomial abk.Geometry baw baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable {e i j k τ t c n p M N i₀:ℕ} {q:baG} {μ:ℚ}
variable {z:dZs (limit q i) c} {W:ℕ→ℕ→ℚ}
def abe (W:ℕ→ℕ→ℚ) (u c n j:ℕ):ℚ :=
  if u+c*j≤n then W j (n-u-c*j) else 0
lemma dZu.row (H:dZu e q i τ c p M μ z W)
    (t n k:ℕ) (hk:k≤limit q i) (hτ:0<τ)
    (h : ∀ j≤limit q i,t*i+c*j+z.low j≤n↔j≤k) :
    ∃ r:d4R e q i τ t c (n+1) p M μ,
      dZE e q i (r.k+1) r.first+r.pay ≤
        dZK e q i (k+1) + ∑ j∈range (k+1),abe W (t*i) c n j:=by
  obtain ⟨first,hf,hfirst⟩:=d5f (N:=k+1) (f:=fun j => t*i+(c*j+z.high j))
    (fun j v hj hv => Nat.add_le_add_left (z.mono₂ j v hj (by omega)) _) n
  let m (j:ℕ):=(n-t*i-c*j)/τ+1
  have hc (j) (hj:j≤k):t*i+c*j+z.low j≤n :=
    (h j (hj.trans hk)).mpr hj
  have ht (j) (hj:j≤k):t*i+c*j+τ*(m j-1)<n+1:=by
    have hm:=Nat.mul_div_le (n-t*i-c*j) τ
    have:=hc j hj
    simp only [m,Nat.add_sub_cancel];omega
  have hp (j:ℕ) (hj:j≤k) :
      let a:=sizes e q i (d4D (limit q i) k first j) j
      a 1<p∧aiT μ (a 0) (a 1+p*a 2) (m j) M
        (abe W (t*i) c n j-if j<first then 0 else d03 e q i k):=by
    have hthis:=hc j hj
    have hlast:=hc k le_rfl
    have hlow:=H.d5e j k hj hk (n-t*i-c*j) (by omega)
      (by rw [Nat.mul_sub];have:=Nat.mul_le_mul_left c hj;omega)
      (by intro hs; have:=h (k+1) hs; rw [Nat.mul_sub]
          have:=Nat.mul_le_mul_left c (show j≤k+1 by omega);omega)
    have hh:=hfirst j (Nat.lt_succ_of_le hj)
    unfold abe d4D m
    rw [if_pos (show t*i+c*j≤n by omega)]
    by_cases hv:j<first
    · rw [if_pos hv,if_pos hv]
      simpa only [if_neg (show ¬n-t*i-c*j<z.high j by omega)] using hlow
    · rw [if_neg hv,if_neg hv]
      simpa only [if_pos (show n-t*i-c*j<z.high j by omega)] using hlow
  have hcst (j:ℕ) (hj:j≤k):=(hp j hj).2
  unfold aiT at hcst
  choose! u s hs using hcst
  have hd:k≤q.depth i:=hk.trans (min_le_left ..)
  have hw:2*k≤q.agE i:=by unfold limit at hk;omega
  let r:d4R e q i τ t c (n+1) p M μ :=
    ⟨k,first,hf,m,u,s,hd,hw,fun j hj => H.factorial j (hj.trans hk),ht,
      fun j hj => (hp j hj).1,fun _ _ => Nat.succ_pos _,fun j hj => (hs j hj).1,
      fun j hj => (hs j hj).2.1,fun j hj => (hs j hj).2.2.1,fun j hj => (hs j hj).2.2.2.1⟩
  refine ⟨r,le_trans (add_le_add_left (d5a e q i k first hf) r.pay) ?_⟩
  rw [add_assoc]
  apply add_le_add_right
  unfold d4R.pay charge
  dsimp only [r]
  rw [←sum_add_distrib]
  exact sum_le_sum fun j hj => le_sub_iff_add_le'.mp (hs j (Nat.le_of_lt_succ (mem_range.mp hj))).2.2.2.2
lemma dZu.control (H:dZu e q i τ c p M μ z W)
    (t n:ℕ) (hτ:0<τ)
    {l:ℕ} (hl:l≤limit q i+1) (hl' : ∀ j≤limit q i,t*i+c*j≤n↔j<l) :
    dZt e q i τ t c n p M μ (dZK e q i l +
      ∑ j∈range (limit q i+1),abe W (t*i) c n j):=by
  obtain ⟨s,hs,hh⟩:=d5f (N:=limit q i+1) (f:=fun j => t*i+(c*j+z.low j))
    (fun j v hj hv => Nat.add_le_add_left (z.mono₁ j v hj (by omega)) _) n
  have hsl:s≤l:=by
    by_contra! h
    have:=(hh l (by omega)).mpr h
    have:=hl' l (by omega); omega
  have hd:=ayS e q i (abe W (t*i) c n) hsl (by
    intro j hj hj'
    have hj₀:j≤limit q i:=by omega
    have:=hh j (Nat.lt_succ_of_le hj₀)
    unfold abe; rw [if_pos ((hl' j hj₀).mpr hj')]
    exact H.a4b j hj₀ _ (by have:=(hl' j hj₀).mpr hj';omega))
  have ht : ∑ j∈range (limit q i+1),abe W (t*i) c n j =
      ∑ j∈range l,abe W (t*i) c n j:=by
    symm; apply sum_subset (range_mono hl)
    intro j hj hj'
    simp only [mem_range] at hj hj'
    unfold abe;exact if_neg (fun h => hj' ((hl' j (by omega)).mp h))
  rw [ht]
  cases s with
  | zero =>
    left;simpa only [start_zero,range_zero,sum_empty,add_zero] using hd
  | succ k =>
    obtain ⟨r,hr⟩:=H.row t n k (by omega) hτ (fun j hj => by have:=hh j (Nat.lt_succ_of_le hj);omega)
    exact Or.inr ⟨r,hr.trans hd⟩
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Gauss MvPolynomial abk.Geometry baw baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable{e i j k τ t c n p M N i₀:ℕ}{q:baG}{μ:ℚ}
def dZw(e:ℕ)(q:baG)(i a c n:ℕ):=
 aNd 0 a n 0 (aha q i 0)+dZz a c (limit q i) n (fun j=>dZK e q i (j+1))
lemma dZF{q:baG}{i a c n:ℕ}(hpos:∀j,0≤dZK e q i (j+1))(h:n<a):
  aha q i 0≤dZw e q i a c n:=by
 unfold dZw
 have h₁:=dZB (N:=limit q i) (x:=fun j=>dZK e q i (j+1))
  (fun j _=>hpos j) a c n
 exact le_add_of_le_of_nonneg (by simp[aNd,h]) h₁
lemma dZG{q:baG}{i a c n:ℕ}(hpos:∀j,0≤dZK e q i (j+1))(hc:0<c)(h:a≤n):
  dZK e q i (min (limit q i) ((n-a)/c)+1)≤dZw e q i a c n:=by
 unfold dZw
 refine le_add_of_nonneg_of_le (dZH (dZM ..) ..) ?_
 by_cases h₀:limit q i≤(n-a)/c
 · rw[min_eq_left h₀,dZK,dZE,dZL q i _ le_rfl]
   refine le_trans (sub_le_self _ (Nat.cast_nonneg _)) ?_
   exact dZB (fun j _=>hpos j) _ _ _
 rw[min_eq_right (le_of_not_ge h₀)]
 refine dZA (fun j _=>hpos j) (lt_of_not_ge h₀) ?_ ?_
 · have:=Nat.mul_div_le (n-a) c
   omega
 have ha:=Nat.mod_add_div (n-a) c
 have hb:=Nat.mod_lt (n-a) hc
 rw[Nat.mul_succ]
 omega
lemma dZt.mono{a b:ℚ}(h:dZt e q i τ t c n p M μ a)(hab:a≤b):
  dZt e q i τ t c n p M μ b:=by
 rcases h with h|⟨r,h⟩
 · exact Or.inl (h.trans hab)
 exact Or.inr ⟨r,h.trans hab⟩
def normalized(e:ℕ)(q:baG)(i t c n:ℕ)(W:ℕ→ℕ→ℚ):=
 dZw e q i (t*i) c n + ∑j∈range (limit q i+1),abe W (t*i) c n j
theorem dZu.apply{z:dZs (limit q i) c}{W:ℕ→ℕ→ℚ}
  (H:dZu e q i τ c p M μ z W)(hc:0<c)(hτ:0<τ)
  (hpos:∀j,0≤dZK e q i (j+1))(t n:ℕ):
  dZt e q i τ t c n p M μ (normalized e q i t c n W):=by
 unfold normalized
 by_cases ht:n<t*i
 · exact(H.control t n hτ (Nat.zero_le _) (by intros;omega)).mono
    (add_le_add_left (show dZK e q i 0≤dZw e q i (t*i) c n from
     (start_zero ..).le.trans (dZF hpos ht)) _)
 have hn:=Nat.le_of_not_lt ht
 have hh (j) (hj:j≤limit q i):
   t*i+c*j≤n↔j< min (limit q i) ((n-t*i)/c)+1:=by
  rw[Nat.lt_succ_iff,le_min_iff,and_iff_right hj,Nat.le_div_iff_mul_le hc,mul_comm j]
  omega
 exact(H.control t n hτ (Nat.succ_le_succ (min_le_left ..)) hh).mono
  (add_le_add_left (dZG hpos hc hn) _)
lemma dZN(W:ℕ→ℕ→ℚ)(u c j N:ℕ):
  ∑n∈range N,abe W u c n j= ∑m∈range (N-(u+c*j)),W j m:=by
 induction N with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,ih]
  unfold abe
  split
  next h=>
   rw[show n+1-(u+c*j)=n-(u+c*j)+1 by omega,sum_range_succ,
    show n-u-c*j=n-(u+c*j) by omega]
  next h=>rw[add_zero,show n.succ-(u+c*j)=n-(u+c*j) by omega]
lemma dZx(hpos:∀j,0≤dZK e q i (j+1))(u c N:ℕ):
  ∑n∈range N,dZw e q i u c n≤(u:ℚ)*aha q i 0 +
   c*(∑j∈range (limit q 0),dZK e q i (j+1)):=by
 have hlim:limit q i≤limit q 0:=by unfold limit baG.depth baG.agE;omega
 unfold dZw
 rw[sum_add_distrib]
 refine add_le_add (dZI (dZM ..) ..) ?_
 refine(dZC (x:=fun j=>dZK e q i (j+1)) (N:=limit q i)
  (fun j _=>hpos j) _ _ _).trans ?_
 exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
  (range_mono hlim) (fun j _ _=>hpos j)) (Nat.cast_nonneg _)
def a4T(e:ℕ)(q:baG)(I₀:ℕ):ℕ:=
 ∑i∈range I₀, ∑j∈range (limit q 0),aqm e q i (j+1) (j+1)
def dZD(e:ℕ)(q:baG)(t c I₀:ℕ):=
 t*(∑i∈range I₀,dZJ q (i+1) 0) +
  c*((∑j∈range (limit q 0),dZJ q 0 (j+1))-(a4T e q I₀:ℚ))
lemma dZy{I₀:ℕ}(hpos:∀i j,0≤dZK e q i (j+1))(t c N:ℕ):
  (∑i∈range I₀, ∑n∈range N,dZw e q i (t*i) c n)≤dZD e q t c I₀:=by
 refine(sum_le_sum (fun i _=>dZx (hpos i) (t*i) c N)).trans ?_
 unfold dZD a4T dZK dZE
 simp only[Nat.cast_mul,Nat.cast_sum,sum_sub_distrib,sum_add_distrib,mul_assoc,←mul_sum]
 refine add_le_add (mul_le_mul_of_nonneg_left (dZO ..) (Nat.cast_nonneg _))
  (mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (Nat.cast_nonneg _))
 rw[sum_comm]
 exact sum_le_sum fun _ _=>tail_sum ..
def Covers(e:ℕ)(q:baG)(i τ c p M:ℕ)(μ:ℚ)(weights:ℕ→ℚ):Prop:=
 ∃(z:dZs (limit q i) c) (W:ℕ→ℕ→ℚ),dZu e q i τ c p M μ z W ∧
  ∀j≤limit q i, ∀N, ∑x∈range N,W j x≤weights j
theorem dWr{I₀:ℕ}(W:ℕ→ℕ→ℚ)
  (hpos:∀i j,0≤dZK e q i (j+1))(hc:0<c)(hτ:0<τ)
  (hcovers:∀i<I₀,Covers e q i τ c p M μ (W i))(t:ℕ):
  dZr e q τ t c p M I₀ μ
   (dZD e q t c I₀ + ∑i∈range I₀, ∑j∈range (limit q i+1),W i j):=by
 let a:ℕ→ℕ→ℕ→ℚ:=fun i=>if h:i<I₀ then (hcovers i h).choose_spec.choose else 0
 refine⟨fun i n=>normalized e q i t c n (a i), ?_,?_⟩
 · intro i hi n
   simp only[a,dif_pos hi]
   exact(hcovers i hi).choose_spec.choose_spec.1.apply hc hτ (hpos i) t n
 intro N
 unfold normalized
 rw[sum_comm]
 simp only[sum_add_distrib]
 refine add_le_add (dZy hpos t c N) (sum_le_sum ?_)
 intro i hi
 rw[sum_comm]
 apply sum_le_sum
 intro j hj
 rw[dZN]
 have hi':=mem_range.mp hi
 simp only[a,dif_pos hi']
 exact(hcovers i hi').choose_spec.choose_spec.2 j (Nat.le_of_lt_succ (mem_range.mp hj)) _
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Gauss MvPolynomial abk.Geometry baw baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
open baw.avW.Mixed
def tagged(a b B:ℕ):baG:=⟨5,1,a,b,2127239393,B,88021,28892⟩
def d0o(b:ℕ):ℕ:=
 if b=1 then 690000 else
 if b=2 then 680000 else
 if b=3 then 670000 else
 if b=4 then 660000 else
 if b=5 then 650000 else
 if b=6 then 640000 else
 if b=7 then 630000 else
 if b=8 then 620000 else
 if b=9 then 600000 else
 if b=10 then 590000 else
 if b=11 then 570000 else
 if b=12 then 560000 else
 if b=13 then 540000 else
 if b=14 then 520000 else
 if b=15 then 510000 else
 if b=16 then 490000 else
 if b=17 then 470000 else
 if b=18 then 450000 else
 if b=19 then 430000 else
 0
def d0n(e b:ℕ):ℕ:=
 if e=3∧b=1 then 746271655917224623324 else
 if e=3∧b=2 then 743794527318570192320 else
 if e=3∧b=3 then 741317398719915761316 else
 if e=3∧b=4 then 738840270121261330312 else
 if e=3∧b=5 then 736363141522606899308 else
 if e=3∧b=6 then 733886012923952468304 else
 if e=3∧b=7 then 731408884325298037300 else
 if e=3∧b=8 then 728931755726643606296 else
 if e=3∧b=9 then 710587393705420427586 else
 if e=3∧b=10 then 708110265106765996582 else
 if e=3∧b=11 then 689765903085542817871 else
 if e=3∧b=12 then 687288774486888386867 else
 if e=3∧b=13 then 668944412465665208157 else
 if e=3∧b=14 then 650600050444442029446 else
 if e=3∧b=15 then 648122921845787598442 else
 if e=3∧b=16 then 629778559824564419731 else
 if e=3∧b=17 then 611434197803341241021 else
 if e=3∧b=18 then 593089835782118062310 else
 if e=3∧b=19 then 574745473760894883600 else
 if e=4∧b=1 then 823852869777889594834 else
 if e=4∧b=2 then 820246554664546372090 else
 if e=4∧b=3 then 816640239551203149347 else
 if e=4∧b=4 then 813033924437859926604 else
 if e=4∧b=5 then 809427609324516703861 else
 if e=4∧b=6 then 805821294211173481118 else
 if e=4∧b=7 then 802214979097830258375 else
 if e=4∧b=8 then 798608663984487035632 else
 if e=4∧b=9 then 778010681157498582850 else
 if e=4∧b=10 then 774404366044155360107 else
 if e=4∧b=11 then 753806383217166907325 else
 if e=4∧b=12 then 750200068103823684582 else
 if e=4∧b=13 then 729602085276835231800 else
 if e=4∧b=14 then 709004102449846779018 else
 if e=4∧b=15 then 705397787336503556275 else
 if e=4∧b=16 then 684799804509515103493 else
 if e=4∧b=17 then 664201821682526650711 else
 if e=4∧b=18 then 643603838855538197929 else
 if e=4∧b=19 then 623005856028549745148 else
 0
def d0m(s v:ℕ):Prop:=(s=1086∧v=0)∨(s=1000∧v=3)∨(s=0∧v=20)
def c6z(e b B V:ℕ):Prop:=
 ∀a h s v:ℕ,1≤a→a≤80→1097≤h→h≤1144→d0m s v →
  36*(dZD e (tagged a b B) (2*h) (3*(h-v)) 17605 +
   (bb9:ℚ)*(↑(47207+h-2*s:ℕ):ℚ)*V) <
    (Mixed.aaP 64468 88021 28892 4776 2127239392 (B-1) h:ℚ)
def ajS:Prop:=
 ∀e b:ℕ,(e=3∨e=4)→1≤b→ b≤19→c6z e b (d0o b) (d0n e b)
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Gauss MvPolynomial abk.Geometry baw baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
open ahj
structure a5l where
 e:ℕ
 b:ℕ
 B:ℕ
 steps:ℕ
 u:ℕ
 g:ℕ
 v:ℕ
 h:ℕ
 a:ℕ
 d:ℕ
def a5l.Valid(z:a5l):Prop:=
 (z.e=3∨z.e=4)∧1≤z.b∧z.b≤19∧430000≤z.B∧z.B≤690000∧0<z.steps ∧
 15*(z.g+z.steps*z.h)<1000000∧80*z.steps*z.d≤3000000∧80*z.steps*z.h≤6000000
instance (z:a5l):Decidable z.Valid:=by unfold a5l.Valid;infer_instance
def a5l.M(z:a5l):=32008163-2900*z.b
def a5l.d0B(z:a5l)(i j:ℕ):ℤ:=
 if i<14782 then (z.u:ℤ)-z.a*i-z.g*j else 0
def a5l.d0D(z:a5l)(i j:ℕ):ℤ:=
 if i<14782 then (z.v:ℤ)-z.d*i-z.h*j else 0
def a5l.fixed(z:a5l)(i j:ℕ):ℕ:=
 let w:=28892-i
 let d:=88021-5*i
 let v:=z.d0D i j
 let H:=2*(d+4*w+1-(9+z.e)*j)+z.e*(w-2*j)
 let zco:=(w+1-2*j)*(2*d+2-w)
 let r:=2127239393*(z.B-z.b*i)
 let R:=H*r+zco*(z.b*2127239393+80*z.B)
 let W:=3000000*(w-2*j)+(3000000*((w:ℤ)-2*j)-80*z.steps*v).toNat+24000000
 6000000*((z.d0B i j).toNat+22)*R+(z.steps*v.toNat+22)*z.e*r*W
def d0U(i m:ℕ)(x:Bool):=if x then i+m-1 else i
def a5l.base(z:a5l)(i j m n:ℕ):=
 let S:=z.fixed i j+z.fixed i (j+n-1)+z.fixed (i+m-1) j+z.fixed (i+m-1) (j+n-1)
 let d:=48000000000000*2130706433
 520000000*m*n+(m*n*S+(d-1))/d
def a5l.count(z:a5l)(i:ℕ):=if i<14782 then z.steps else 0
def a5l.d3a(z:a5l)(i t:ℕ):=if i<14782 then t else z.steps
def a5l.cap(z:a5l)(i j t:ℕ):ℕ:=
 if t=z.steps then (if i<16350 then (28892-i+1)/2 else 88021-5*i)
 else let d:=1000000-15*z.g
    j+(15*(t+1)*(z.d0D i j).toNat+(d-1))/d
def d38(i:ℕ):=if i<16350 then 28892-i else 2*(88021-5*i)
def a5l.dy(z:a5l)(i j t:ℕ):ℕ:=
 88021-5*i+4*d38 i+z.e*z.cap i j t-(9+2*z.e)*j
def a5l.ty(z:a5l)(i j t:ℕ):ℕ:=
 z.B-z.b*i+z.b*((d38 i-2*j)+(z.cap i j t-2*j))
def a5l.opposite(z:a5l)(xco:ℕ):ℕ:=
 let d:=4*z.M*xco
 (1000000000000000000+(d-1))/d
def a5l.radius(z:a5l)(i j t xco:ℕ):ℕ:=
 max (253*z.dy i j t) ((xco*z.dy i j t+z.opposite xco*z.ty i j t+999)/1000)
def a5l.volume(z:a5l)(i j t:ℕ):=z.dy i j t*z.ty i j t
def a5l.aBV(z:a5l)(i j m n t xco:ℕ):air:=
 let hu:=0<z.d0B i j+z.d0B (i+m-1) (j+n-1)
 let hv:=0<z.d0D i j+z.d0D (i+m-1) (j+n-1)
 { V:=fun x y=>z.volume (d0U i m x) (d0U j n y) t
   R:=fun x y=>z.radius (d0U i m x) (d0U j n y) t xco
   u:=fun x y=>
    (if hu then z.d0B (d0U i m x) (d0U j n y) else 0) +
     t*(if hv then z.d0D (d0U i m x) (d0U j n y) else 0)
   v:=fun x y=>
    ↑( (z.d0B (d0U i m x) (d0U j n y)).toNat +
     (t+1)*(z.d0D (d0U i m x) (d0U j n y)).toNat+22:ℕ)
   tail:=decide (t=z.steps) }
def d5i(w t:ℕ):=w >>> (77*t)
def arm(w t:ℕ):=(d5i w t >>> 55)%4194304
def bhv(w t:ℕ):=Cut.unpack (d5i w t)
def a5l.check(z:a5l)(i j m n w t:ℕ):Prop:=
 let k:=z.d3a i t
 let xco:=arm w t
 0<xco∧(bhv w t).Valid (z.aBV i j m n k xco) ∧
  ∀x y:Bool,z.radius (d0U i m x) (d0U j n y) k xco≤130000000 ∧
   z.ty (d0U i m x) (d0U j n y) k≤1299999
instance (z:a5l) (i j m n w t:ℕ):Decidable (z.check i j m n w t):=by
 unfold a5l.check
 dsimp only
 infer_instance
def valid(z:a5l)(i j m n w:ℕ):Prop:=
 0< m∧0<n∧i+m≤17605∧(14782≤ i∨i+m≤14782) ∧
  (16350≤ i∨i+m≤16350) ∧
  ∀t∈range (z.count i+1),z.check i j m n w t
instance (z:a5l) (i j m n w:ℕ):Decidable (valid z i j m n w):=by
 unfold valid
 infer_instance
def aav(z:a5l)(i j m n w:ℕ):ℕ:=
 z.base i j m n + ∑t∈range (z.count i+1),
  (bhv w t).fee (z.aBV i j m n (z.d3a i t) (arm w t)) m n
def d2U(z:a5l)(V:ℕ):Prop:=
 ∀weight:ℕ→ℕ→ℚ,(∀i j,0≤weight i j) →
  (∀i j m n w:ℕ,valid z i j m n w →
   (∑r∈range m, ∑s∈range n,weight (i+r) (j+s))≤(aav z i j m n w:ℚ)) →
  (∑i∈range 17605, ∑j∈range (min (88021-5*i) ((28892-i)/2)+1),
   weight i j)≤V
def dcu:Prop:=
 ∀e b:ℕ,(e=3∨e=4)→1≤b→ b≤19 →
  ∃z:a5l,z.e=e∧z.b=b∧z.B=d0o b∧z.Valid∧d2U z (d0n e b)
end ahk.Geo.ahm.ahl.dZv
end
end

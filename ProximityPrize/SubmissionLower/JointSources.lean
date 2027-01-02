import ProximityPrize.SubmissionLower.Sky027
import ProximityPrize.SubmissionLower.FlowTileSum
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 100000
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- AtlasCoarse71 -/
section
section
noncomputable section
namespace baw.baA
section
open Finset abk.Geometry
open scoped Classical
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→hJd τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
variable{L:ι→Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable{lim:κ→ℕ}{ℓ:ι→ℚ}
variable[Infinite F]
section
theorem hJH.utE(H:hJH N π D Λ)(ht:t≤N.T)
  (p : aCN D (ak5 N π t) ⊥ 4 d) (he : (t:ℚ)/Λ = «Z»+u)
  (hu:0<u)(hs:0<s)
  (hn:∀i∈U, ∀k∈U,L i≤L k→i=k)
  (hh : ∀ i ∈ U, boa N π D Λ (d 0) 4 (L i) (z i) (q i) 2 (usZ («Z»+u) «Z» s))
  (hz : ∀ i ∈ U, «Z» ≤ z i) :
  ahk.oA8 U q z («Z»+u) («Z»+s) ≤ stream (nxn (clip u s) 0 0 u s) 4 (ratio d) := by
 let U' := U.filter (fun i => z i < min («Z»+u) («Z»+s))
 have hl:U'⊆U:=filter_subset _ _
 have hx (i) (hi : i ∈ U') : z i < «Z»+u ∧ z i < «Z»+s := lt_min_iff.mp (mem_filter.mp hi).2
 have h₁ := H.sum (L:=L) (U:=U') (low:=fun _ => usZ («Z»+u) «Z» s) (k:=fun _ => 2)
  ht p he (fun i hi j hj=>hn i (hl hi) j (hl hj)) (fun i hi=>hh i (hl hi))
  (by
   intro i hi j hj hk
   interval_cases j
   · exact(hx i hi).2.le
   exact(hx i hi).1.le)
  (by intros;exact le_rfl) (us6 (usL hu hs).le le_rfl le_rfl u s)
  (fun i hi=>us1 hu (hz i (hl hi)) (hx i hi).1 s)
 apply le_of_eq_of_le _ h₁
 unfold ahk.oA8
 refine(sum_subset hl ?_).symm.trans (sum_congr rfl ?_)
 · intro i hi ho
   have he : min («Z»+u) («Z»+s) ≤ z i := le_of_not_gt (fun h => ho (mem_filter.mpr ⟨hi,h⟩))
   rw[max_eq_left (sub_nonpos.mpr he),mul_zero,mul_zero]
 intro i hi
 rw[us0,max_eq_right (sub_nonneg.mpr (hx i hi).1.le),
  max_eq_right (sub_nonneg.mpr (mem_filter.mp hi).2.le)]
theorem hJH.utF(H:hJH N π (fy4 e F lim) Λ)(ht:t≤N.T)
  (p:fyv e lim (fyZ F π (N.V t)) 4 R d)
  (he : (t:ℚ)/Λ = a) (hu : «Z» < a) (hs : 0 < s) (hS : 0 < S)
  (hn:∀i∈U, ∀k∈U,L i≤L k→i=k)
  (hh : ∀ i ∈ U, boa N π (fy4 e F lim) Λ (d 0) 4 (L i) (z i) (q i/S) 2 (usZ a «Z» s))
  (hz : ∀ i ∈ U, «Z» ≤ z i) :
  ahk.oA8 U q z a («Z»+s) ≤ S *
   (if a-«Z» ≤ s then p.four.r₁ - p.four.r₂ else
    (1-p.four.r₁)+(s/(a-«Z»))*(p.four.r₁-p.four.r₂)) := by
 have ha : (t:ℚ)/Λ = «Z»+(a-«Z») := by rw [he];ring
 have hh':=H.utE (q:=fun i=>q i/S) ht p.d3a ha (sub_pos.mpr hu) hs hn
  (by simpa only[add_sub_cancel] using hh) hz
 rw[add_sub_cancel,p.utd (sub_pos.mpr hu)] at hh'
 rw[mul_comm S,←div_le_iff₀ hS]
 unfold ahk.oA8 at hh' ⊢
 rw[div_eq_mul_inv,sum_mul]
 refine le_of_eq_of_le (Finset.sum_congr rfl ?_) hh'
 intro i _
 ring
end
/- AtlasPressure71 -/
section
def kCr («Z» B₀ : ℚ) (k : ℕ) := if k = 0 then «Z»-B₀ else «Z»
def share(B₀:ℚ)(k:ℕ)(r q:ℚ):=if k=0 then (r+B₀)*B₀*q else r*q
theorem utS(hb:0≤B₀)(hl:0≤u)(hq:0≤x)(n:ℕ):
  0≤ share B₀ n u x:=by unfold share;split<;>positivity
theorem utR (k : ℕ) (hk : k ≤ 1) («Z» : ℚ) (hu : 0 < u) (hs : 0 < s) (hb : 0 ≤ B₀)
  (hl:0≤x)(hr:x≤ahk.kCt s)(hq:0≤a):
  share B₀ k x a*u*min u s*min u (ahk.kCt s)/ahk.kCt s ≤
   arh («Z»+u) (kCr «Z» B₀ k) (kCu («Z»+u) «Z» s x) a k 4 := by
 interval_cases k
 · simp only[share,kCr,ite_true]
   rw[usP hu]
   exact ahk.ubt hu.le hs hl hr hb hq
 simp only[share,kCr,one_ne_zero,ite_false,ute]
 exact ahk.ubv hu.le hs hl hr hq
theorem hJH.kCv(H:hJH N π D Λ)(ht:t≤N.T)
  (p : aCN D (ak5 N π t) ⊥ 4 d) (he : (t:ℚ)/Λ = «Z»+u)
  (hu:0<u)(hs:0<s)(hb:0≤B₀)
  (hn:∀i∈U, ∀k∈U,L i≤L k→i=k)
  (hh : ∀ i ∈ U, boa N π D Λ (d 0) 4 (L i) (kCr «Z» B₀ (k i)) (q i) (k i)
   (kCu («Z»+u) «Z» s (ℓ i)))
  (hk:∀i∈U,k i≤1)(hl:∀i∈U,0≤ℓ i)(hr:∀i∈U,ℓ i≤ahk.kCt s):
  (∑i∈U,share B₀ (k i) (ℓ i) (q i))*u*min u s*min u (ahk.kCt s)/ahk.kCt s≤ stream (usQ u s B₀) 4 (ratio d):=by
 have hz (i : ι) : «Z»-B₀ ≤ kCr «Z» B₀ (k i) ∧ kCr «Z» B₀ (k i) ≤ «Z» := by
  unfold kCr;split<;>constructor<;>linarith
 have hh':=H.sum ht p he hn hh
  (by
   intro i hi j hj _
   apply(hz i).2.trans
   have:=hl i hi
   interval_cases j<;>simp[kCu]<;>linarith)
  (by intro i _;exact le_rfl) (usT hu hs hb)
  (fun i hi=>usJ hu hs (hz i).1 (hz i).2 (hk i hi) (hr i hi))
 apply le_trans _ hh'
 rw[div_eq_mul_inv,sum_mul,sum_mul,sum_mul,sum_mul]
 exact sum_le_sum fun i hi=>by
  rw[←div_eq_mul_inv]
  exact utR _ (hk _ hi) «Z» hu hs hb (hl i hi) (hr i hi) (hh i hi).nonneg
theorem hJH.utk(H:hJH N π (fy4 e F lim) Λ)(ht:t≤N.T)
  (p:fyv e lim (fyZ F π (N.V t)) 4 R d)
  (he : (t:ℚ)/Λ = a) (hu : «Z» < a) (hs : 0 < s) (hb : 0 ≤ B₀)
  (hn:∀i∈U, ∀k∈U,L i≤L k→i=k)
  (hh : ∀ i ∈ U, boa N π (fy4 e F lim) Λ (d 0) 4 (L i) (kCr «Z» B₀ (k i))
   (q i) (k i) (kCu a «Z» s (ℓ i)))
  (hk:∀i∈U,k i≤1)(hl:∀i∈U,0≤ℓ i)(hr:∀i∈U,ℓ i≤ahk.kCt s):
  ahk.ubp R (a-«Z») s B₀ (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) := by
 have ha : (t:ℚ)/Λ = «Z»+(a-«Z») := by rw [he];ring
 have hh':=H.kCv (ℓ:=ℓ) (k:=k) (q:=q) ht p.d3a ha (sub_pos.mpr hu) hs hb hn
  (by simpa only[add_sub_cancel] using hh) hk hl hr
 rw[p.kCO (sub_pos.mpr hu) hb] at hh'
 exact⟨p.four,hh'⟩
end
end
/- AtlasTandem71 -/
section
open Finset
open scoped Classical
variable{f g:ℕ→ℤ}{a b:ℤ}{n:ℕ}
theorem utr(f:ℕ→ℤ)(a b:ℤ)(d m:ℕ):
  (diff^[d+1] fun i:ℕ=>((i:ℤ)*a+b)*f i) m =
   ((m:ℤ)*a+b)*(diff^[d+1] f m)+(d+1:ℤ)*a*(diff^[d] f (m+1)):=by
 induction d generalizing m with
 | zero=>
  simp only[Function.iterate_succ_apply',Function.iterate_zero_apply,diff,Nat.cast_add,Nat.cast_one]
  ring
 | succ d ih=>
  rw[Function.iterate_succ_apply',diff,ih,ih]
  simp only[Function.iterate_succ_apply',diff,Nat.cast_succ]
  ring
theorem ssE(h:Coeff f n a)(x y:ℤ):
  Coeff (fun i:ℕ=>(i*x+y)*f i) (n+1) ((n+1:ℤ)*x*a):=by
 obtain⟨k,hk⟩:=h
 refine⟨k,?_⟩
 intro m hm
 rw[utr,Function.iterate_succ_apply',diff,hk m hm,hk (m+1) (by omega)]
 ring
theorem ssF(h:Coeff f n a)(h':Coeff g n b):
  Coeff (fun i=>f i+g i) n (a+b):=by
 have he (d i:ℕ):(diff^[d] fun i=>f i+g i) i=diff^[d] f i+diff^[d] g i:=by
  induction d generalizing i with
  | zero=>rfl
  | succ d ih=>simp only[Function.iterate_succ_apply',diff,ih];ring
 obtain⟨u,hu⟩:=h
 obtain⟨v,hv⟩:=h'
 exact⟨u+v,fun i hi=>by rw[he,hu _ (by omega),hv _ (by omega)]⟩
structure utg(f g:ℕ→ℤ) (n:ℕ) (a b:ℤ):Prop where
 top:Coeff f (n+1) (((n+1).factorial:ℤ)*a)
 lower:Coeff (fun i=>f i-g i) n ((n.factorial:ℤ)*b)
theorem utg.start(x z:ℤ):
  utg (fun i=>i*x+1) (fun i=>i*x+1-z) 0 x z:=by
 constructor
 · refine⟨0,fun m _=> ?_⟩
   simp[diff];ring
 · refine⟨0,fun m _=> ?_⟩
   simp
theorem utg.step(h:utg f g n a b)(x z:ℤ):
  utg (fun i=>(i*x+1)*f i) (fun i=>(i*x+1-z)*g i)
   (n+1) (x*a) (x*b+z*a):=by
 constructor
 · convert ssE h.top x 1 using 1
   rw[Nat.factorial_succ (n+1)]
   push_cast;ring
 · have he:(fun i=>(i*x+1)*f i-(i*x+1-z)*g i) =
     (fun i=>(i*x+(1-z))*(f i-g i)+z*f i):=by funext i;ring
   rw[he]
   convert ssF (ssE h.lower x (1-z)) (swN h.top z) using 1
   rw[Nat.factorial_succ n];push_cast;ring
def ou3(x y:ℕ):ℤ:=14448^2*(2*x-y)+2*14448*73576*y
theorem utg.jets(x y:ℕ):
  utg (fun q=>(q*14448+1:ℤ)^2*(q*73576+1))
   (fun q=>(q*14448+1-y:ℤ)^2*(q*73576+1-2*x+y)) 2 (14448^2*73576) (ou3 x y):=by
 have h:=((utg.start 73576 (2*x-y)).step 14448 y).step 14448 y
 convert h using 1<;>first | funext i;ring | unfold ou3;ring | ring
theorem utg.none(A:Fin 0→ℕ)(x y:ℕ)(z:Fin 0→ℕ):
  Coeff (uos A x y z) 2 (2*ou3 x y):=by
 unfold uos
 simpa[Nat.factorial] using (utg.jets x y).lower
theorem utg.one(A:Fin 1→ℕ)(x y:ℕ)(z:Fin 1→ℕ):
  Coeff (uos A x y z) 3
   (6*(((A 0:ℤ)+1)*ou3 x y+2*z 0*(14448^2*73576))):=by
 have hh:=((utg.jets x y).step ((A 0:ℤ)+1) (2*z 0)).lower
 convert hh using 1
 · funext q
   simp only[uos,Fin.prod_univ_one]
   ring
 · norm_num[Nat.factorial]
theorem utg.two(A:Fin 2→ℕ)(x y:ℕ)(z:Fin 2→ℕ):
  Coeff (uos A x y z) 4
   (24*(((A 1:ℤ)+1)*(((A 0:ℤ)+1)*ou3 x y+2*z 0*(14448^2*73576)) +
    2*z 1*(((A 0:ℤ)+1)*(14448^2*73576)))):=by
 have hh:=(((utg.jets x y).step ((A 0:ℤ)+1) (2*z 0)).step
  ((A 1:ℤ)+1) (2*z 1)).lower
 convert hh using 1
 · funext q
   simp only[uos,Fin.prod_univ_two]
   ring
 · norm_num[Nat.factorial]
end
end baw.baA
end
end
/- AtlasRate71 -/
section
noncomputable section
namespace baw.baA
open Finset ahk
open scoped Classical
variable{ι:Type}{U:Finset ι}{W b cost a val:ι→ℚ}
variable {G V D C y H «Y» : ℚ}
def charge(G V D C W:ℚ):ℚ:=W*D/(G*V*(C*88024)^2)
def normalized(y D:ℚ):ℚ:=y*88024/D
theorem kCs(hG:0<G)(hV:0<V)(hD:0<D)(hC:0<C)
  {w:ℚ}(hw:0≤w):0≤charge G V D C w:=by unfold charge;positivity
theorem rpT(hG:0<G)(hV:0<V)(hD:0<D)(hC:0<C)
  (hv:∀i∈U,charge G V D C (W i)*b i≤val i)
  (ha:∀i∈U,0≤a i)
  (ht:D*(∑i∈U,a i*val i)≤y^2):
  (∑i∈U,W i*(a i*b i/C^2))≤G*V*normalized y D^2:=by
 let m:=G*V*88024^2/D
 have he:G*V*normalized y D^2=m*(y^2/D):=by
  unfold m normalized
  field_simp
 rw[he]
 refine le_trans ?_ (mul_le_mul_of_nonneg_left
  ((le_div_iff₀ hD).mpr (by rw[mul_comm];exact ht)) (by unfold m;positivity))
 rw[Finset.mul_sum]
 refine Finset.sum_le_sum fun i hi=> ?_
 have hh:=mul_le_mul_of_nonneg_left (hv i hi)
  (mul_nonneg (show 0≤ m by unfold m;positivity) (ha i hi))
 simp only[mul_assoc] at hh
 refine(le_of_eq ?_).trans hh
 unfold m charge
 field_simp
theorem uts(hG:0<G)(hV:0<V)(hD:0<D)(hC:0<C)
  (hv:∀i∈U,charge G V D C (W i)*b i≤val i)
  (ha:∀i∈U,0≤a i)
  (ht:D*(∑i∈U,a i*val i)≤y^2)
  (hd : «Y» ≤ normalized y D)
  (hq:∀i∈U,cost i*(cost i-C)≤a i*b i)
  (hl : ∀ i ∈ U, cost i / C ≤ normalized y D / «Y» ∨
   (G*C)*(cost i-C)≤a i*b i):
  ubo U W (fun i=>cost i/C) (fun i=>a i*b i/C^2)
   G V (normalized y D) «Y» := by
 refine⟨hd,?_,?_,rpT hG hV hD hC hv ha ht⟩
 · intro i hi
   rw[le_div_iff₀ (sq_pos_of_pos hC)]
   refine(le_of_eq ?_).trans (hq i hi)
   field_simp
 · intro i hi
   exact(hl i hi).imp_right fun h=>(le_div_iff₀ (sq_pos_of_pos hC)).mpr
    ((le_of_eq (by field_simp)).trans h)
theorem dOR{a b C:ℕ}{v:ℚ}(h:(a:ℚ)*((a-C:ℕ):ℚ)≤v*b):
  (a:ℚ)*((a:ℚ)-C)≤v*b:=by
 refine(mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans h
 rw[sub_le_iff_le_add]
 exact_mod_cast (show a≤a-C+C by omega)
theorem kCK{k:ℕ}{q:ℕ→ℚ}
  (hD:0<D)(h:(∑i∈range k,q i)+H≤D):
  (∑i∈range k,1/88024*normalized (q i) D)≤1-H/D:=by
 simp only[normalized,div_eq_mul_inv,←Finset.mul_sum,←Finset.sum_mul]
 field_simp
 linarith
theorem kCN {«X» «Z» : ℚ}
  (hG:0<G)(hV:0<V)(hD:0<D)(hC:0<C)
  (hw:∀i∈U,0≤W i)
  (hv:∀i∈U,a i≤cost i/(C*88024))
  (hn:∀i∈U,0≤a i)
  (h:(∑i∈U,charge G V D C (W i)*cost i^2)≤H)
  (hb : D * (H + «Z») ≤ «X» ^ 2) :
  (∑ i ∈ U, W i * a i ^ 2) ≤ G*V*((«X»/D)^2-«Z»/D) := by
 have hm:0≤G*V/D:=by positivity
 have hh : H ≤ «X»^2/D-«Z» := by
  rw[le_sub_iff_add_le,le_div_iff₀ hD,mul_comm]
  exact hb
 have he : G*V*((«X»/D)^2-«Z»/D) = G*V/D*(«X»^2/D-«Z») := by field_simp
 rw[he]
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.trans hh) hm)
 rw[Finset.mul_sum]
 refine Finset.sum_le_sum fun i hi=> ?_
 refine(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn _ hi) (hv _ hi) 2) (hw _ hi)).trans_eq ?_
 unfold charge
 field_simp
theorem kCy{k:ℕ}{q:ℕ→ℕ}{a t z:ℕ}{v l:ℚ}(hC:0<C)
  (he:(∑i∈range k,q i)=a)(hv:v≤t/(C*88024))(hl:z/(C*88024)≤l):
  max 0 (v-l-∑i∈range k,1/88024*((q i:ℚ)/C))≤((t-z-a:ℕ):ℚ)/(C*88024):=by
 have hpos:0<C*88024:=by positivity
 refine max_le (by positivity) ?_
 have hs:(∑i∈range k,1/88024*((q i:ℚ)/C))=(a:ℚ)/(C*88024):=by
  rw[←he,Nat.cast_sum]
  simp only[div_eq_mul_inv,←Finset.mul_sum,←Finset.sum_mul]
  field_simp
 rw[hs]
 refine(sub_le_sub (sub_le_sub hv hl) le_rfl).trans ?_
 rw[←sub_div,←sub_div,div_le_div_iff_of_pos_right hpos,sub_le_iff_le_add,sub_le_iff_le_add]
 exact_mod_cast (show t≤t-z-a+a+z by omega)
end baw.baA
end
end
/- AtlasUnit71 -/
section
noncomputable section
namespace baw.baA
open Module Finset MvPolynomial abk.Geometry
open scoped Classical Pointwise
universe uK
variable{σ ι K:Type} [Field K][Fintype σ]
local notation "R" => MvPolynomial σ K
variable{M N:Submodule K (MvPolynomial σ K)}{f g:MvPolynomial σ K}
variable(E:(Fin 3 ⊕ ι) ≃ σ){D w m:ℕ}{A:ι→ℕ}
variable[Fintype ι][Infinite K]{L:Type} [Field L][Algebra K L]
variable{φ:MvPolynomial σ K →ₐ[K] L}{n:ℕ}
theorem utU{s:ℤ}(A:ι→ℕ)(hf:f≠0)(hd:Fintype.card σ=n+1)
  (ht:Coeff (uos A (wt (fsQ E) f) (wt (fsP E) f)
   (fun i=>wt (fsT E i) f)) n s):
  2*agx E (fy4 E K A) n f=s:=by
 rw[←uoe E _ hf hd]
 obtain⟨k,hk⟩:=uot E A hf
 have h:=uod E A (pow_ne_zero 2 hf) hd
 have he:=le_antisymm (h.compare ht ⟨k,fun i hi=>(hk i hi).le⟩)
  (ht.compare h ⟨k,fun i hi=>(hk i hi).ge⟩)
 unfold agx mixed;rw[he]
def ou2(x y:ℕ):ℚ:=(ou3 x y:ℚ)/88024^2
def pwN:ℚ:=92151602049024/682029720077824
def fzb(d:ℕ){κ:Type} [Fintype κ](A:κ→ℕ):=
 d.factorial*(14448^2*73576*∏i,(A i+1))
theorem pvw(x y:ℕ):
  ou2 x y=2*14448^2/88024^2*x+14448*(2*73576-14448)/88024^2*y:=by
 unfold ou2 ou3
 push_cast
 ring
theorem pvx(x y:ℕ):0≤ou2 x y:=by
 rw[pvw];exact add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
theorem fzh{E:(Fin 3 ⊕ Fin 0) ≃ σ}(A:Fin 0→ℕ)(hf:f≠0):
  normalized (agx E (fy4 E K A) 2 f) (fzb 3 A) =
   ou2 (wt (fsQ E) f) (wt (fsP E) f)/pwN:=by
 have hd:Fintype.card σ=2+1:=by rw[←Fintype.card_congr E];simp
 have h:=utU E A hf hd (utg.none _ _ _ _)
 rw[Int.cast_mul,Int.cast_ofNat] at h
 have he:=mul_left_cancel₀ (by norm_num:(2:ℚ)≠0) h
 rw[he]
 norm_num[normalized,fzb,ou2,pwN,Nat.factorial]
 ring
theorem fzi{E:(Fin 3 ⊕ Fin 1) ≃ σ}(A:Fin 1→ℕ)(hf:f≠0):
  normalized (agx E (fy4 E K A) 3 f) (fzb 4 A) =
   3/4*(ou2 (wt (fsQ E) f) (wt (fsP E) f)/pwN) +
   (wt (fsT E 0) f:ℚ)*88024/(4*((A 0:ℚ)+1)):=by
 have hd:Fintype.card σ=3+1:=by rw[←Fintype.card_congr E];simp
 have h:=utU E A hf hd (utg.one _ _ _ _)
 push_cast at h
 rw[show agx E (fy4 E K A) 3 f=_ from (eq_div_iff (by norm_num:(2:ℚ)≠0)).mpr
  ((mul_comm _ _).trans h)]
 simp only[normalized,fzb,Fin.prod_univ_one,ou2,pwN,Nat.factorial]
 push_cast
 field_simp
 ring
theorem pwO{E:(Fin 3 ⊕ Fin 2) ≃ σ}(A:Fin 2→ℕ)(hf:f≠0):
  normalized (agx E (fy4 E K A) 4 f) (fzb 5 A) =
   3/5*(ou2 (wt (fsQ E) f) (wt (fsP E) f)/pwN) +
   (wt (fsT E 0) f:ℚ)*88024/(5*((A 0:ℚ)+1)) +
   (wt (fsT E 1) f:ℚ)*88024/(5*((A 1:ℚ)+1)):=by
 have hd:Fintype.card σ=4+1:=by rw[←Fintype.card_congr E];simp
 have h:=utU E A hf hd (utg.two _ _ _ _)
 push_cast at h
 rw[show agx E (fy4 E K A) 4 f=_ from (eq_div_iff (by norm_num:(2:ℚ)≠0)).mpr
  ((mul_comm _ _).trans h)]
 simp only[normalized,fzb,Fin.prod_univ_two,ou2,pwN,Nat.factorial]
 push_cast
 field_simp
 ring
end baw.baA
end
end
/- AtlasFocus71 -/
section
noncomputable section
namespace baw.baA
open Finset abk.Geometry
open scoped Classical
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→hJd τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
variable{L:ι→Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable{lim:κ→ℕ}{ℓ:ι→ℚ}
variable[Infinite F]
variable{μ:ℚ}{rows:ahk.aeP μ}
structure Focus(N:Net K σ) (π:A →ₐ[K] B) (e:(Fin 3 ⊕ κ) ≃ τ) (lim:κ→ℕ)
  (Λ:ℚ)(n:ℕ){μ:ℚ}(rows:ahk.aeP μ):Prop where
 hE4:hJH N π (fy4 e F lim) Λ
 axa:∀i<rows.n,0<rows.R i→ ∃t d,t≤N.T∧(t:ℚ)/Λ=rows.level i ∧
  fyv e lim (fyZ F π (N.V t)) n (rows.R i) d
theorem Focus.kCH(p:Focus N π e lim Λ 4 rows)(hs:0<s)(hb:0≤B₀)
  (hn:∀i∈U, ∀k∈U,L i≤L k→i=k)
  (hh:∀i∈U, ∀a,boa N π (fy4 e F lim) Λ (fzb 4 lim) 4 (L i)
   (kCr «Z» B₀ (k i)) (q i) (k i) (kCu a «Z» s (ℓ i)))
  (hk:∀i∈U,k i≤1)(hl:∀i∈U,0≤ℓ i)(hr:∀i∈U,ℓ i≤ahk.kCt s):
  ahk.a6H rows «Z» s B₀ (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) := by
 intro i hi hr' hv
 obtain⟨t,d,ht,he,hd⟩:=p.axa i hi hr'
 apply p.hE4.utk ht hd he hv hs hb hn _ hk hl hr
 intro j hj
 rw[hd.volume]
 exact hh j hj _
theorem Focus.kBy (p : Focus N π e lim Λ 4 rows) (hs : 0 < s) (hz : 0 ≤ «Z») (hS : 0 < S)
  (hn:∀i∈U, ∀k∈U,L i≤L k→i=k)
  (hh:∀i∈U, ∀a,boa N π (fy4 e F lim) Λ (fzb 4 lim) 4 (L i)
   (z i) (q i/S) 2 (usZ a «Z» s))
  (hl : ∀ i ∈ U, «Z» ≤ z i) :
  ahk.kBq rows «Z» s S U q z := by
 refine⟨?_,hz,hs,?_⟩
 · intro i hi
   simpa[div_mul_cancel₀ _ hS.ne'] using mul_nonneg (hh i hi 0).nonneg hS.le
 intro V hV _ i hi hr hv
 obtain⟨t,d,ht,he,hd⟩:=p.axa i hi hr
 refine⟨hd.four,p.hE4.utF (L:=L) ht hd he hv hs hS
  (fun i hi j hj=>hn i (hV hi) j (hV hj)) ?_ (fun i hi=>hl _ (hV hi))⟩
 intro j hj
 rw[hd.volume]
 exact hh j (hV hj) _
end baw.baA
end
end
/- AtlasPhysicalFocus71 -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace baw.avW
open baw.baA abk.Geometry MvPolynomial
open dRp.adI (specialize mixed kfZ src)
open dRo.dTh (dVZ bb9)
open dZX.dZY (dZ1)
open dZV (dZZ)
open a6C (L a7X)
open K1 (K)
open ahk.Geo (kfg slots point Ω fAI fza System R Generic)
open abk.a5m abk.a5m.Orbit
open scoped Classical
variable{h i m a b:ℕ}{U:Submodule L dZ1}{P:dZ1}
variable{g:a5j}{t:Finset K}{w z:K}{d:Fin 5 →₀ ℕ}
open Module
variable{μ:ℚ}{rows:ahk.aeP μ}
variable{N:Net Ω (Fin 5)}{G C:ℕ}
def factor(C:ℕ):ℚ:=C*88024
structure Pattern(U:Submodule L dZ1) (h:ℕ) {μ:ℚ} (rows:ahk.aeP μ):Prop where
 num:rows.n=d20 h
 weight:rows.scale=(3*h*88024:ℕ)
 rank:rows.R=rrt U h
theorem aCO.utG(s:aCO g w t h U):Pattern U h s.first:=⟨rfl,rfl,rfl⟩
theorem aCO.utH(s:aCO g w t h U)(h':1515≤h):
  Pattern U h (s.second h'):=⟨rfl,rfl,rfl⟩
theorem abn.ptP(r:abn h a b):0<factor (3*h*b):=by
 have hh:0<h:=by have:=r.low;omega
 have:=r.pos
 unfold factor;positivity
theorem abn.level(r:abn h a b)(p:Pattern U h rows)(i:ℕ):
  ((b*(i+1):ℕ):ℚ)/factor (3*h*b)=rows.level i:=by
 rw[ahk.aeP.level,p.weight,factor]
 have hh:0<h:=by have:=r.low;omega
 have:=r.pos
 push_cast
 field_simp
<;>ring
theorem abn.box(r:abn h a b) (g w t j):
  (r.net g w t).V j≤ba8 slots Ω 88021 28892 aEO:=nl1 _ _ _ _ _
variable{τ κ F:Type} [Fintype τ][Fintype κ][Field F][Algebra Ω F]
variable{E:(Fin 3 ⊕ κ) ≃ τ}{lim:κ→ℕ}{n:ℕ}
variable{π:R →ₐ[Ω] MvPolynomial τ F}
theorem abn.focus(r:abn h a b)(p:Pattern U h rows)
  (hc:∀j,fyZ F π ((r.net g w t).V j)≤ba8 E F 88021 28892 lim)
  (hd:∀i<d20 h,0<rrt U h i →
   ∃d,fyv E lim (fyZ F π (full r g w t i)) n (rrt U h i) d):
  Focus (r.net g w t) π E lim (factor (3*h*b)) n rows:=by
 refine⟨⟨r.ptP,fun j _=>fyB E (hc j) (by decide) (by decide) (fun _=>le_rfl)⟩,?_⟩
 intro i hi hr
 rw[p.num] at hi
 rw[p.rank] at hr ⊢
 obtain⟨d,hd'⟩:=hd _ hi hr
 exact⟨b*(i+1),d,Nat.mul_le_mul_left b hi,r.level p i,hd'⟩
theorem aCO.ptN(s:aCO g w t h U)(r:abn h a b)(p:Pattern U h rows):
  Focus (r.net g w t) (dIt fza Ω) fyS (adu fy3 aEO) (factor (3*h*b)) 4 rows:=
 r.focus p (fun j=>fyx.fto (r.box g w t j)) (fun _ hi=>s.ptQ r hi)
theorem aCO.ptO(s:aCO g w t h U)(r:abn h a b)(p:Pattern U h rows):
  Focus (r.net g w t) (dIt fAI Ω) fyS (adu fAD aEO) (factor (3*h*b)) 4 rows:=
 r.focus p (fun j=>fAC.fto (r.box g w t j)) (fun _ hi=>s.ptR r hi)
theorem aCO.ptM(s:aCO g w t h U)(r:abn h a b)(p:Pattern U h rows):
  Focus (r.net g w t) (dIt slots Ω) fzd (adu fy2 aEO) (factor (3*h*b)) 3 rows:=
 r.focus p (fun j=>fyw.fto (r.box g w t j)) (fun _ hi=>s.three r hi)
theorem pt0(V:System):fyZ Ω (AlgHom.id Ω R) V=V:=by
 change Submodule.span Ω (V.map LinearMap.id:Set R)=_
 rw[Submodule.map_id,Submodule.span_eq]
theorem aCO.ptL(s:aCO g w t h U)(r:abn h a b)(p:Pattern U h rows):
  Focus (r.net g w t) (AlgHom.id Ω R) slots aEO (factor (3*h*b)) 5 rows:=
 r.focus p (fun j=>by rw[pt0];exact r.box g w t j) (fun _ hi=>by rw[pt0];exact s.five r hi)
end baw.avW
end
end
section
/- AtlasSlices71 -/
section
noncomputable section
namespace baw.baA
open MvPolynomial Finset abk.Geometry
open scoped Classical Pointwise
variable{σ ι:Type} [Fintype σ]
variable(e:(Fin 3 ⊕ ι) ≃ σ)
variable(K:Type)[Field K]
theorem uti(D w:ℕ)(a b:ι→ℕ):
  ba8 e K D w (a+b)=ba8 e K D w a*ba8 e K 0 0 b:=by
 have he:box e D w (a+b)=box e D w a+box e 0 0 b:=by
  ext x
  rw[Set.mem_add]
  constructor
  · rintro ⟨hd,hv,hb⟩
    let y:=nqe e 0 0 0 (fun i=>min (x (rqv e i)) (b i))
    have hy:y≤x:=by
     intro j
     obtain⟨i,rfl⟩:=e.surjective j
     cases i with
     | inl i=>
      change y (rqG e i)≤_
      fin_cases i<;>simp[y]
     | inr i=>
      change y (rqv e i)≤x (rqv e i)
      simp[y]
    refine⟨x-y,?_,y,?_,tsub_add_cancel_of_le hy⟩
    · simp only[box,Set.mem_ofPred_eq,Finsupp.tsub_apply,y,ufF,ufG]
      refine⟨hd,hv,fun i=> ?_⟩
      have h:x (rqv e i)≤a i+b i:=hb i
      omega
    · simp[box,y]
  · rintro ⟨u,⟨hu,hv,hw⟩,v,⟨hx,hy,hz⟩,rfl⟩
    simp only[box,Set.mem_ofPred_eq,Finsupp.add_apply]
    exact⟨by omega,by omega,fun i=>Nat.add_le_add (hw i) (hz i)⟩
 rw[ba8,he,restrictSupport_add];rfl
theorem rPy(a:ι→ℕ)(n:ℕ):
  (ba8 e K 0 0 a)^n=ba8 e K 0 0 (fun i=>n*a i):=by
 unfold ba8
 rw[←restrictSupport_nsmul]
 have he:=ifl e (m:=0) (D:=0) (by decide) a n
 simp only[Nat.mul_zero] at he
 rw[he]
omit [Fintype σ] in
theorem utj(V:Submodule K (MvPolynomial σ K)):
  fyZ K (AlgHom.id K (MvPolynomial σ K)) V=V:=by
 change Submodule.span K (V.map LinearMap.id:Set (MvPolynomial σ K))=_
 rw[Submodule.map_id,Submodule.span_eq]
end baw.baA
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
/- AtlasFaces71 -/
section
abbrev utV:=fy4 slots Ω aEO
abbrev c8c:=fy4 fzd (Generic 2) (adu fy2 aEO)
abbrev utB:=fy4 fyS (Generic 1) (adu fy3 aEO)
abbrev utP:=fy4 fyS (Generic 1) (adu fAD aEO)
theorem pw2(a b:ℕ):
  ba8 slots Ω 88024 28896 ![a,b] = «Y» * S^a * T^b := by
 rw [«Y»,S,T,rPy,rPy,← uti]
 change _=ba8 slots Ω 88024 28896 (![0,0]+(fun i=>a*(![1,0] i))) *
  ba8 slots Ω 0 0 (fun i=>b*(![0,1] i))
 rw[←uti]
 congr 1
 funext i;fin_cases i
 · change a=0+a*1+b*0
   ring
 · change b=0+a*0+b*1
   ring
theorem rPc : utV = «Y» * S^3612000 * T^277200 := by
 rw[←pw2]
 change ba8 slots Ω 88024 28896 _=_
 congr 1
 funext i;fin_cases i<;>rfl
theorem utC : utB = fyZ (Generic 1) (dIt fza Ω) («Y» * T^277200) := by
 have he : «Y» * T^277200 = ba8 slots Ω 88024 28896 ![0,277200] := by
  rw[pw2,pow_zero,mul_one]
 rw[he,fyx.hHY]
 change ba8 fyS (Generic 1) 88024 28896 _=_
 congr 1;funext i;fin_cases i;rfl
theorem utQ : utP = fyZ (Generic 1) (dIt fAI Ω) («Y» * S^3612000) := by
 have he : «Y» * S^3612000 = ba8 slots Ω 88024 28896 ![3612000,0] := by
  rw[pw2,pow_zero,mul_one]
 rw[he,fAC.hHY]
 change ba8 fyS (Generic 1) 88024 28896 _=_
 congr 1;funext i;fin_cases i;rfl
theorem uth : c8c = fyZ (Generic 2) (dIt slots Ω) «Y» := by
 rw [«Y»,fyw.hHY]
 change ba8 fzd (Generic 2) 88024 28896 _=_
 congr 1;funext i;exact Fin.elim0 i
end
/- AtlasFaceExpand71 -/
section
theorem hDS(h:amg U)(g:amg V):hEW [U,V]:=
 ((show hEW [] by simp[hEW]).cons g).cons h
theorem pto(hl:hEW L)(hd:dim J≤L.length+1)
  (hu:amg U)(hv:amg V)(n:ℕ):
  mixed J ((U*V^n)::L)=mixed J (U::L)+(n:ℚ)*mixed J (V::L):=by
 rw[ptm hl hd hu (hv.pow _),hJv hl hd hv]
theorem utm{B:System}(hb:amg B)(hu:amg U)(hv:amg V)
  (hd:dim J=3)(n:ℕ):
  mixed J [B,U*V^n,U]=mixed J [U,U,B]+(n:ℚ)*mixed J [U,B,V]:=by
 have hf:=hu.mul (hv.pow n)
 rw[ptn (I:=J) ((hDS hf hu).cons hb) hd.le (List.Perm.swap (U*V^n) B [U]),
  pto (hDS hb hu) hd.le hu hv]
 rw[ptn (I:=J) ((hDS hb hu).cons hu) hd.le ((List.Perm.swap U B []).cons U),
  ptn (I:=J) ((hDS hb hu).cons hv) hd.le
   (show [V,B,U].Perm [U,B,V] from ((List.Perm.swap U B []).cons V).trans
    ((List.Perm.swap U V [B]).trans ((List.Perm.swap B V []).cons U)))]
theorem pth{B:System}(hb:amg B)(hu:amg U)(hv:amg V)
  (hd:dim J=3)(n:ℕ):
  mixed J [B,U*V^n,U*V^n]=mixed J [U,U,B]+2*n*mixed J [U,B,V] +
   (n:ℚ)^2*mixed J [V,B,V]:=by
 let W:=U*V^n
 have hf:=hu.mul (hv.pow n)
 rw[ptn (I:=J) ((hDS hf hf).cons hb) hd.le (List.Perm.swap W B [W]),
  pto (hDS hb hf) hd.le hu hv]
 have he:mixed J [U,B,W]=mixed J [B,W,U]:=
  ptn ((hDS hb hf).cons hu) hd.le
   ((List.Perm.swap B U [W]).trans ((List.Perm.swap W U []).cons B))
 have he':mixed J [V,B,W]=mixed J [W,B,V]:=
  ptn ((hDS hb hf).cons hv) hd.le
   (((List.Perm.swap W B []).cons V).trans ((List.Perm.swap W V [B]).trans ((List.Perm.swap B V []).cons W)))
 rw[he,he']
 dsimp only[W]
 rw[utm hb hu hv hd,pto (hDS hb hv) hd.le hu hv]
 ring
theorem srD{B:System}(hb:amg B)(hu:amg U)(hv:amg V)
  (hd:dim J=2)(n:ℕ):
  mixed J [B,U*V^n]=mixed J [U,B]+(n:ℚ)*mixed J [B,V]:=by
 rw[ptn (I:=J) (hDS hb (hu.mul (hv.pow n))) hd.le (List.Perm.swap (U*V^n) B []),
  pto (L:= [B]) (by simpa[hEW] using hb) hd.le hu hv,
  ptn (I:=J) (hDS hv hb) hd.le (List.Perm.swap B V [])]
end
/- AtlasPane71 -/
section
open ahk.Dual (A B)
variable{axis:Bool}{d:ℕ}
theorem srz(hi:lWr J= ⊥):gdy J 4:=by
 intro a h
 let q:MvPolynomial (Fin 2) Ω:=MvPolynomial.X 1-MvPolynomial.C a
 have hq:q∈J.comap Cut.st:=by
  rw[Ideal.mem_comap]
  unfold q
  rw[map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C]
  exact h
 rw[show J.comap Cut.st= ⊥ from hFg hi,Ideal.mem_bot] at hq
 have he:=congrArg (MvPolynomial.aeval (R:=Ω) (![0,a+1]:Fin 2→Ω)) hq
 simp[q] at he
theorem rQi(hp:Parent P axis):
  deg (P.map (dIt slots Ω)) c8c=88024*a7k P:=by
 have hd:=hE9 slots hp.prime (hFg hp.dGM)
 rw[hp.size,Fintype.card_fin] at hd
 have he:dim (P.map (dIt slots Ω))=1:=by omega
 rw[deg,he,uth,a7k,uql hp.prime hp.size hp.dGM hDM,
  List.replicate_succ,List.replicate_zero]
 ring
structure hEU where
 e:(Fin 4 ⊕ Fin 1) ≃ Fin 5
 o:(Fin 1 ⊕ Fin 1) ≃ Fin 2
 h:Aligned slots fyS e o
 u:System
 v:System
 m:ℕ
 pos:0< m
 lim:adu o aEO 0+1=m
 gu:amg u
 gv:amg v
 frame:fy4 fyS (Generic 1) (adu o aEO) =
  fyZ (Generic 1) (dIt e Ω) («Y» * v^m)
 ind:∀{J},J.IsPrime→lWr J= ⊥ → independent e J
 line:∀{J},Line J→independent e J
 proj:∀{J L},J.IsPrime→independent e J→hEW L→dim J≤1+L.length →
  mixed J (u::L)=mixed (J.map (dIt e Ω)) (L.map (fyZ (Generic 1) (dIt e Ω)))
 drop:∀{J},J.IsPrime→dim J=3→lWr J= ⊥ → mixed J [v,u,v]=0
 both : ∀ {J}, dim J = 3 → mixed J [«Y»,u,v] = mixed J [«Y»,S,T]
 pair:∀{J},dim J=2→mixed J [u,v]=mixed J [S,T]
theorem rTp{e:(Fin 4 ⊕ Fin 1) ≃ Fin 5}(h:mWy Ω (swV e Ω)=[U])
  (hp:J.IsPrime)(hi:independent e J)(hl:hEW L)(hd:dim J≤1+L.length):
  mixed J (U::L)=mixed (J.map (dIt e Ω)) (L.map (fyZ (Generic 1) (dIt e Ω))):=by
 have he:=uhx e hp hi hl (by simpa using hd)
 rw[h] at he
 exact he
def kEw:hEU where
 e:=fza
 o:=fy3
 h:=fyx
 u:=S
 v:=T
 m:=277200
 pos:=by decide
 lim:=rfl
 gu:=geD
 gv:=hGD
 frame:=utC
 ind:=fun hp hi=>rSQ hp (geO hi)
 line:=fun hp=>rSQ hp.prime hp.seed
 proj:=rTp rTd
 drop:=rTw
 both:=fun _=>rfl
 pair:=fun _=>rfl
def kEI:hEU where
 e:=fAI
 o:=fAD
 h:=fAC
 u:=T
 v:=S
 m:=3612000
 pos:=by decide
 lim:=rfl
 gu:=hGD
 gv:=geD
 frame:=utQ
 ind:=fun hp hi=>rY1 hp (srz hi)
 line:=fun hp=>rY1 hp.prime hp.other
 proj:=rTp uhu
 drop:=by
  intro J hp hd hi
  rw[ptn (I:=J) ((hDS hGD geD).cons geD) hd.le
   ((List.Perm.swap S T []).cons S),srA hp hd hi]
 both:=fun hd=>ptn ((hDS hGD geD).cons hDM) hd.le
  ((List.Perm.swap S T []).cons «Y»)
 pair:=fun hd=>ptn (hDS hGD geD) hd.le (List.Perm.swap S T [])
end
end ahk.Geo
end
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.Flow
open baw baw.baA abk.Geometry ahk.Height ahk.Dual
/- IrisGeoDirectReverse -/
section
variable{C Z₀:Ideal R}{A:System}{F Q N D:R}{d:ℕ}
local notation "U" => gdh
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem reverse_zero(hp:Parent Z₀ false)(ha:amg A):mixed Z₀ [T,A,T]=0:=by
 let:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
 have hs:=srz hp.dGM
 have hm:=hE9 fAI hp.prime (rY1 hp.prime hs)
 rw[hp.size,Fintype.card_fin] at hm
 have hj:dim (Z₀.map (dIt fAI Ω))≤2:=by omega
 have h₁:=ha.rSJ (Generic 1) (dIt fAI Ω)
 have he:=hJv (l:=[fyZ (Generic 1) (dIt fAI Ω) A])
  (by simpa[hEW] using h₁) hj (ptD (Fin 4) (Generic 1)) 0
 rw[pow_zero,Nat.cast_zero,zero_mul] at he
 rw[rTt hp.size.le hGD ha hGD,rTt hp.size.le ha hGD hGD,
  sro hp.prime hs ((gdW ha).cons hGD)
   (by simp[hp.size]),List.map_cons,List.map_cons,List.map_nil,sqU,he]
def utK(Z₀:Ideal R):=mixed Z₀ [B₂,U,T]
def utL(Z₀:Ideal R):=mixed Z₀ [B₂,B₂,T]/2-utK Z₀
theorem utN (hd : dim Z₀ = 3) : 0 ≤ utK Z₀ ∧ 0 ≤ utL Z₀ := by
  have hm := hJu ((gdW hGD).cons (gdo 2 2)) hd.le
    gdi (gdo 1 1) (t9j (by decide : (0:Fin 5) ≤ 1))
  rw [sxL hd gdi (gdo 2 2) hGD] at hm
  exact ⟨gdM (((gdW hGD).cons gdi).cons (gdo ..)) hd.le,
    by unfold utL utK
       linarith only [hm,geM ((gdW hGD).cons (gdo 2 2)) hd.le]⟩
theorem utO(hd:dim Z₀=3):
  gc6.c θ*utL Z₀+Plane.a θ*utK Z₀≤ggq Z₀:=by
 have hh:=uqc ((gdW hGD).cons hDM) hd.le
 rw[sxL hd gdi hDM hGD,sxL hd (gdo 2 2) hDM hGD,
  uqc ((gdW hGD).cons gdi) hd.le,
  uqc ((gdW hGD).cons (gdo 2 2)) hd.le,
  sxL hd gdi (gdo 2 2) hGD] at hh
 rw[ggq,hh]
 unfold gc6.c Plane.a θ utL utK
 linarith only[gdM (((gdW hGD).cons gdi).cons gdi) hd.le]
theorem pud.reverse(p:pud Z₀ F Q N D)(q:baC Z₀ F d)
  (h:Parent Z₀ false)(hv:dim (ggH Z₀)=3):
  mixed Z₀ [j4Q Ω Q,B₁,T]≤utL Z₀+bbh F*utK Z₀:=by
 have hd:=h.size
 have hw:=(rTq h.prime hd hv).2
 have hh:=p.polar.bfK ((gdW hGD).cons (gdo 1 1)) hd.le
 rw[reverse_zero h (gdo ..),hw,sxL hd geD (gdo 1 1) hGD,q.total] at hh
 have h₁:=geM ((gdW hGD).cons (gdo 2 2)) hd.le
 rw[sxL hd (gdo 1 1) (gdo 2 2) hGD] at h₁
 have h₂:=geM ((gdW hGD).cons gdi) hd.le
 rw[sxL hd (gdo 1 1) gdi hGD,hw] at h₂
 rw[q.second] at h₂ hh
 have hx:(1:ℚ)≤bbh F:=by exact_mod_cast p.polar.vertical.trans_le p.polar.xy
 unfold utL utK
 linarith only[hh,h₁,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hx)]
end
/- IrisGeoDirectProper -/
section
variable{C Z₀:Ideal R}{F Q N D:R}{d:ℕ}
local notation "B₁" => frame 1 1
theorem utM(hd:dim Z₀=3)(hj:ggq Z₀≤300000)
  (hx:(bbh F:ℚ)*ggq Z₀≤570000000):
  utL Z₀+bbh F*utK Z₀<bb9:=by
 obtain⟨h₁,h₂⟩:=utN hd
 have h₃:=utO hd
 have h₄:=(le_add_of_nonneg_right (mul_nonneg Dual.slope.ap.le h₁)).trans h₃
 have h₅:=(le_add_of_nonneg_left (mul_nonneg (gc6.hGw Dual.slope).le h₂)).trans h₃
 have h₆:=(mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg (bbh F))).trans hx
 norm_num[gc6.c,Plane.a,θ,bb9] at h₄ h₆ ⊢
 linarith only[h₄,h₆,hj]
theorem pud.utJ(p:pud Z₀ F Q N D)(q:baC Z₀ F d)(hn:Q∉Z₀)
  (h:Parent Z₀ false)(hv:dim (ggH Z₀)=3)
  (hj:ggq Z₀≤300000)(hx:(bbh F:ℚ)*ggq Z₀≤570000000)
  (hc:C.IsPrime)(hd:dim C=2)(hs:gdy C 3)(hl:Z₀≤C)
  (hi:gc9 C)(he:geN∈C):Q∉C:=by
 obtain⟨H,b⟩:=branch hc hd hi
 have ht:=b.lower hc hd hs
  (show MvPolynomial.X 3^bb9-MvPolynomial.X 4∈C from he) (by decide)
 intro hm
 have hu:=m7F h.prime h.size hn hc hd hl hm ((gdW hGD).cons (gdo 1 1))
  rfl (m6V _) (m7W _)
 exact(utM h.size hj hx).not_ge ((ht.trans hu).trans (p.reverse q h hv))
theorem ggI(q:baC Z₀ F d)
  (h:Parent Z₀ false)(hv:dim (ggH Z₀)=3)
  (hj:ggq Z₀≤300000)(hx:(bbh F:ℚ)*ggq Z₀≤570000000)
  (hc:C.IsPrime)(hd:dim C=2)(hs:gdy C 3)(hl:Z₀≤C)
  (hi:gc9 C)(he:geN∈C)
  (hp:0<bbi F→ ∃Q N D,pud Z₀ F Q N D∧Q∉Z₀):
  urM Z₀ C F:=by
 intro hy
 obtain⟨Q,N,D,p,hn⟩:=hp hy
 exact⟨Q,N,D,p,p.utJ q hn h hv hj hx hc hd hs hl hi he⟩
end
end ahk.Geo.Flow
end
end
/- AtlasMarginalHigh71 -/
section
noncomputable section
namespace baw.baA
open Finset Module MvPolynomial
open scoped Classical Pointwise
variable{K E L ι σ:Type} [Field K][Field E][Field L][Algebra K E][Algebra K L]
 [Algebra E L][IsScalarTower K E L][Fintype ι]
variable{A B:Submodule K L}{d e:G ι}
variable{V:ι→ Submodule K L}{θ:MvPolynomial ι K →ₐ[K] E}{x y:L}
variable{κ:Type} [Fintype κ]{U:κ→ Submodule K (MvPolynomial ι K)}
variable{l:List κ}{a b:ℤ}
theorem utv[Infinite K](hm:rYD θ)(hu:Valid U)
  [Module.Finite K A] [Module.Finite K B] (h : «over» E B = «over» E A)
  (hh:c6V (fun d=>steps l (size (pull θ L U) B) d=a)):
  c6V (fun d=>steps l (size (pull θ L U) A) d=a):=by
 have:∀i,Module.Finite K (pull θ L U i):=by
  intro i;have:=(hu.1 i).2;unfold pull;infer_instance
 obtain⟨e,c,hc,ht⟩:=uof hm hu h.ge
 obtain⟨e',c',hc',ht'⟩:=uof hm hu h.le
 obtain⟨r,hr⟩:=(hh.both (size_le hc ht l)).both (size_le hc' ht' l)
 refine⟨r+e',fun d hd=> ?_⟩
 have hd':r≤d:=fun i=>(Nat.le_add_right _ _).trans (hd i)
 have h₀:r≤d-e':=fun i=>Nat.le_sub_of_add_le (hd i)
 have h₁:=(hr d hd').1.2
 have h₂:=(hr (d-e') h₀).2
 rw[(hr (d+e) (fun i=>(hd' i).trans (Nat.le_add_right _ _))).1.1] at h₁
 rw[(hr (d-e') h₀).1.1,show d-e'+e'=d from funext fun i=>
  Nat.sub_add_cancel ((Nat.le_add_left _ _).trans (hd i))] at h₂
 exact le_antisymm h₁ h₂
theorem utD[Infinite K](hm:rYD θ)(hu:Valid U)[Module.Finite K A]
  (hb:c6V (fun d=>steps l (fun d=>col (RingHom.ker θ) (d4m U d)) d=b)):
  c6V (fun d => steps l (size (pull θ L U) A) d = (finrank E («over» E A):ℤ) * b) := by
 let v := Module.finBasis E («over» E A)
 let y:=fun i=>(v i).val
 let B:=Submodule.span K (Set.range y)
 have hB:Module.Finite K B:=Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
 have hs : «over» E B = «over» E A := by
  unfold B
  rw [«over»,Submodule.span_span_of_tower]
  exact ugI («over» E A) v
 have hy:LinearIndependent E y:=v.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr
  («over» E A).injective_subtype)
 have hh:c6V (fun d=>steps l (size (pull θ L U) B) d =
   (finrank E («over» E A):ℤ) * b) := by
  refine hb.mp (fun d hd=> ?_)
  unfold B
  rw[uog hu hy,Fintype.card_fin,uop,hd]
 exact utv hm hu hs hh
end baw.baA
end
end
section
noncomputable section
namespace baw.baA
open Module Finset MvPolynomial abk.Geometry
open scoped Classical Pointwise
/- AtlasJump71 -/
section
variable{K E L ι σ κ:Type} [Field K][Field E][Field L][Algebra K E][Algebra K L]
 [Algebra E L][IsScalarTower K E L][Fintype ι][Fintype κ][Finite σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable{A:Submodule K (MvPolynomial ι K)}{U:κ→ Submodule K (MvPolynomial ι K)}
variable{l:List (Submodule K (MvPolynomial ι K))}
variable{θ:MvPolynomial ι K →ₐ[K] E}{δ:MvPolynomial σ K →ₐ[K] L}
variable{π:MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable{I:Ideal (MvPolynomial ι K)}{J:Ideal (MvPolynomial σ K)}
variable{D B:Submodule K (MvPolynomial σ K)}
theorem utA[Infinite K](hm:rYD θ)(h:δ.comp π=rYG θ L)
  (hl:hEW l)(hq:dim (RingHom.ker θ)≤l.length)
  (B:Submodule K S)[Module.Finite K B]:
  c6V (fun d=>aIu (l.map (carry π)) (col (RingHom.ker δ))
   (ag9 (carry π ∘ canon l) B d) =
   (finrank E («over» E (B.map δ.toLinearMap)):ℤ)*symbol (RingHom.ker θ) l) := by
 let U:=canon l
 have hu:=sso hl
 obtain⟨t,ht⟩:=udI (W:=U) (t:=l) (fun _ h=>ssn h)
 have hb:c6V (fun d=>steps t (fun d=>col (RingHom.ker θ) (d4m U d)) d =
   symbol (RingHom.ker θ) l):=by
  rw[udS,ht]
  exact sxv hu (fun _ h=>ssn h) hq
 have he:=utD (A:=B.map δ.toLinearMap) hm hu hb
 rw[←unP h hu,udT,←List.map_map,ht] at he
 exact he
def utt(E:Type)[Field E][Algebra E L](δ:S →ₐ[K] L)
  (B D:Submodule K S):=
 finrank E («over» E ((B * D).map δ.toLinearMap)) - finrank E («over» E (B.map δ.toLinearMap))
theorem utx
  (hB:amg B)(hD:amg D)(δ:S →ₐ[K] L):
  (utt E δ B D:ℤ) =
  (finrank E («over» E ((B*D).map δ.toLinearMap)):ℤ) - finrank E («over» E (B.map δ.toLinearMap)) := by
 have:=(hB.mul hD).2
 have he:B≤B*D:=by
  intro x hx;simpa using Submodule.mul_mem_mul hx hD.1
 exact Int.ofNat_sub (Submodule.finrank_mono (Submodule.span_mono (Submodule.map_mono he)))
theorem utI(hD:amg D)(hu:Valid U)(π:R →ₐ[K] S):
  Valid (extend (extend (carry π ∘ U) D) (standard σ K)):=by
 have hh:∀i,amg (extend (extend (carry π ∘ U) D) (standard σ K) i):=by
  rintro (_|(_|i))
  · exact ptD _ _
  · exact hD
  exact rOX _ (hu.1 i)
 exact⟨hh,(ptC σ K).inc (ud1 (fun i=>(hh i).1) none)⟩
def rPC(D:Submodule K S)(m:ℕ):=D^m*standard σ K^m
theorem uty[Infinite K](hD:amg D)(hl:hEW l)
  (hd:dim J≤l.length+1)(π:R →ₐ[K] S):
  ∃a:ℕ, ∀m≥a,c6V (fun d=>
   aIu (D::l.map (carry π)) (col J) (ag9 (carry π ∘ canon l) (rPC D m) d) =
    symbol J (D::l.map (carry π))):=by
 let U:=canon l
 let W:=extend (extend (carry π ∘ U) D) (standard σ K)
 have hv:∀A∈D :: l.map (carry π), ∃i,W i=A:=by
  intro A hA
  rcases List.mem_cons.mp hA with rfl|ha
  · exact⟨some none,rfl⟩
  obtain⟨B,hB,rfl⟩:=List.mem_map.mp ha
  obtain⟨i,hi⟩:=ssn hB
  exact⟨some (some i),congrArg (carry π) hi⟩
 obtain⟨a,ha⟩:=c6V.uniform (sxv (utI hD (sso hl) π) hv
  (I:=J) (by simpa using hd))
 refine⟨a,fun m hm=>⟨fun _=>a,fun d hd'=> ?_⟩⟩
 let e:G (Option (Option (Option (Fin l.length)))):=fun o=>o.elim m fun z=>z.elim m d
 have he:=ha e (by rintro (_|(_|i));exact hm;exact hm;exact hd' i)
 rw[udW,udW,mul_assoc] at he
 exact he
end
/- AtlasIncrement71 -/
section
variable{K E L ι σ κ:Type} [Field K][Field E][Field L][Algebra K E][Algebra K L]
 [Algebra E L][IsScalarTower K E L][Fintype ι][Fintype κ][Fintype σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable{A:Submodule K (MvPolynomial ι K)}{U:κ→ Submodule K (MvPolynomial ι K)}
variable{l:List (Submodule K (MvPolynomial ι K))}
variable{θ:MvPolynomial ι K →ₐ[K] E}{δ:MvPolynomial σ K →ₐ[K] L}
variable{π:MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable{I:Ideal (MvPolynomial ι K)}{J:Ideal (MvPolynomial σ K)}
variable{D B:Submodule K (MvPolynomial σ K)}
variable[Infinite K]
theorem utw(hm:rYD θ)(h:δ.comp π=rYG θ L)
  (hD:amg D)(hl:hEW l)(hq:dim (RingHom.ker θ)≤l.length)
  (hd:dim (RingHom.ker δ)≤l.length+1):
  ∃k:ℕ, ∀m≥k,mixed (RingHom.ker δ) (D::l.map (carry π)) =
   (utt E δ (rPC D m) D:ℚ)*mixed (RingHom.ker θ) l:=by
 obtain⟨a,ha⟩:=uty hD hl hd π
 refine⟨a,fun m hm'=> ?_⟩
 let B:=rPC D m
 have hB:amg B:=(hD.pow _).mul ((ptD σ K).pow _)
 have:=hB.2
 have:=(hB.mul hD).2
 obtain⟨d,h₁,h₂,h₃⟩:=((ha m hm').both
  ((utA hm h hl hq B).both (utA hm h hl hq (B*D)))).use
 rw[udP,ag9,mul_assoc] at h₁
 have he:symbol (RingHom.ker δ) (D::l.map (carry π)) =
   (utt E δ B D:ℤ)*symbol (RingHom.ker θ) l:=by
  rw[←h₁,utx hB hD,sub_mul,←h₂,←h₃];rfl
 rw[mixed,mixed,he,Int.cast_mul,Int.cast_natCast]
theorem utz(hm:rYD θ)(h:δ.comp π=rYG θ L)
  (hd:dim (RingHom.ker δ)≤dim (RingHom.ker θ)+1)(hD:amg D):
  ∃d:ℕ, ∀l:List (Submodule K R),hEW l →
   dim (RingHom.ker θ)≤l.length →
   mixed (RingHom.ker δ) (D::l.map (carry π))=d*mixed (RingHom.ker θ) l:=by
 let I:=RingHom.ker θ
 let p:=List.replicate (dim I) (standard ι K)
 have hp:hEW p:=hEW.replicate (ptD _ _) _
 have hq:dim (RingHom.ker θ)≤p.length:=(List.length_replicate ..).ge
 have hpos:0<mixed I p:=pta (RingHom.ker_isPrime θ).ne_top
  (ptD _ _) (ptC _ _)
 obtain⟨r,hr⟩:=utw hm h hD hp hq (hd.trans (Nat.add_le_add_right hq _))
 refine⟨utt E δ (rPC D r) D,fun l hl hd'=> ?_⟩
 obtain⟨s,hs⟩:=utw hm h hD hl hd' (hd.trans (Nat.add_le_add_right hd' _))
 have he:=(hr (r+s) (by omega)).symm.trans (hr r le_rfl)
 rw[hs (r+s) (by omega),mul_right_cancel₀ hpos.ne' he]
theorem utu(hj:J.IsPrime)(π:R →ₐ[K] S)
  (hd:dim J≤dim (J.comap π)+1)(hD:amg D):
  ∃d:ℕ, ∀l:List (Submodule K R),hEW l→dim (J.comap π)≤l.length →
   mixed J (D::l.map (carry π))=d*mixed (J.comap π) l:=by
 let I:=J.comap π
 let:I.IsPrime:=hj.comap π
 let L:=FractionRing (S ⧸ J)
 let E:=FractionRing (R ⧸ I)
 let ψ:=(bb3 J).comp π
 have he:RingHom.ker ψ=I:=congrArg (fun Q:Ideal S=>Q.comap π) (bb6 J)
 let g:=Ideal.Quotient.liftₐ I ψ (fun x hx=>show x∈RingHom.ker ψ by rw[he];exact hx)
 have hg:Function.Injective g:=by
  apply(injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw[←he];exact hx)
 let u:E →ₐ[K] L:=IsFractionRing.liftAlgHom hg
 let:Algebra E L:=u.toRingHom.toAlgebra
 let:IsScalarTower K E L:=IsScalarTower.of_algebraMap_eq fun x=>(u.commutes x).symm
 have h:(bb3 J).comp π=rYG (bb3 I) L:=by
  apply AlgHom.ext
  intro x
  change ψ x=u (algebraMap (R ⧸ I) E (Ideal.Quotient.mk I x))
  rw[show u=IsFractionRing.liftAlgHom hg from rfl,IsFractionRing.liftAlgHom_apply,
   IsFractionRing.lift_algebraMap]
  rfl
 have hh:=utz (rYI I) h (by rw[bb6,bb6];exact hd) hD
 rw[bb6,bb6] at hh
 exact hh
end
end baw.baA
end
end
/- AtlasPaneDegree71 -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open ahk.Dual (A B)
variable{axis:Bool}{d:ℕ}
namespace hEU
variable(p:hEU)
abbrev π:=dIt p.e Ω
abbrev image(P:Ideal R):=P.map p.π
abbrev D:=fy4 fyS (Generic 1) (adu p.o aEO)
abbrev jet := fyZ (Generic 1) p.π «Y»
def β:ℚ:=p.m/88024
def I (P : Ideal R) := mixed P [«Y»,«Y»,p.u] / 88024^2
def H(P:Ideal R):=a7k P/2+p.I P/(4*p.β)
def hHi (P : Ideal R) := mixed P [«Y»,p.u] / 88024
def count(P:Ideal R):=mixed P [p.u]
def W:ℕ:=fzb 4 (adu p.o aEO)
theorem β_pos:0<p.β:=div_pos (Nat.cast_pos.mpr p.pos) (by norm_num)
theorem rRR:(p.W:ℚ)=4*p.β*Dual.V*88024^4:=by
 rw[W,fzb,Fin.prod_univ_one,p.lim,β,Dual.V]
 norm_num[Nat.factorial]
 ring
theorem dimension(hp:P.IsPrime)(hi:independent p.e P):
  dim (p.image P)+1=dim P:=by
 rw[hE9 p.e hp hi,Fintype.card_fin,Nat.add_comm]
theorem center(hp:P.IsPrime)(hi:independent p.e P):
  (p.image P).comap p.π=P:=(hFc p.e hp hi).2
theorem prime(hp:P.IsPrime)(hi:independent p.e P):
  (p.image P).IsPrime:=(hFc p.e hp hi).1
theorem utp(hp:Parent P axis):
  deg (p.image P) p.D=88024^2*(p.I P+2*p.β*a7k P):=by
 have hi:=p.ind hp.prime hp.dGM
 have hd:=p.dimension hp.prime hi
 rw[hp.size] at hd
 have he:dim (p.image P)=2:=by omega
 have hf:=hDM.mul (p.gv.pow p.m)
 have hh:=p.proj hp.prime hi (hDS hf hf) hp.size.le
 rw[deg,he]
 simp only[D,p.frame,List.replicate_succ,List.replicate_zero]
 simp only[List.map_cons,List.map_nil] at hh
 rw[show p.image P=P.map (dIt p.e Ω) from rfl,←hh,pth p.gu hDM p.gv hp.size,
  p.drop hp.prime hp.size hp.dGM,p.both hp.size,a7k,I,β]
 ring
theorem utn(hp:Parent P axis):
  deg (p.image P) p.D=88024^2*(4*p.β*p.H P):=by
 rw[p.utp hp,H]
 have:=p.β_pos
 field_simp
 ring
theorem utl(hp:Parent P axis):
  mixed (p.image P) [p.D,p.jet]=88024^2*(p.I P+p.β*a7k P):=by
 have hi:=p.ind hp.prime hp.dGM
 have hf:=hDM.mul (p.gv.pow p.m)
 have hh:=p.proj hp.prime hi (hDS hf hDM) hp.size.le
 simp only[List.map_cons,List.map_nil] at hh
 rw[D,p.frame]
 exact hh.symm.trans (by rw[utm p.gu hDM p.gv hp.size,p.both hp.size,a7k,I,β];ring)
theorem utq(hp:hEX P):
  deg (p.image P) p.D=88024*(p.hHi P+p.β*hFx P):=by
 have hi:=p.ind hp.prime hp.dGM
 have hd:=p.dimension hp.prime hi
 rw[hp.size] at hd
 have he:dim (p.image P)=1:=by omega
 have hf:=hDM.mul (p.gv.pow p.m)
 have hh := p.proj hp.prime hi (L:=[«Y» * p.v^p.m]) (by simpa [hEW] using hf) hp.size.le
 rw[deg,he,D,p.frame,List.replicate_succ,List.replicate_zero]
 exact hh.symm.trans (by rw[srD p.gu hDM p.gv hp.size,p.pair hp.size,hHi,hFx,β];ring)
theorem utT(hp:hEX P):deg (p.image P) p.jet=88024*p.hHi P:=by
 have hi:=p.ind hp.prime hp.dGM
 have hd:=p.dimension hp.prime hi
 rw[hp.size] at hd
 have he:dim (p.image P)=1:=by omega
 have hh := p.proj hp.prime hi (L:=[«Y»]) (by simpa [hEW] using hDM) hp.size.le
 rw[deg,he,List.replicate_succ,List.replicate_zero]
 exact hh.symm.trans (by rw[ptn (I:=P) (hDS p.gu hDM) hp.size.le
  (List.Perm.swap «Y» p.u []),hHi];ring)
theorem uto(hp:Line P):deg (p.image P) p.D=p.count P:=by
 have hd:=p.dimension hp.prime (p.line hp)
 rw[hp.size] at hd
 rw[deg,show dim (p.image P)=0 by omega,List.replicate_zero]
 exact(p.proj hp.prime (p.line hp) (L:=[]) (by simp[hEW]) hp.size.le).symm
end hEU
end ahk.Geo
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- AtlasPart71 -/
noncomputable section
namespace baw.baA
open Module Finset MvPolynomial abk.Geometry Filter
open scoped Classical
variable{σ k:Type} [Field k][Fintype σ]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable{I J:Ideal (MvPolynomial σ k)}{f:MvPolynomial σ k}{m n:ℕ}
variable{i:σ}{w:σ→ℕ}{a b:ℕ}{g:MvPolynomial σ k}{d:σ →₀ ℕ}
def aDG(i:σ)(a b:ℕ)(f:R):R:=
 AddMonoidAlgebra.ofCoeff (Finsupp.filter (fun d=>d i%b=0)
  (Finsupp.comapDomain (fun d=>d+Finsupp.single i a) f.coeff
   (fun _ _ _ _ h=>add_right_cancel h)))
theorem uuy(i:σ)(a b:ℕ)(f:R)(d:σ →₀ ℕ):
  (aDG i a b f).coeff d =
   if d i%b=0 then f.coeff (d+Finsupp.single i a) else 0:=by
 simp only[aDG,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]
 rfl
theorem uux(i:σ)(a b:ℕ)(f g:R):
  aDG i a b (f+g)=aDG i a b f+aDG i a b g:=by
 ext d
 simp only[uuy,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
 split<;>simp
def uuJ(i:σ)(a b:ℕ):R →ₗ[k] R where
 toFun:=aDG i a b
 map_add':=uux i a b
 map_smul':=by
  intro c f
  ext d
  simp only[RingHom.id_apply,uuy,MvPolynomial.coeff_smul]
  split<;>simp
theorem uuI(i:σ)(a b:ℕ):aDG i a b (0:R)=0:=
 map_zero (uuJ i a b)
theorem uuG(hd:d i%b=0)(a:ℕ)(x:k):
  aDG i a b (monomial (d+Finsupp.single i a) x)=monomial d x:=by
 ext u
 rw[uuy,coeff_monomial,coeff_monomial]
 simp only[add_left_inj]
 by_cases hu:d=u
 · subst u;simp[hd]
 · simp[hu,Ne.symm hu]
theorem uuF(ha:a<b)(hd:d i%b≠a)(x:k):
  aDG i a b (monomial d x)=0:=by
 ext u
 rw[uuy,coeff_monomial,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
 split
 next hu=>
  split
  · next he=>
    subst d
    rw[Finsupp.add_apply,Finsupp.single_eq_same,Nat.add_mod,hu,zero_add,
     Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt ha] at hd
    contradiction
  · rfl
 next=>rfl
theorem uuD(ha:a<w i)(f g:R):
  aDG i a (w i) (aNp w k f*g)=aNp w k f*aDG i a (w i) g:=by
 induction f using MvPolynomial.induction_on' with
 | add f h hf hh=>rw[map_add,add_mul,uux,hf,hh,add_mul]
 | monomial u x=>
  rw[unI]
  induction g using MvPolynomial.induction_on' with
  | add f h hf hh=>rw[mul_add,uux,hf,hh,uux,mul_add]
  | monomial d y=>
   have he (v:σ →₀ ℕ):(asC w u+v) i%w i=v i%w i:=by
    rw[Finsupp.add_apply,uni,mul_comm (u i),Nat.mul_add_mod]
   by_cases h:d i%w i=a
   · have hm:Finsupp.single i a≤d:=
      Finsupp.single_le_iff.mpr (h.ge.trans (Nat.mod_le _ _))
     let v:=d-Finsupp.single i a
     have hv:v i%w i=0:=by
      have hh:d i-a=w i*(d i/w i):=by
       have:=Nat.mod_add_div (d i) (w i);omega
      rw[show v i=d i-a by simp[v],hh,Nat.mul_mod_right]
     conv=>lhs;rw[←tsub_add_cancel_of_le hm]
     conv=>rhs;rw[←tsub_add_cancel_of_le hm]
     rw[monomial_mul_monomial,←add_assoc,uuG ((he v).trans hv),
      uuG hv,monomial_mul_monomial]
   rw[monomial_mul_monomial,uuF ha (by rwa[he]),uuF ha h,mul_zero]
theorem uuC(ha:a<w i)(hf:f∈I.map (aNp w k)):
  aDG i a (w i) f∈I.map (aNp w k):=by
 let Q:=I.map (aNp w k)
 suffices ∀g,aDG i a (w i) (g*f)∈Q by simpa[Q] using this 1
 induction hf using Submodule.span_induction with
 | mem f hf=>
  obtain⟨x,hx,rfl⟩:=hf
  intro g
  rw[mul_comm,uuD ha]
  exact Q.mul_mem_right _ (Ideal.mem_map_of_mem _ hx)
 | zero=>intro g;rw[mul_zero,uuI];exact Q.zero_mem
 | add x y _ _ hx hy=>
  intro g
  rw[mul_add,uux];exact Q.add_mem (hx g) (hy g)
 | smul r x _ h=>
  intro g
  rw[smul_eq_mul,←mul_assoc];exact h _
theorem uuE(hf:f∈M^(n+a)):aDG i a b f∈M^n:=by
 apply(mem_pow_idealOfVars_iff' _ _).mpr
 intro d hd
 rw[uuy]
 split
 · exact(mem_pow_idealOfVars_iff' _ _).mp hf _ (by rw[map_add,Finsupp.degree_single];omega)
 rfl
theorem uuA(i:σ)(a b n:ℕ)(f:R):
  aDG i a b (homogeneousComponent (n+a) f) =
   homogeneousComponent n (aDG i a b f):=by
 ext d
 rw[uuy,coeff_homogeneousComponent,coeff_homogeneousComponent,uuy,
  map_add,Finsupp.degree_single]
 simp only[add_left_inj]
 split_ifs<;>simp_all
theorem uuH(ha:a<w i)(hf:f∈tangent (I.map (aNp w k))):
  aDG i a (w i) f∈tangent (I.map (aNp w k)):=by
 intro n
 have h:homogeneousComponent (n+a) f∈I.map (aNp w k)⊔M^(n+a+1):=hf _
 rw[←uuA]
 obtain⟨x,hx,y,hy,he⟩:=Submodule.mem_sup.mp h
 rw[←he,uux]
 exact Submodule.add_mem_sup (uuC ha hx) (uuE (by rwa[show n+1+a=n+a+1 by omega]))
end baw.baA
end
/- AtlasCoords71 -/
noncomputable section
namespace baw.baA
set_option backward.isDefEq.respectTransparency false
open Module Finset MvPolynomial abk.Geometry Filter
open scoped Classical
variable{σ k:Type} [Field k][Finite σ]
local notation "Poly" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable{I J:Ideal (MvPolynomial σ k)}{f:MvPolynomial σ k}{m n:ℕ}
open Algebra
open scoped nonZeroDivisors
theorem uuo(h:I≠ ⊤):
  ∃P:Ideal Poly,P.IsPrime∧I≤P∧dim P=dim I:=by
 haveI:Nontrivial (Poly ⧸ I):=Ideal.Quotient.nontrivial_iff.mpr h
 obtain⟨d,g,hg,hfin⟩:=exists_finite_inj_algHom_of_fg k (Poly ⧸ I)
 have hd:dim I=d:=by
  simpa[dim,Nat.card_fin] using
   natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective g hfin hg
 let U:=(MvPolynomial (Fin d) k)⁰.map g
 have hud:Disjoint (↑(⊥ : Ideal (Poly ⧸ I)):Set (Poly ⧸ I)) ↑U:=by
  apply Set.disjoint_left.mpr
  rintro _ hx ⟨y,hy,rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mp hy ((map_eq_zero_iff g hg).mp hx)
 obtain⟨Q,hq,_,hQ⟩:=Ideal.exists_le_prime_disjoint ⊥ U hud
 let P:=Q.comap (Ideal.Quotient.mkₐ k I)
 have hP:P.IsPrime:=hq.comap _
 have he:I≤P:=fun x hx=>
  show Ideal.Quotient.mk I x∈Q from (Ideal.Quotient.eq_zero_iff_mem.mpr hx).symm ▸ Q.zero_mem
 let ψ:=(Ideal.Quotient.mkₐ k Q).comp g
 have hψ:Function.Injective ψ:=by
  apply(injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hz
  exact Set.disjoint_left.mp hQ (show g x∈Q from Ideal.Quotient.eq_zero_iff_mem.mp hx)
   ⟨x,mem_nonZeroDivisors_iff_ne_zero.mpr hz,rfl⟩
 let φ:=(Ideal.Quotient.mkₐ k Q).comp (Ideal.Quotient.mkₐ k I)
 have hs:Function.Surjective φ:=Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
 let ξ:=Ideal.Quotient.liftₐ P φ (fun _ hx=>Ideal.Quotient.eq_zero_iff_mem.mpr hx)
 have hξ:Function.Surjective ξ:=by
  intro x
  obtain⟨y,rfl⟩:=hs x
  exact⟨Ideal.Quotient.mk P y,rfl⟩
 have ht₁:=trdeg_le_of_injective (R:=k) (A:=MvPolynomial (Fin d) k) (A':=(Poly ⧸ I) ⧸ Q) ψ hψ
 have ht₂:=trdeg_le_of_surjective (R:=k) (A:=Poly ⧸ P) (A':=(Poly ⧸ I) ⧸ Q) ξ hξ
 have ht:=ht₁.trans ht₂
 rw[rPr hP] at ht
 exact⟨P,hP,he,le_antisymm (ptc he) (by rw[hd];simpa[Cardinal.mk_fin] using ht)⟩
theorem ut4(hp:I.IsPrime)(hn:dim I=n):
  ∃v:Fin n→σ,Function.Injective v ∧
   Function.Injective ((Ideal.Quotient.mkₐ k I).comp (rename v)):=by
 let q:=Ideal.Quotient.mkₐ k I
 let x : σ → Poly ⧸ I := fun i => q («X» i)
 let U:=Algebra.adjoin k (Set.range x)
 have hu:∀z:Poly ⧸ I,z∈U:=by
  intro z
  obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective z
  change q f∈U
  induction f using MvPolynomial.induction_on with
  | C a=>exact U.algebraMap_mem a
  | add f g hf hg=>rw[map_add];exact U.add_mem hf hg
  | mul_X f i hf=>
   rw[map_mul];exact U.mul_mem hf (Algebra.subset_adjoin ⟨i,rfl⟩)
 haveI:Algebra.IsAlgebraic U (Poly ⧸ I):=by
  constructor
  intro z
  exact(show IsIntegral U (algebraMap U (Poly ⧸ I) ⟨z,hu z⟩) from isIntegral_algebraMap).isAlgebraic
 obtain⟨s,hs,hb⟩:=exists_isTranscendenceBasis_subset (R:=k) (Set.range x)
 have hc:=hb.cardinalMk_eq_trdeg
 rw[rPr hp,hn] at hc
 let e:Fin n ≃ s:=Classical.choice (Cardinal.eq.mp (by rw[Cardinal.mk_fin,hc]))
 choose v hv using fun i=>show ∃j,x j=(e i).val from hs (e i).property
 have h:AlgebraicIndependent k (x ∘ v):=by
  rw[show x ∘ v=(fun u:s=>u.val) ∘ e by funext i;exact hv i]
  exact hb.1.comp e e.injective
 refine⟨v,h.injective.of_comp,?_⟩
 have he:q.comp (rename v)=aeval (x ∘ v):=by ext i;simp[x]
 rw[show Ideal.Quotient.mkₐ k I=q from rfl,he]
 exact algebraicIndependent_iff_injective_aeval.mp h
end baw.baA
end
section
section
noncomputable section
namespace baw.baA
open Module Finset MvPolynomial abk.Geometry Filter
open scoped Classical
variable{σ k:Type} [Field k][Fintype σ]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable{I J:Ideal (MvPolynomial σ k)}{f:MvPolynomial σ k}{m n:ℕ}
variable{i:σ}{w:σ→ℕ}{a b:ℕ}{g:MvPolynomial σ k}{d:σ →₀ ℕ}
variable{v:Fin n→σ}{j:σ}
/- AtlasTags71 -/
section
theorem uuz(hf:i∉f.vars)(u a:Fin b):
  aDG i a b (f*MvPolynomial.X i^(u:ℕ))=if u=a then f else 0:=by
 change uuJ i a b _=_
 rw[as_sum f,Finset.sum_mul,map_sum]
 by_cases he:u=a
 · subst u
   rw[if_pos rfl]
   refine sum_congr rfl fun d hd=> ?_
   rw[←monomial_add_single]
   exact uuG (by rw[mem_support_notMem_vars_zero hd hf,Nat.zero_mod]) _ _
 rw[if_neg he]
 refine sum_eq_zero fun d hd=> ?_
 rw[←monomial_add_single]
 apply uuF a.isLt
 simp only[Finsupp.add_apply,mem_support_notMem_vars_zero hd hf,zero_add,Finsupp.single_eq_same,
  Nat.mod_eq_of_lt u.isLt]
 exact fun h=>he (Fin.ext h)
theorem uur(h:∀t,v t≠i)(f:MvPolynomial (Fin n) k):
  i∉(rename v f).vars:=by
 intro he
 obtain⟨t,_,ht⟩:=mem_vars_rename _ _ he
 exact h _ ht
theorem uuB(he:i≠j)(hi:∀t,v t≠i)(hj:∀t,v t≠j)
  (hq:Function.Injective ((Ideal.Quotient.mkₐ k (tangent (I.map (aNp w k)))).comp (rename v)))
  (z:Fin (w i)×Fin (w j)→MvPolynomial (Fin n) k)
  (hz:(∑u,rename v (z u)*MvPolynomial.X j^(u.2:ℕ)*MvPolynomial.X i^(u.1:ℕ)) ∈
   tangent (I.map (aNp w k))):∀u,z u=0:=by
 intro a
 have ht:=uuH a.1.isLt hz
 have ht':=uuH a.2.isLt ht
 change uuJ j a.2 (w j) (uuJ i a.1 (w i) _)∈_ at ht'
 rw[map_sum,map_sum] at ht'
 have hf (u:Fin (w i)×Fin (w j)):
   i∉(rename v (z u)*MvPolynomial.X j^(u.2:ℕ)).vars:=by
  rw[mem_vars_iff_degreeOf_ne_zero,degreeOf_mul_X_pow_of_ne _ he,
   ←mem_vars_iff_degreeOf_ne_zero]
  exact uur hi _
 have hh (u:Fin (w i)×Fin (w j)):
   uuJ j a.2 (w j) (uuJ i a.1 (w i)
    (rename v (z u)*MvPolynomial.X j^(u.2:ℕ)*MvPolynomial.X i^(u.1:ℕ))) =
   if u=a then rename v (z u) else 0:=by
  change aDG j _ _ (aDG i _ _ _)=_
  rw[uuz (hf u)]
  by_cases h:u.1=a.1
  · rw[if_pos h,uuz (uur hj _)]
    simp only[Prod.ext_iff,h,true_and]
  rw[if_neg h,uuI,if_neg (fun h'=>h (congrArg Prod.fst h'))]
 simp only[hh,sum_ite_eq',mem_univ,ite_true] at ht'
 exact(map_eq_zero_iff _ hq).mp (Ideal.Quotient.eq_zero_iff_mem.mpr ht')
def uuW(v:Fin n→σ)(i j:σ)(w:σ→ℕ)(k:Type)[Field k](m:ℕ):
  (Fin (w i)×Fin (w j)→ restrictTotalDegree (Fin n) k m) →ₗ[k] MvPolynomial σ k where
 toFun z:= ∑u,rename v (z u).val*MvPolynomial.X j^(u.2:ℕ)*MvPolynomial.X i^(u.1:ℕ)
 map_add':=by
  intro z r
  simp only[Pi.add_apply,Submodule.coe_add,map_add,add_mul,sum_add_distrib]
 map_smul':=by
  intro c z
  simp only[Pi.smul_apply,SetLike.val_smul,map_smul,smul_mul_assoc,Finset.smul_sum,RingHom.id_apply]
theorem uuY(he:i≠j)(hi:∀t,v t≠i)(hj:∀t,v t≠j)
  (hq:Function.Injective ((Ideal.Quotient.mkₐ k (tangent (I.map (aNp w k)))).comp (rename v)))
  (m:ℕ):
  w i*w j*affineHilbertFunction (⊥ : Ideal (MvPolynomial (Fin n) k)) m ≤
   affineHilbertFunction (tangent (I.map (aNp w k))) (m+(w i+w j)):=by
 let J:=tangent (I.map (aNp w k))
 let F:=(Ideal.Quotient.mkₐ k J).toLinearMap.comp (uuW v i j w k m)
 have ht:Function.Injective F:=by
  apply(injective_iff_map_eq_zero F).mpr
  intro z hz
  have hh:=uuB he hi hj hq (fun u=>(z u).val)
   (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  exact funext fun u=>Subtype.ext (hh u)
 have hl:LinearMap.range F≤quotientDegreeLE J (m+(w i+w j)):=by
  rintro _ ⟨z,rfl⟩
  apply mk_mem_quotientDegreeLE
  apply totalDegree_finsetSum_le
  intro u _
  refine(totalDegree_mul _ _).trans ?_
  refine(add_le_add (totalDegree_mul _ _) le_rfl).trans ?_
  rw[totalDegree_X_pow,totalDegree_X_pow]
  have h0:=(z u).property
  rw[mem_restrictTotalDegree] at h0
  have hh:=(totalDegree_rename_le v (z u).val).trans h0
  omega
 have hh:=Submodule.finrank_mono hl
 rw[LinearMap.finrank_range_of_inj ht,Module.finrank_pi_fintype,sum_const,card_univ,smul_eq_mul,Fintype.card_prod,
  Fintype.card_fin,Fintype.card_fin] at hh
 refine(Nat.mul_le_mul_left _ ?_).trans hh
 exact Submodule.finrank_map_le _ _
end
/- AtlasTagCost71 -/
section
theorem uuq(I:Ideal R)(hI:dim I≤n)(a b:ℕ)
  (h:∀m,b*affineHilbertFunction (⊥ : Ideal (MvPolynomial (Fin n) k)) m ≤
   affineHilbertFunction I (m+a)):(b:ℚ)≤cost I n:=by
 let J:=(⊥ : Ideal (MvPolynomial (Fin n) k))
 let P:=Polynomial.C (b:ℚ)*affineHilbertPolynomial J
 let Q:=Polynomial.taylor (a:ℚ) (affineHilbertPolynomial I)
 have hj:dim J=n:=(pwB _ _).trans (Fintype.card_fin _)
 have hp:P.natDegree≤n:=(Polynomial.natDegree_C_mul_le _ _).trans hj.le
 have hq:Q.natDegree≤n:=by unfold Q;rw[Polynomial.natDegree_taylor];exact hI
 have ht:∀ᶠ m:ℕ in atTop,P.eval (m:ℚ)≤Q.eval (m:ℚ):=by
  obtain⟨s,hs⟩:=eventually_atTop.mp (eventually_eval_affineHilbertPolynomial I)
  filter_upwards [eventually_eval_affineHilbertPolynomial J,eventually_ge_atTop s] with m hm hn
  unfold P Q
  rw[Polynomial.eval_mul,Polynomial.eval_C,hm,Polynomial.taylor_eval,←Nat.cast_add,hs _ (by omega)]
  exact_mod_cast h m
 have hc:=Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hp hq ht
 unfold P Q at hc
 rw[Polynomial.coeff_taylor_of_natDegree_le _ hI,Polynomial.coeff_C_mul] at hc
 have he:cost J n=1:=by
  have hh:=t9h J
  rw[hj] at hh
  exact hh.trans affineDegree_bot
 have hh:=mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℚ) n.factorial)
 rw[mul_left_comm] at hh
 unfold cost at he ⊢
 rwa[he,mul_one] at hh
theorem uuX(he:i≠j)(hi:∀t,v t≠i)(hj:∀t,v t≠j)
  (hd:dim (tangent (I.map (aNp w k)))=n)
  (hq:Function.Injective ((Ideal.Quotient.mkₐ k (tangent (I.map (aNp w k)))).comp (rename v))):
  ((w i*w j:ℕ):ℚ)≤lwM (I.map (aNp w k)) n:=
 uuq _ hd.le _ _ (uuY he hi hj hq)
end
end baw.baA
end
end
section
noncomputable section
namespace baw.baA
open Finset MvPolynomial abk.Geometry
open scoped Classical
variable{σ K L τ F:Type} [Field K][Field L][Algebra K L][Field F][Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable{w:σ→ℕ}{s t:ℕ}
variable{f g:MvPolynomial σ K}{x y:MvPolynomial τ F}
variable{I:Ideal (MvPolynomial σ K)}{J:Ideal (MvPolynomial τ F)}
variable{δ:MvPolynomial σ K →ₐ[K] L}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{ρ:MvPolynomial σ K →+* MvPolynomial σ L}
variable[Fintype σ]{N:Net K σ}
/- AtlasMissing71 -/
section
variable  {n b r:ℕ}
variable{c p:ℕ}{u:Finset σ}
variable{i j:σ}
variable{v:Fin n→σ}
omit [Fintype σ] in
theorem utY(δ:A →ₐ[K] L)(w:σ→ℕ)(v:Fin n→σ)
  (f:MvPolynomial (Fin n) K):
  branch δ w (rename v f) =
   rename v (branch (δ.comp (rename v)) (w ∘ v) f):=by
 induction f using MvPolynomial.induction_on with
 | C a=>rw[rename_C,umQ,umQ,rename_C]
 | add f g hf hg=>rw[map_add,map_add,hf,hg,map_add,map_add]
 | mul_X f i hf=>
  rw[map_mul,map_mul,hf,rename_X,umR,map_mul,map_mul,umR,map_add,map_pow,
   rename_C,rename_X,AlgHom.comp_apply,rename_X];rfl
theorem utX(δ:A →ₐ[K] L)(hw:∀i,0<w i)(hf:f≠0)(hi:f∈I):
  ∃a:ℕ,homogeneousComponent a (branch δ w f)∈tangent (I.map (branch δ w)) ∧
   homogeneousComponent a (branch δ w f)≠0:=by
 let d:=dUP δ w f
 have he:=(umS (δ:=δ) (t:=d) hw hf).mpr le_rfl
 rw[uek] at he
 have hx:=ud9 he
 refine⟨d,udD ?_,?_⟩
 · have hy:=(I.map (branch δ w)⊔idealOfVars σ L^(d+1)).sub_mem
    (Ideal.mem_sup_left (Ideal.mem_map_of_mem (branch δ w) hi)) (Ideal.mem_sup_right hx)
   simpa using hy
 · intro h
   rw[h,sub_zero,←uek,umS hw hf] at hx
   exact(Nat.not_succ_le_self d) hx
theorem utW(hw:∀i,0<w i)(hv:Function.Injective v)
  (h:Function.Injective ((Ideal.Quotient.mkₐ L (tangent (I.map (branch δ w)))).comp (rename v))):
  Function.Injective ((Ideal.Quotient.mkₐ K I).comp (rename v)):=by
 apply(injective_iff_map_eq_zero _).mpr
 intro g hg
 have hh:rename v g∈I:=Ideal.Quotient.eq_zero_iff_mem.mp hg
 by_contra hn
 obtain⟨a,ha,hn'⟩:=utX δ hw ((map_ne_zero_iff _ (rename_injective v hv)).mpr hn) hh
 rw[utY,←rename_homogeneousComponent] at ha hn'
 have hz:=(injective_iff_map_eq_zero _).mp h _ (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
 exact hn' (by rw[hz,map_zero])
def hES(I:Ideal A)(w:σ→ℕ)(n b:ℕ):=
 ∀v:Fin n→σ,Function.Injective v →
  Function.Injective ((Ideal.Quotient.mkₐ K I).comp (rename v)) →
   ∃i j,i≠j∧(∀a,v a≠i)∧(∀a,v a≠j)∧b≤w i*w j
theorem hES.bound[IsAlgClosed K](hw:∀i,0<w i)(hp:I.IsPrime)
  (hi:I≤RingHom.ker δ)(hd:dim I=n)(hn:0<n)
  (hs:dim (tangent (I.map (branch δ w)))≤n)(h:hES I w n b):
  (b:ℚ)≤lwM (I.map (branch δ w)) n:=by
 have he:=le_antisymm hs (hd.ge.trans (upU hw hp hi))
 have ht:tangent (I.map (branch δ w))≠ ⊤ := by
  intro hx
  rw[hx,dim,affineHilbertPolynomial_top,Polynomial.natDegree_zero] at he
  omega
 obtain⟨P,hp',hP,hk⟩:=uuo ht
 obtain⟨v,hv,hq⟩:=ut4 hp' (hk.trans he)
 have hv':Function.Injective ((Ideal.Quotient.mkₐ L (tangent (I.map (branch δ w)))).comp
   (rename v)):=by
  apply(injective_iff_map_eq_zero _).mpr
  intro g hg
  exact(injective_iff_map_eq_zero _).mp hq g (Ideal.Quotient.eq_zero_iff_mem.mpr
   (hP (Ideal.Quotient.eq_zero_iff_mem.mp hg)))
 obtain⟨i,j,hij,hi',hj',he'⟩:=h v hv (utW hw hv hv')
 rw[upV] at he hv' ⊢
 exact(Nat.cast_le.mpr he').trans (uuX hij hi' hj' he hv')
theorem ut3(v:Fin n→σ)(hn:n<Fintype.card σ):
  ∃i, ∀a,v a≠i:=by
 by_contra! h
 exact hn.not_ge (by simpa using Fintype.card_le_of_surjective v h)
theorem ut2(v:Fin n→σ)(hn:n+2≤Fintype.card σ)(i:σ):
  ∃j,i≠j∧ ∀a,v a≠j:=by
 obtain⟨j,hj⟩:=ut3 (Fin.cons i v) (by omega)
 exact⟨j,by simpa using hj 0,fun a=>by simpa using hj a.succ⟩
theorem hES.base(I:Ideal A)(hw:∀j,c≤w j)
  (hn:n+2≤Fintype.card σ):hES I w n (c*c):=by
 intro v _ _
 obtain⟨i,hi⟩:=ut3 v (by omega)
 obtain⟨j,hij,hj⟩:=ut2 v hn i
 exact⟨i,j,hij,hi,hj,Nat.mul_le_mul (hw i) (hw j)⟩
theorem hES.relation(hw:∀j,c≤w j)
  (hn:n+2≤Fintype.card σ){l:Type}{s:l→σ}
  (hs:Function.Injective s)(hh:∀i,b≤w (s i))
  (hr:I.comap (rename s:MvPolynomial l K →ₐ[K] A)≠ ⊥):
  hES I w n (b*c):=by
 intro v _ hv
 have ht:∃t, ∀a,v a≠s t:=by
  by_contra! h
  choose y hy using h
  have he:v ∘ y=s:=funext hy
  obtain⟨f,hf,h₀⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hr
  have h₁:rename v (rename y f)∈I:=by rw[rename_rename,he];exact hf
  have h₂:=(injective_iff_map_eq_zero _).mp hv _ (Ideal.Quotient.eq_zero_iff_mem.mpr h₁)
  have hy':Function.Injective y:=Function.Injective.of_comp
   (show Function.Injective (v ∘ y) from he.symm ▸ hs)
  exact h₀ ((injective_iff_map_eq_zero _).mp (rename_injective y hy') f h₂)
 obtain⟨t,ht⟩:=ht
 obtain⟨j,hij,hj⟩:=ut2 v hn (s t)
 exact⟨s t,j,hij,ht,hj,Nat.mul_le_mul (hh t) (hw j)⟩
end
/- AtlasLedger71 -/
section
variable[Finite τ]{n b r:ℕ}
variable{c p:ℕ}{u:Finset σ}
def rYO(Q:pud N π J n b)(r:ℕ):=
 ∀P:Ideal B,P.IsPrime→ P≤J→dim (P.comap π)=dim P+r→0<dim P+r →
  ∀a,hES (P.comap π) N.w (dim P+r) a→(a:ℚ)≤Q.T.mass (dim P) P
theorem rYU[IsAlgClosed K][Fact p.Prime][CharP K p]
  (hπ:Restriction π)(hj:J.IsPrime)(ha:N.Valid p)
  (hs:letI:=hj.comap π;a6K (bb3 (J.comap π)) N.w u)
  (hb:∀i∈u,N.w i≤c)(hd:dim (J.comap π)≤u.card)
  (hn:dim J+r=dim (J.comap π))(hn':Fintype.card σ=n+r)
  (hm:pwF N.w u*c^(u.card-dim (J.comap π))≤b):
  ∃Q:pud N π J n b,rYO Q r:=by
 letI:=hj.comap π
 let δ:=bb3 (J.comap π)
 have he:RingHom.ker δ=J.comap π:=bb6 _
 have hc:=hπ.aeX N.bound hj he
 obtain⟨v,hv,hvd,hvb⟩:=a6K.complete p hs N.bound hb (by rw[bb6];exact hd)
 have hu:=hv.limit N.bound
 rw[bb6] at hvd hvb
 rw[bb6,hvd,←hn] at hu
 obtain⟨h₁,h₂⟩:=unq _ hu
 have hx:dim (tangent (umY π.toRingHom (branch δ N.w) J))≤dim J+r:=h₁
 letI:=bcd K (FractionRing (A ⧸ J.comap π)) p
 refine⟨⟨hc.test hj r hx,rfl,uov hc hj hx hπ.1 hn',?_,?_,?_,?_,?_⟩,?_⟩
 · rw[uou];exact h₂.trans (Nat.cast_le.mpr (hvb.trans hm))
 · intro f hf
   rw[bch N (hj.comap π)]
   exact um2 π.toRingHom ((umS N.bound hf).mpr le_rfl)
 · intro x t h ht
   exact umZ hc hj h ht
 · intro t ht x hx'
   have hh:=N.umW hc ha ht (Ideal.subset_span hx')
   rw[he] at hh
   exact hh
 · intro t ht x y f he' hf g hg
   rw[bch N (hj.comap π)]
   have hh:=N.umT hπ hc ha ht hf he' (Ideal.subset_span hg)
   rw[he] at hh
   exact hh
 · intro P hp h' hd' hh a ha
   have hs':dim (tangent (umY π.toRingHom (branch δ N.w) P))≤dim P+r:=
    (hc.test hj r hx).dimension P
   exact hES.bound (δ:=δ) N.bound (hp.comap π) (by rw[he];exact Ideal.comap_mono h')
    hd' hh hs' ha
end
end baw.baA
end
/- AtlasWeigh71 -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace baw.avW
open baw.baA abk.Geometry MvPolynomial Finset
open ahk.Geo
open scoped Classical
variable{h a b G C n r d l:ℕ}{N:Net Ω (Fin 5)}{P:Ideal R}
variable{τ F:Type} [Field F][Algebra Ω F][Finite τ]
variable{π:R →ₐ[Ω] MvPolynomial τ F}{J:Ideal (MvPolynomial τ F)}
variable{axis:Bool}
structure bbV(N:Net Ω (Fin 5)) (G C:ℕ):Prop where
 valid:N.Valid bb9
 high:∀i,N.w i≤G
 low:∀i,C≤N.w i
 jet:∀j,N.w (rqG slots j)=G
 first:N.w 3=C
 second:N.w 4=C
theorem abn.m2I(s:abn h a b) (g w t):
  bbV (s.net g w t) (3*h*a) (3*h*b):=by
 refine⟨s.valid,?_,s.le,?_,rfl,rfl⟩
 · intro i
   change weights h a b i≤_
   fin_cases i<;>simp[weights,f2t]<;>exact Nat.mul_le_mul_left _ s.agl.le
 · intro i;fin_cases i<;>rfl
def rqh(axis:Bool)(G C:ℕ):=if axis then C*C else G*C
theorem bbV.pos(q:bbV N G C):0<C:=q.first ▸ N.bound 3
theorem bbV.floor(q:bbV N G C)(hp:Parent P axis):
  hES P N.w 3 (rqh axis G C):=by
 cases axis with
 | true=>exact hES.base _ q.low (by decide)
 | false=>
  apply hES.relation (s:=rqG slots) q.low (by decide)
   (fun _ _ h=>Sum.inl.inj (slots.injective h)) (fun i=>(q.jet i).ge)
  intro he
  have hj:dim (psN P)=2:=hp.jets
  rw[psN,he,pwB,Fintype.card_fin] at hj
  omega
section
variable{σ K L:Type} [Field K][Field L][Algebra K L][Fintype σ] [deq:DecidableEq σ]
variable{i j:σ}{w:σ→ℕ}{u:Finset σ}
variable{f g:MvPolynomial σ K}{δ:MvPolynomial σ K →ₐ[K] L}
theorem rYQ(w:σ→ℕ)(hi:i∈u):
  pwF w (u.erase i)=pwF w u*w i:=by
 have he:deq=(fun _ _=>Classical.propDecidable _):=Subsingleton.elim _ _
 rw[he];exact un7 w hi
theorem rYR(hw:∀i,0<w i)
  (hf:f∈RingHom.ker δ)(h₁:pderiv i f∉RingHom.ker δ):
  a6K δ w (univ.erase i):=by
 have he:deq=(fun _ _=>Classical.propDecidable _):=Subsingleton.elim _ _
 rw[he];exact uon hw hf h₁
theorem ut1(hw:∀i,0<w i)(hf:f∈RingHom.ker δ)(hg:g∈RingHom.ker δ)
  (hne:i≠j)(amJ:pderiv i f*pderiv j g-pderiv j f*pderiv i g∉RingHom.ker δ):
  a6K δ w ((univ.erase i).erase j):=by
 have he:deq=(fun _ _=>Classical.propDecidable _):=Subsingleton.elim _ _
 rw[he];exact uoo hw hf hg hne amJ
end
def bb5:Finset (Fin 5):=(univ.erase 3).erase 4
theorem bbV.solves(q:bbV N G C)(hp:P.IsPrime)(h:dQI P):
  letI:=hp;a6K (bb3 P) N.w bb5:=by
 let:=hp
 obtain⟨f,hf,g,hg,hfg⟩:=h
 exact ut1 (δ:=bb3 P) (i:=3) (j:=4) (f:=f) (g:=g) N.bound (by rw[bb6];exact hf)
  (by rw[bb6];exact hg) (by norm_num) (by rw[bb6];exact hfg)
theorem bbV.aCv(q:bbV N G C):∀k∉bb5,N.w k≤C:=by
 intro k hk
 fin_cases k<;>first | exact q.first.le | exact q.second.le | exact False.elim (hk (by simp[bb5]))
theorem bbV.two(q:bbV N G C)(hπ:Restriction π)(hj:J.IsPrime)
  (h:dQI (J.comap π))(hd:dim (J.comap π)≤3)
  (hn:dim J+r=dim (J.comap π))(hn':5=n+r):
  ∃Q:pud N π J n (C*C*G^(3-dim (J.comap π))),rYO Q r:=by
 have hc:bb5.card=3:=by simp[bb5]
 apply rYU hπ hj q.valid (q.solves (hj.comap π) h) (fun i _=>q.high i)
  (hd.trans hc.ge) hn ((Fintype.card_fin _).trans hn')
 rw[hc,bb5]
 erw [rYQ N.w (show(4:Fin 5)∈univ.erase 3 by simp),
  rYQ N.w (mem_univ (3:Fin 5))]
 rw[q.first,q.second,show pwF N.w univ=1 by simp[pwF],one_mul]
theorem bbV.one(q:bbV N G C)(hπ:Restriction π)(hj:J.IsPrime)
  (h:psy (J.comap π))(hd:dim (J.comap π)=3)
  (hn:dim J+r=dim (J.comap π))(hn':5=n+r):
  ∃Q:pud N π J n (G*C),rYO Q r:=by
 obtain⟨f,hf,hg⟩:=h
 obtain⟨i,hi,hw⟩:∃i,pderiv i f∉J.comap π∧N.w i=C:=by
  rcases hg with ht|ht
  · exact⟨3,ht,q.first⟩
  · exact⟨4,ht,q.second⟩
 have he:(univ.erase i).card=4:=by simp
 refine rYU (u:=univ.erase i) hπ hj q.valid ?_ (fun j _=>q.high j)
  (by omega) hn ((Fintype.card_fin _).trans hn') ?_
 · let:=hj.comap π
   apply rYR (f:=f) N.bound
   · rwa[bb6]
   · rwa[bb6]
 · erw [rYQ N.w (mem_univ i)]
   rw[he,hd,hw,show pwF N.w univ=1 by simp[pwF],one_mul,
    show 4-3=1 by decide,pow_one,mul_comm]
theorem bbV.parent(q:bbV N G C)(hπ:Restriction π)
  (hj:J.IsPrime)(hp:Parent (J.comap π) axis)
  (hn:dim J+r=dim (J.comap π))(hn':5=n+r):
  ∃Q:pud N π J n (rqh axis G C),rYO Q r:=by
 cases axis with
 | false=>exact q.one hπ hj hp.asH hp.size hn hn'
 | true=>
  have hu:=q.two hπ hj hp.asH hp.size.le hn hn'
  rw[hp.size,Nat.sub_self,pow_zero,mul_one] at hu
  exact hu
end baw.avW
end
end
noncomputable section
namespace baw.baA
open Finset MvPolynomial abk.Geometry
open scoped Classical
variable{σ K L:Type} [Field K][Field L][Algebra K L]
local notation "A" => MvPolynomial σ K
section
local notation "B" => MvPolynomial σ L
variable{w:σ→ℕ}{s t n b p q:ℕ}{x:σ→K}
variable{f g:MvPolynomial σ K}{d a:σ →₀ ℕ}
variable{I:Ideal (MvPolynomial σ K)}{δ:MvPolynomial σ K →ₐ[K] L}
variable{u v:Finset σ}{i:σ}
/- AtlasIsle71 -/
section
def uuU(u:Finset σ)(q:ℕ)(d:σ →₀ ℕ):= ∀i∈u,q∣d i
def ut5(u:Finset σ)(q:ℕ):A →ₗ[K] A where
 toFun f:=AddMonoidAlgebra.ofCoeff (Finsupp.filter (uuU u q) f.coeff)
 map_add' f g:=by
  ext d
  simp only[Finsupp.filter_apply,
   AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  split<;>simp
 map_smul' c f:=by
  ext d
  simp only[RingHom.id_apply,Finsupp.filter_apply,
   AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply]
  split<;>simp
theorem ut8(u:Finset σ)(q:ℕ)(f:A)(d:σ →₀ ℕ):
  (ut5 u q f).coeff d=if uuU u q d then f.coeff d else 0:=by
 simp[ut5,Finsupp.filter_apply]
theorem uue(u:Finset σ)(q:ℕ)(d:σ →₀ ℕ)(c:K):
  ut5 u q (monomial d c)=if uuU u q d then monomial d c else 0:=by
 ext a
 rw[ut8]
 by_cases h:d=a
 · subst a;split<;>simp
 · split_ifs<;>simp[coeff_monomial,h]
theorem ut9(h:∀d∈f.support,uuU u q d):ut5 u q f=f:=by
 ext d;rw[ut8]
 split
 · rfl
 next hd=>exact(not_ne_iff.mp (mt mem_support_iff.mpr (mt (h d) hd))).symm
theorem uud(h:d∈(ut5 u q f).support):d∈f.support∧uuU u q d:=by
 rw[mem_support_iff,ut8] at h
 split at h
 next hy=>exact⟨mem_support_iff.mpr h,hy⟩
 contradiction
theorem uuj(h:v⊆u)(hd:b∣q)(f:A):
  ut5 u q (ut5 v b f)=ut5 u q f:=by
 ext d;rw[ut8,ut8,ut8]
 by_cases he:uuU u q d
 · have hh:uuU v b d:=fun j hj=>hd.trans (he _ (h hj))
   simp[he,hh]
 simp[he]
theorem uuk(u v:Finset σ)(q b:ℕ)(f:A):
  ut5 u q (ut5 v b f)=ut5 v b (ut5 u q f):=by
 ext d;simp only[ut8];split_ifs<;>rfl
theorem uub(u v:Finset σ)(q:ℕ)(f:A):
  ut5 (u ∪ v) q f=ut5 u q (ut5 v q f):=by
 ext d;simp only[ut8]
 have he:uuU (u ∪ v) q d↔uuU u q d∧uuU v q d:=by simp[uuU];grind
 rw[he];split_ifs<;>tauto
omit [Algebra K L] in
theorem uuc(φ:K →+* L)(u:Finset σ)(q:ℕ)(f:A):
  ut5 u q (MvPolynomial.map φ f)=MvPolynomial.map φ (ut5 u q f):=by
 ext d;rw[ut8,coeff_map,coeff_map,ut8]
 split<;>simp
theorem uuf(h:uuU u q a)(c:K)(f:A):
  ut5 u q (monomial a c*f)=monomial a c*ut5 u q f:=by
 induction f using MvPolynomial.induction_on' with
 | add f g hf hg=>rw[mul_add,map_add,hf,hg,map_add,mul_add]
 | monomial d y=>
  have he:uuU u q (a+d)↔uuU u q d:=by
   simp only[uuU,Finsupp.add_apply]
   exact forall_congr' fun j=>forall_congr' fun hj=>⟨fun ho=>by simpa using Nat.dvd_sub ho (h _ hj),fun ho=>Nat.dvd_add (h _ hj) ho⟩
  rw[monomial_mul_monomial,uue,uue,he]
  split<;>simp[monomial_mul_monomial]
theorem ut6(u:Finset σ)(q:ℕ)(c:K)(f:A):
  ut5 u q (C c*f)=C c*ut5 u q f:=uuf (a:=0) (by simp[uuU]) c f
theorem uug(hp:0<p)[Fact p.Prime][CharP K p]
  (u:Finset σ)(q:ℕ)(f:A):
  ut5 u (p*q) (f^p)=(ut5 u q f)^p:=by
 induction f using MvPolynomial.induction_on' with
 | add f g hf hg=>rw[add_pow_char,map_add,hf,hg,map_add,add_pow_char]
 | monomial d c=>
  have he:uuU u (p*q) (p•d)↔uuU u q d:=by
   simp[uuU,Finsupp.smul_apply,smul_eq_mul,mul_dvd_mul_iff_left hp.ne']
  rw[monomial_pow,uue,uue,he]
  split<;>simp[monomial_pow,zero_pow hp.ne']
end
/- AtlasReturn71 -/
section
theorem uui(h:uuU u q (Finsupp.single i b))(f:A):
  ut5 u q («X» i ^ b * f) = «X» i ^ b * ut5 u q f := by
 rw[ X_pow_eq_monomial,uuf h]
theorem uul[Fact p.Prime][CharP K p]
  (x:σ→K)(u:Finset σ)(n:ℕ)(i:σ)(f:A):
  let b:=if i∈u then p^n else 1
  ut5 u (p^n) ((around (-x) («X» i))^b * f) = (around (-x) («X» i))^b * ut5 u (p^n) f := by
 simp only[around,aeval_X,Pi.neg_apply]
 split
 next h=>
  have hs:uuU u (p^n) (Finsupp.single i (p^n)):=by
   intro j _
   by_cases hh:i=j
   · subst j;simp
   simp[hh]
  rw[add_pow_char_pow,←map_pow,add_mul,map_add,ut6,uui hs,add_mul]
 next h=>
  have hs:uuU u (p^n) (Finsupp.single i 1):=by
   intro j hj
   have hh:i≠j:=by rintro rfl;contradiction
   simp[hh]
  have he:=uui hs f
  rw[pow_one] at he
  rw[pow_one,add_mul,map_add,ut6,he,add_mul]
theorem uum[Fact p.Prime][CharP K p](x:σ→K)(c:K)
  (hi:(if i∈u then p^n else 1)≤d i):
  aeval x (ut5 u (p^n) (around (-x) (monomial d c)))=0:=by
 let b:=if i∈u then p^n else 1
 have hp:0<b:=by
  dsimp[b];split;exact pow_pos (Fact.out:Nat.Prime p).pos _;exact Nat.zero_lt_one
 have hd:Finsupp.single i b≤d:=Finsupp.single_le_iff.mpr hi
 have he : monomial d c = «X» i^b*monomial (d - Finsupp.single i b) c := by
  rw[ X_pow_eq_monomial,monomial_mul_monomial,add_tsub_cancel_of_le hd,one_mul]
 rw[he,map_mul,map_pow,uul x u n i,map_mul,map_pow]
 have hv : aeval x (around (-x) («X» i)) = 0 := by simp [around]
 rw[hv,zero_pow hp.ne',zero_mul]
variable[Fintype σ]
theorem utZ(h:(q-1) * ∑i∈v,w i<Finsupp.weight w d):
  ∃i,(if i∈v then q else 1)≤d i:=by
 by_contra! hn
 rw[Finsupp.weight_apply,Finsupp.sum_fintype d _ (by simp)] at h
 apply h.not_ge
 rw[Finset.mul_sum]
 calc
  _= ∑j∈v,d j*w j:=by
   symm
   apply sum_subset (subset_univ _)
   intro i _ hi
   have hu:=hn i
   simp[hi] at hu
   simp[hu]
  _≤_:=sum_le_sum fun i hi=>Nat.mul_le_mul_right _ (by have:=hn i;rw[ite_eq_left hi] at this;omega)
theorem dZ2.uun[Fact p.Prime][CharP K p](h:dZ2 w x f t)
  (hl:(p^n-1) * ∑i∈v,w i<t):
  aeval x (ut5 v (p^n) f)=0:=by
 have he:around (-x) (around x f)=f:=by simpa using amj (-x) f
 rw[←he]
 rw[as_sum (around x f),map_sum,map_sum,map_sum]
 apply sum_eq_zero
 intro d hd
 obtain⟨i,hi⟩:=utZ (hl.trans_le (h d hd))
 exact uum x _ hi
theorem uua[Fact p.Prime][CharP K p]
  (h:dZ2 w (umM δ) (original L f) t)
  (hl:(p^n-1) * ∑i∈v,w i<t):
  ut5 v (p^n) f∈RingHom.ker δ:=by
 let:CharP L p:=charP_of_injective_algebraMap (algebraMap K L).injective p
 have hh:=dZ2.uun h hl
 unfold original at hh
 rw[uuc] at hh
 exact(image_eval δ _).symm.trans hh
end
/- AtlasScrub71 -/
section
def uuP(i:σ)(f:A):ℕ→ A
| 0=>f
| n+1=>MvPolynomial.X i*pderiv i (uuP i f n)
theorem uuQ(i:σ)(f:A)(n:ℕ)(d:σ →₀ ℕ):
  (uuP i f n).coeff d=f.coeff d*(d i:K)^n:=by
 induction n with
 | zero=>simp[uuP]
 | succ n ih=>rw[uuP,upW,ih,pow_succ,mul_assoc]
theorem uuS(h:∀d∈f.support,uuU v p d)(i:σ)(n:ℕ):
  ∀d∈(uuP i f n).support,uuU v p d:=by
 intro d hd
 rw[mem_support_iff,uuQ] at hd
 exact h _ (mem_support_iff.mpr (left_ne_zero_of_mul hd))
theorem uuR[Fact p.Prime][CharP K p](i:σ)(f:A):
  ut5 {i} p f=f-uuP i f (p-1):=by
 ext d
 rw[ut8,coeff_sub,uuQ]
 simp only[uuU,mem_singleton,forall_eq]
 have hp:=(Fact.out:Nat.Prime p)
 split
 next h=>
  rw[(CharP.cast_eq_zero_iff K p _).mpr h,zero_pow (show p-1≠0 by have:=hp.one_lt;omega),mul_zero,sub_zero]
 next h=>
  have hc:=mt (CharP.cast_eq_zero_iff K p _).mp h
  have he:(d i:K)^(p-1)=1:=by
   apply mul_right_cancel₀ hc
   rw[←pow_succ,Nat.sub_add_cancel hp.pos,one_mul,←frobenius_def,map_natCast]
  rw[he,mul_one,sub_self]
theorem uuV[CharP K p](h:∀d∈f.support,uuU v p d)(hi:i∈v):
  pderiv i f=0:=by
 have he:MvPolynomial.X i*pderiv i f=0:=by
  ext d
  rw[upW]
  by_cases hd:d∈f.support
  · simp[(CharP.cast_eq_zero_iff K p _).mpr (h d hd i hi)]
  simp[not_ne_iff.mp (mt mem_support_iff.mpr hd)]
 exact(mul_eq_zero.mp he).resolve_left (X_ne_zero _)
variable[Fintype σ][IsAlgClosed K]
variable[Fact p.Prime][CharP K p]
omit [Fact p.Prime] in
theorem a6K.uuT(hw:∀j,0<w j)(h:a6K δ w u)
  (hd:u.card=dim (RingHom.ker δ))(hf:f∈RingHom.ker δ)
  (hs:∀d∈f.support,uuU uᶜ p d)(i:σ)(n:ℕ):
  uuP i f n∈RingHom.ker δ:=by
 induction n with
 | zero=>exact hf
 | succ n ih=>
  exact Ideal.mul_mem_left _ _ (h.upz hw hd ih
   (fun j hj=>by rw[uuV (uuS hs i n) (mem_compl.mpr hj)];exact Ideal.zero_mem _) i)
theorem a6K.uud(hw:∀j,0<w j)(h:a6K δ w u)
  (hd:u.card=dim (RingHom.ker δ))(hf:f∈RingHom.ker δ)
  (hs:∀d∈f.support,uuU uᶜ p d)(v:Finset σ):
  ut5 v p f∈RingHom.ker δ:=by
 induction v using Finset.induction_on with
 | empty=>
  rw[ut9 (by simp[uuU])]
  exact hf
 | @insert i v hi ih=>
  rw[←singleton_union,uub,uuR]
  exact Ideal.sub_mem _ ih (h.uuT hw hd ih
   (fun d hd=>hs d (baw.baA.uud hd).1) i (p-1) (p:=p))
theorem a6K.ut7(hw:∀j,0<w j)(h:a6K δ w u)
  (hd:u.card=dim (RingHom.ker δ))(hf:ut5 uᶜ (p^n) f∈RingHom.ker δ):
  ut5 univ (p^n) f∈RingHom.ker δ:=by
 induction n generalizing f with
 | zero=>
  rw[pow_zero,ut9 (by simp[uuU])] at hf ⊢
  exact hf
 | succ n ih=>
  rw[pow_succ'] at hf ⊢
  let g:=ut5 univ p (ut5 uᶜ (p*p^n) f)
  have hs:∀d∈(ut5 uᶜ (p*p^n) f).support,uuU uᶜ p d:=
   fun d hd j hj=>dvd_trans (dvd_mul_right _ _) ((baw.baA.uud hd).2 j hj)
  have hg:g∈RingHom.ker δ:=h.uud hw hd hf hs univ
  obtain⟨z,hz⟩:=unc (p:=p) (f:=g) (fun i=>
   uuV (fun _ hd=>(baw.baA.uud hd).2) (mem_univ i))
  have h₁:ut5 uᶜ (p*p^n) (z^p)=g:=by
   rw[hz]
   apply ut9
   exact fun d hd=>(baw.baA.uud (baw.baA.uud hd).1).2
  have he:ut5 univ (p*p^n) (z^p)=ut5 univ (p*p^n) f:=by
   rw[hz]
   dsimp[g]
   rw[uuj (le_refl _) (dvd_mul_right _ _),uuj (subset_univ _) (dvd_refl _)]
  rw[uug (Fact.out:Nat.Prime p).pos] at h₁
  have hu:=ih (f:=z) ((RingHom.ker_isPrime δ).mem_of_pow_mem p (h₁.symm ▸ hg))
  rw[←he,uug (Fact.out:Nat.Prime p).pos]
  exact Ideal.pow_mem_of_mem _ hu _ (Fact.out:Nat.Prime p).pos
end
/- AtlasPin71 -/
section
variable[Finite σ]{J:Ideal (MvPolynomial σ K)}
theorem uuM(hp:J.IsPrime)(hd:dim J=0)
  (h:∀P:Ideal A,P.IsPrime→I≤P→ P≤J→J≤P):
  ∃m:ℕ,0< m∧ ∀t:ℕ,J^m≤I⊔J^t:=by
 induction I using WellFounded.induction (wellFounded_gt (α:=Ideal A)) with
 | h I ih=>
  by_cases hl:I≤J
  · by_cases hi:I.IsPrime
    · exact⟨1,by decide,fun _=>by rw[pow_one];exact le_sup_of_le_left (h I hi le_rfl hl)⟩
    obtain⟨g,hg,hf⟩:=ud4 (ne_top_of_le_ne_top hp.ne_top hl) hi
    obtain⟨a,ha,hu⟩:=ih _ hg (fun P hp hv=>h P hp (hg.le.trans hv))
    obtain⟨b,hb,hv⟩:=ih _ hf (fun P hp hw=>h P hp (hf.le.trans hw))
    refine⟨a+b,by omega,fun t=> ?_⟩
    rw[pow_add]
    apply le_trans (mul_le_mul' (hu t) (hv t))
    rw[Ideal.sup_mul,Ideal.mul_sup,Ideal.sup_mul]
    refine sup_le (sup_le (sup_le (Ideal.mul_le_left.trans le_sup_left)
     (le_sup_of_le_left ?_)) (Ideal.mul_le_right.trans le_sup_right)) (Ideal.mul_le_left.trans le_sup_right)
    apply Ideal.span_singleton_mul_le_iff.mpr
    exact fun z hz=>(mul_comm g z).symm ▸ Submodule.mem_colon_singleton.mp hz
  · have he:I⊔J= ⊤ := by
     by_contra ht
     have he:=hHz hp (lt_of_le_not_ge le_sup_right (fun hh=>hl (le_trans le_sup_left hh))) ht
     omega
    exact⟨1,by decide,fun _=>by rw[Ideal.sup_pow_eq_top he];exact le_top⟩
theorem uuL(hd:dim J=0)(n:ℕ):
  Module.Finite K (A ⧸ (J^n)):=by
 let:Module.Finite K (A ⧸ J):=moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hd
 let:Algebra.IsIntegral K (A ⧸ J):=Algebra.IsIntegral.of_finite K _
 apply Algebra.finite_iff_isIntegral_and_finiteType.mpr
 refine⟨⟨fun x=> ?_⟩,inferInstance⟩
 obtain⟨y,rfl⟩:=Ideal.Quotient.mk_surjective x
 obtain⟨P,hm,he⟩:=Algebra.IsIntegral.isIntegral (R:=K) (Ideal.Quotient.mkₐ K J y)
 change Polynomial.aeval (Ideal.Quotient.mkₐ K J y) P=0 at he
 rw[Polynomial.aeval_algHom_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem] at he
 refine⟨P^n,hm.pow _,?_⟩
 change Polynomial.aeval (Ideal.Quotient.mkₐ K (J^n) y) (P^n)=0
 rw[Polynomial.aeval_algHom_apply,map_pow,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]
 exact Ideal.pow_mem_pow he _
omit [Finite σ] in
theorem uuK[Module.Finite K (A ⧸ I)](α β:(σ →₀ ℕ)→ℕ):
  ∃m:ℕ, ∀f:A, ∃g:A,f-g∈I∧wt α g≤ m∧wt β g≤ m:=by
 let φ:=(Ideal.Quotient.mkₐ K I).toLinearMap
 obtain⟨l,hl⟩:=LinearMap.exists_rightInverse_of_surjective φ
  (LinearMap.range_eq_top.mpr (show Function.Surjective φ from Ideal.Quotient.mk_surjective))
 obtain⟨a,_,ha⟩:=uho (LinearMap.range l) α
 obtain⟨b,_,hb⟩:=uho (LinearMap.range l) β
 refine⟨max (wt α a) (wt β b),fun f=>⟨l (φ f),?_,(ha _ ⟨_,rfl⟩).trans (le_max_left _ _),
  (hb _ ⟨_,rfl⟩).trans (le_max_right _ _)⟩⟩
 apply Ideal.Quotient.eq_zero_iff_mem.mp
 change φ (f-_)=0
 rw[map_sub,←LinearMap.comp_apply,hl,LinearMap.id_apply,sub_self]
end
section
variable{J H:Ideal (MvPolynomial σ K)}{α β:(σ →₀ ℕ)→ℕ}{D W k m:ℕ}
/- AtlasExtend71 -/
section
theorem k1w(hf:wt α f≤n)(hg:wt α g≤n):wt α (f+g)≤n:=by
 unfold wt at *
 rw[Finset.sup_le_iff] at hf hg ⊢
 intro d hd
 rcases mem_union.mp (support_add hd) with h|h
 · exact hf d h
 exact hg d h
theorem uu0(h:∀a b,α (a+b)=α a+α b)(hf:wt α f≤n)(hg:wt α g≤ m):
  wt α (f*g)≤n+m:=by
 unfold wt at *
 rw[Finset.sup_le_iff] at hf hg ⊢
 intro d hd
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hd)
 rw[h];exact Nat.add_le_add (hf _ ha) (hg _ hb)
def covered(α β:(σ →₀ ℕ)→ℕ)(D W:ℕ)(I:Ideal A)(f:A):=
 ∃g:A,f-g∈I∧wt α g≤D∧wt β g≤W
theorem covered.free(h:f∈I):covered α β D W I f:=⟨0,by simpa,by simp[wt],by simp[wt]⟩
theorem covered.add(h:covered α β D W I f)(h':covered α β D W I g):
  covered α β D W I (f+g):=by
 obtain⟨x,hx,h₁,h₂⟩:=h
 obtain⟨y,hy,h₃,h₄⟩:=h'
 exact⟨x+y,by rw[add_sub_add_comm];exact I.add_mem hx hy,k1w h₁ h₃,k1w h₂ h₄⟩
variable{S:Set (MvPolynomial σ K)}
theorem covered.step(ha:∀a b,α (a+b)=α a+α b)(hb:∀a b,β (a+b)=β a+β b)
  (hs:∀f∈S,wt α f≤D∧wt β f≤W)
  (h:∀g:A,covered α β n m (I⊔H) g)(hf:f∈Ideal.span S):
  ∀a:A,covered α β (D+n) (W+m) (Ideal.span S*I⊔H) (a*f):=by
 induction hf using Submodule.span_induction with
 | mem f hf=>
  intro a
  obtain⟨g,hg,h₁,h₂⟩:=h a
  obtain⟨x,hx,y,hy,he⟩:=Submodule.mem_sup.mp hg
  refine⟨f*g,?_,uu0 ha (hs f hf).1 h₁,uu0 hb (hs f hf).2 h₂⟩
  rw[mul_comm a,←mul_sub,←he,mul_add]
  exact Submodule.add_mem_sup (Ideal.mul_mem_mul (Ideal.subset_span hf) hx) (H.mul_mem_left _ hy)
 | zero=>intro a;rw[mul_zero];exact covered.free (Ideal.zero_mem _)
 | add f g _ _ hf hg=>
  intro a
  rw[mul_add];exact(hf a).add (hg a)
 | smul a f _ hf=>
  intro b
  rw[smul_eq_mul,←mul_assoc];exact hf _
theorem uup[Finite σ](ha:∀a b,α (a+b)=α a+α b)
  (hb:∀a b,β (a+b)=β a+β b)
  (hs:∀f∈S,wt α f≤D∧wt β f≤W)
  (hp:J.IsPrime)(hd:dim J=0)(h:∀P:Ideal A,P.IsPrime→Ideal.span S≤P→ P≤J→J≤P):
  ∃m:ℕ, ∀k n:ℕ, ∀f:A,
   covered α β (k*D+m) (k*W+m) ((Ideal.span S)^k⊔J^n) f:=by
 obtain⟨t,_,ht⟩:=uuM hp hd h
 let:=uuL hd t
 obtain⟨m,hm⟩:=uuK (I:=J^t) α β
 refine⟨m,?_⟩
 intro k n
 induction k with
 | zero=>
  intro f
  apply covered.free
  simp
 | succ k ih=>
  intro f
  obtain⟨g,hg,h₁,h₂⟩:=hm f
  obtain⟨x,hx,y,hy,he⟩:=Submodule.mem_sup.mp (ht n hg)
  have hx':=covered.step (I:=(Ideal.span S)^k) (H:=J^n) ha hb hs ih hx 1
  rw[one_mul,←pow_succ',show D+(k*D+m)=(k+1)*D+m by ring,show W+(k*W+m)=(k+1)*W+m by ring] at hx'
  have hg':covered α β ((k+1)*D+m) ((k+1)*W+m) ((Ideal.span S)^(k+1)⊔J^n) g:=
   ⟨g,by simp,by omega,by omega⟩
  rw[show f=x+y+g by rw[he,sub_add_cancel]]
  exact(hx'.add (covered.free (Ideal.mem_sup_right hy))).add hg'
end
/- AtlasBundle71 -/
section
variable[Fintype σ]
theorem uuO[IsAlgClosed K][Fact p.Prime][CharP K p]
  (n:ℕ)(f:A):∃z:A,z^(p^n)=ut5 univ (p^n) f:=by
 let q:=p^n
 have hq:0<q:=pow_pos (Fact.out:Nat.Prime p).pos _
 induction f using MvPolynomial.induction_on' with
 | add f g hf hg=>
  obtain⟨x,hx⟩:=hf
  obtain⟨y,hy⟩:=hg
  exact⟨x+y,by rw[add_pow_char_pow,hx,hy,map_add]⟩
 | monomial d c=>
  rw[uue]
  split
  next h=>
   obtain⟨x,hx⟩:=IsAlgClosed.exists_pow_nat_eq c hq
   let a:σ →₀ ℕ:=Finsupp.equivFunOnFinite.symm fun j=>d j/q
   have ha:q•a=d:=by
    ext i
    rw[Finsupp.smul_apply,smul_eq_mul];exact Nat.mul_div_cancel' (h i (mem_univ i))
   exact⟨monomial a x,by rw[monomial_pow,show p^n=q from rfl,ha,hx]⟩
  exact⟨0,zero_pow hq.ne'⟩
theorem uuh[Fact p.Prime][CharP K p](n:ℕ)(f:A):
  ut5 univ (p^n) (f^(p^n))=f^(p^n):=by
 induction n with
 | zero=>rw[pow_zero,ut9 (by simp[uuU])]
 | succ n ih=>
  have he:=uug (Fact.out:Nat.Prime p).pos univ (p^n) (f^(p^n))
  rw[ih,←pow_mul,←pow_succ,←pow_succ'] at he
  exact he
theorem uuZ(hf:wt α f<q*(D+1))(ha:∀a b,α (a+b)=α a+α b)
  (h:g^q=ut5 univ q f):wt α g≤D:=by
 by_cases hg:g=0
 · simp[hg,wt]
 have hv:wt α (ut5 univ q f)≤wt α f:=by
  exact Finset.sup_le (fun d hd=>Finset.le_sup (f:=α) (uud hd).1)
 rw[←h,f2E ha hg] at hv
 exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (hv.trans_lt hf))
theorem a6K.extract[IsAlgClosed K][Fact p.Prime][CharP K p]
  (hw:∀j,0<w j)(h:a6K δ w u)
  (hd:u.card=dim (RingHom.ker δ))
  (ha:∀a b,α (a+b)=α a+α b)(hb:∀a b,β (a+b)=β a+β b)
  (hf:dZ2 w (umM δ) (original L (f^(p^n)-g)) t)
  (hl:(p^n-1) * ∑i∈uᶜ,w i<t)
  (hα:wt α g<p^n*(D+1))(hβ:wt β g<p^n*(W+1)):
  covered α β D W (RingHom.ker δ) f:=by
 obtain⟨z,hz⟩:=uuO (p:=p) n g
 refine⟨z,?_,uuZ hα ha hz,uuZ hβ hb hz⟩
 have hh:=h.ut7 hw hd (uua hf hl)
 rw[map_sub,uuh,←hz,←sub_pow_char_pow] at hh
 exact(RingHom.ker_isPrime δ).mem_of_pow_mem _ hh
end
end
end
/- AtlasBridgeOrder71 -/
section
local notation "Gm" => MvPolynomial σ L
variable{w:σ→ℕ}{s t n b p q:ℕ}{x:σ→K}
variable{f g:MvPolynomial σ K}{d a:σ →₀ ℕ}
variable{I:Ideal (MvPolynomial σ K)}{δ:MvPolynomial σ K →ₐ[K] L}
variable{u v:Finset σ}{i:σ}
variable{J H:Ideal (MvPolynomial σ K)}{α β:(σ →₀ ℕ)→ℕ}{D W k m:ℕ}
variable{τ F:Type} [Field F][Algebra K F]
local notation "B" => MvPolynomial τ F
variable{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{P Q:Ideal (MvPolynomial τ F)}
variable{ρ:MvPolynomial σ K →+* MvPolynomial σ L}
variable{y z:MvPolynomial τ F}
theorem uuw(hc:umJ π.toRingHom ρ P)(s t:ℕ):
  unC π.toRingHom ρ hc s*unC π.toRingHom ρ hc t ≤
  unC π.toRingHom ρ hc (s+t):=by
 apply Ideal.mul_le.mpr
 rintro x ⟨a,b,⟨ha,hb⟩,hx⟩ y ⟨c,d,⟨hc',hd⟩,hy⟩
 refine⟨a*c,b*d,⟨?_,unH hb hd⟩,?_⟩
 · rw[map_mul,ha,hc',map_mul];ring
 rw[uek] at hx hy ⊢
 rw[map_mul,pow_add]
 exact Ideal.mul_mem_mul hx hy
theorem uuv(hc:umJ π.toRingHom ρ P)
  (h:Q≤unC π.toRingHom ρ hc t)(k:ℕ):
  Q^k≤unC π.toRingHom ρ hc (k*t):=by
 induction k with
 | zero=>
  intro x _
  obtain⟨a,b,hb⟩:=hc.cover x
  exact⟨a,b,hb,by rw[zero_mul,uek,pow_zero,Ideal.one_eq_top];trivial⟩
 | succ k ih=>
  rw[Nat.succ_mul,pow_succ]
  exact le_trans (mul_le_mul' ih h) (uuw hc _ _)
theorem uut(hc:umJ π.toRingHom ρ P)(k:ℕ):
  P^k≤unC π.toRingHom ρ hc k:=by
 suffices P≤unC π.toRingHom ρ hc 1 by simpa using uuv hc this k
 intro x hx
 obtain⟨a,b,hb⟩:=hc.cover x
 exact⟨a,b,hb,(hc.fCz _).mp (by rw[hb.1];exact P.mul_mem_right _ hx)⟩
variable[Fintype σ]
theorem uus(hπ:Restriction π)(hw:∀i,0<w i)
  (hc:umJ π.toRingHom (branch δ w) P)
  (h:π f∈unC π.toRingHom (branch δ w) hc t):
  dZ2 w (umM δ) (original L f) t:=by
 by_cases hf:f=0
 · rw[hf,map_zero];exact dZ2.zero _ _ _
 obtain⟨a,b,⟨ha,hb⟩,hh⟩:=h
 have he:a=f*b:=hπ.1 (by rw[map_mul];exact ha)
 have hu:=(umV hw).not.mp hb
 have hv:b≠0:=by rintro rfl;exact hu (map_zero _)
 rw[he,umS hw (mul_ne_zero hf hv),unA _ _ hf hv,unB w hu,add_zero] at hh
 exact(bb8 hf).mp hh
variable{N:Net K σ}
theorem Net.uuu(N:Net K σ)[CharP L p](hc:umJ π.toRingHom (branch δ N.w) P)
  (hv:N.Valid p)(ht:t≤N.T):
  Ideal.span (π '' (N.V t:Set A))≤unC π.toRingHom (branch δ N.w) hc
   (t-N.top (RingHom.ker δ)):=by
 apply Ideal.span_le.mpr
 rintro _ ⟨x,hx,rfl⟩
 exact um2 π.toRingHom ((umX N.bound).mpr (N.order δ hv ht hx))
omit [Fintype σ] in
theorem Restriction.ut0(hπ:Restriction π)(h:P.comap π≤Q.comap π):P≤Q:=by
 intro x hx
 obtain⟨a,b,he,hu⟩:=hπ.2 x
 apply(Ideal.unit_mul_mem_iff_mem _ hu).mp
 rw[mul_comm,←he]
 exact h (show π a∈P from he.symm ▸ P.mul_mem_right _ hx)
theorem Net.uuN(N:Net K σ)(hπ:Restriction π)
  (hi:∀M:Ideal A,M.IsPrime→M<P.comap π→t≤N.top M)
  (Q:Ideal B)(hq:Q.IsPrime)(hx:Ideal.span (π '' (N.V t:Set A))≤Q)
  (hy:Q≤P):P≤Q:=by
 apply hπ.ut0
 by_contra hn
 have hh:=hi _ (hq.comap π) (lt_of_le_not_ge (Ideal.comap_mono hy) hn)
 obtain⟨x,hx',hh'⟩:=N.witness hq hh
 exact hh' (hx (Ideal.subset_span ⟨_,hx',rfl⟩))
end
end baw.baA
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- AtlasPaneWeight71 -/
section
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open ahk.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:aeP μ}
section
def akY(axis:Bool)(E:ℚ):ℚ:=if axis then E else 1
structure kCp(G C:ℕ) (E:ℚ):Prop where
 pos:0<C
 aaS:0<E
 ratio:(G:ℚ)=E*C
theorem kCp.fac(hs:kCp G C E):0<baw.avW.factor C:=
 mul_pos (Nat.cast_pos.mpr hs.pos) (by norm_num)
theorem kCp.mass(hs:kCp G C E)(axis:Bool):
  akY axis E*(rqh axis G C:ℚ)=E*C^2:=by
 cases axis<;>simp[akY,rqh,hs.ratio,pow_two,mul_assoc]
theorem kCp.norm(hs:kCp G C E)(axis:Bool)(m x:ℚ):
  akY axis E*x/(E*Dual.V)*m/(baw.avW.factor C)^2*rqh axis G C =
   x*m/(Dual.V*88024^2):=by
 have hc:(0:ℚ)<C:=Nat.cast_pos.mpr hs.pos
 have:=hs.aaS
 calc
  _=akY axis E*(rqh axis G C:ℚ)*x*m/(E*Dual.V*(baw.avW.factor C)^2):=by ring
  _=_:=by rw[hs.mass,baw.avW.factor];field_simp
theorem rYF:(fzb 3 (adu fy2 aEO):ℚ)=Dual.V*88024^3:=by
 norm_num[fzb,Dual.V,Nat.factorial]
theorem uu4(hs:kCp G C E)(hp:Parent P axis):
  akY axis E*a7k P/(E*Dual.V)*(fzb 3 (adu fy2 aEO):ℚ) /
   (baw.avW.factor C)^2*rqh axis G C=deg (P.map (dIt slots Ω)) c8c:=by
 rw[hs.norm,rYF,rQi hp,Dual.V]
 ring
theorem hDI(hp:Parent P axis):0≤a7k P:=
 div_nonneg (gdM (swZ.cons hDM) hp.size.le) (by norm_num)
theorem mult_pos(he:0<E)(axis:Bool):0<akY axis E:=by
 cases axis<;>simp[akY,he]
namespace hEU
variable(p:hEU)
def uvl(E:ℚ)(P:Ideal R):=(p.hHi P+p.β*hFx P)/(4*p.β*Dual.V*E)
def uvb(E:ℚ)(P:Ideal R):=p.count P/(4*p.β*Dual.V*E^2)
def a9j(E:ℚ)(axis:Bool)(P:Ideal R):=akY axis E*p.H P
theorem hF7(he:0<E)(hp:Parent P axis):0≤p.a9j E axis P:=by
 have hI:0≤p.I P:=div_nonneg
  (gdM ((hDS hDM p.gu).cons hDM) hp.size.le) (by norm_num)
 exact mul_nonneg (mult_pos he axis).le (add_nonneg (div_nonneg (hDI hp) (by norm_num))
  (div_nonneg hI (mul_pos (by norm_num) p.β_pos).le))
theorem hFW(hp:hEX P):0≤p.hHi P:=
 div_nonneg (gdM (hDS hDM p.gu) hp.size.le) (by norm_num)
theorem uvm(he:0<E)(hp:hEX P):0≤p.uvl E P:=by
 have hn:0≤hFx P:=gdM swZ hp.size.le
 have:=p.β_pos
 have:=Dual.hHe
 exact div_nonneg (add_nonneg (p.hFW hp) (mul_nonneg p.β_pos.le hn)) (by positivity)
theorem uvc(he:0<E)(hp:Line P):0≤p.uvb E P:=by
 have:=p.β_pos
 have:=Dual.hHe
 exact div_nonneg (gdM (l:=[p.u]) (by simpa[hEW] using p.gu) hp.size.le) (by positivity)
theorem rRZ(hs:kCp G C E)(hp:Parent P axis):
  p.a9j E axis P/(E*Dual.V)*p.W/(baw.avW.factor C)^2*rqh axis G C =
   deg (p.image P) p.D:=by
 rw[a9j,hs.norm,p.rRR,p.utn hp,Dual.V]
 ring
theorem uvo(hs:kCp G C E)(hp:hEX P):
  p.uvl E P*p.W/(baw.avW.factor C)^3*(C*C*G:ℕ)=deg (p.image P) p.D:=by
 rw[uvl,p.rRR,p.utq hp,baw.avW.factor]
 push_cast
 rw[hs.ratio]
 have hc:(0:ℚ)<C:=Nat.cast_pos.mpr hs.pos
 have:=hs.aaS
 have:=p.β_pos
 have:=Dual.hHe
 field_simp
theorem mfh(hs:kCp G C E)(hp:Line P):
  p.uvb E P*p.W/(baw.avW.factor C)^4*(C*C*G^2:ℕ)=deg (p.image P) p.D:=by
 rw[uvb,p.rRR,p.uto hp,baw.avW.factor]
 push_cast
 rw[hs.ratio]
 have hc:(0:ℚ)<C:=Nat.cast_pos.mpr hs.pos
 have:=hs.aaS
 have:=p.β_pos
 have:=Dual.hHe
 field_simp
end hEU
end
section
variable{k l:ℕ}
local notation "unitC" => baw.avW.factor
/- AtlasTicks71 -/
section
def age(N:Net Ω (Fin 5))(C:ℕ)(P:Ideal R):=(N.top P:ℚ)/unitC C
def Over(N:Net Ω (Fin 5))(C:ℕ)(P:Ideal R)(d:ℕ)(t:ℚ):Prop:=
 ∀J:Ideal R,J.IsPrime→J<P→dim J=d→t≤age N C J
def lGN(N:Net Ω (Fin 5))(C:ℕ)(P:Ideal R)(z s x:ℚ):=
 age N C P≤x∧Over N C P 4 (z+s)
def hHr(N:Net Ω (Fin 5))(C:ℕ)(P:Ideal R)(k:ℕ)(z s b r:ℚ):=
 age N C P≤kCr z b k∧Over N C P 4 (z+s)∧Over N C P 3 (z+r)∧Over N C P 2 z
def Child(P:Ideal R)(k:ℕ):=(k=0∧Line P)∨(k=1∧hEX P)
theorem Child.prime(h:Child P k):P.IsPrime:=h.elim (fun hl=>hl.2.prime) (fun hs=>hs.2.prime)
theorem Child.size(h:Child P k):dim P=k+1:=by
 rcases h with ⟨rfl,hl⟩|⟨rfl,hs⟩
 · exact hl.size
 · exact hs.size
theorem Child.small(h:Child P k):k≤1:=by
 rcases h with ⟨rfl,hl⟩|⟨rfl,hs⟩<;>decide
theorem Child.asH(h:Child P k):dQI P:=h.elim (fun hl=>hl.2.asH) (fun hs=>hs.2.asH)
namespace hEU
variable(p:hEU){M:Ideal (MvPolynomial (Fin 4) (Generic 1))}
theorem direct:Restriction p.π:=restricted p.e Ω
theorem rSB(h:Child P k):independent p.e P:=
 h.elim (fun hl=>p.line hl.2) (fun hs=>p.ind hs.2.prime hs.2.dGM)
theorem shift(hm:M.IsPrime):dim (M.comap p.π)=dim M+1:=by
 have h:=uhB (tTS Ω (Fin 1)) (tTA p.e Ω)
  (fun i=>⟨p.e (.inl i),tTz p.e Ω i⟩) hm (uhz Ω (Fin 1))
 rw[Fintype.card_fin,Nat.add_comm] at h
 exact h
theorem compare(hp:P.IsPrime)(hi:independent p.e P)(hj:J.IsPrime)
  (hj':independent p.e J)(h:p.image P≤p.image J):P≤J:=by
 have he:=Ideal.comap_mono (f:=p.π) h
 rwa[p.center hp hi,p.center hj hj'] at he
theorem rY2(hp:P.IsPrime)(hi:independent p.e P)(h:M<p.image P):
  M.comap p.π<P:=by
 conv_rhs=>rw[←p.center hp hi]
 exact lt_of_le_not_ge (Ideal.comap_mono h.le) (fun he=>h.not_ge (p.direct.ut0 he))
theorem rRW(hp:P.IsPrime)(hi:independent p.e P):
  height N p.π (unitC C) (p.image P)=age N C P:=by
 rw[height,p.center hp hi];rfl
theorem uu6(hp:Parent P axis)(ht:lGN N C P z s x)
  (a:ℚ)(hm:M.IsPrime)(h:M<p.image P)(hd:dim M<4):
  usZ a z s (dim M)≤height N p.π (unitC C) M:=by
 have hl:=p.rY2 hp.prime (p.ind hp.prime hp.dGM) h
 have hh:=hHz (hm.comap p.π) hl hp.prime.ne_top
 rw[hp.size,p.shift hm] at hh
 have he:dim M=3:=by omega
 rw[he]
 exact ht.2 _ (hm.comap _) hl (by rw[p.shift hm,he])
theorem uu5(hp:Child P k)(ht:hHr N C P k z s b r)
  (a:ℚ)(hm:M.IsPrime)(h:M<p.image P)(hd:dim M<4):
  kCu a z s r (dim M)≤height N p.π (unitC C) M:=by
 have hl:=p.rY2 hp.prime (p.rSB hp) h
 have hh:=hHz (hm.comap p.π) hl hp.prime.ne_top
 rw[hp.size,p.shift hm] at hh
 have h₀:1≤dim M:=by omega
 interval_cases he:dim M
 · exact ht.2.2.2 _ (hm.comap _) hl (by rw[p.shift hm,he])
 · exact ht.2.2.1 _ (hm.comap _) hl (by rw[p.shift hm,he])
 · exact ht.2.1 _ (hm.comap _) hl (by rw[p.shift hm,he])
end hEU
end
/- AtlasPaneSites71 -/
section
namespace hEU
variable(p:hEU)
def cost(E:ℚ)(P:Ideal R)(k:ℕ):=if k=0 then p.uvb E P else p.uvl E P
def uvh(G C k:ℕ):=C*C*G^(2-k)
theorem uvg(q:bbV N G C)(hp:Parent P axis):
  ∃Q:pud N p.π (p.image P) 4 (rqh axis G C),rYO Q 1:=by
 have hi:=p.ind hp.prime hp.dGM
 apply q.parent p.direct (p.prime hp.prime hi) _ _ rfl
 · rw[p.center hp.prime hi];exact hp
 · rw[p.center hp.prime hi];exact p.dimension hp.prime hi
theorem rRU(q:bbV N G C)(hp:Child P k):
  ∃Q:pud N p.π (p.image P) 4 (uvh G C k),rYO Q 1:=by
 have hi:=p.rSB hp
 have hc:=p.center hp.prime hi
 have h:=q.two p.direct (p.prime hp.prime hi) (by rw[hc];exact hp.asH)
  (by rw[hc,hp.size];have:=hp.small;omega)
  (r:=1) (by rw[hc];exact p.dimension hp.prime hi) (n:=4) rfl
 rw[hc,hp.size,show 3-(k+1)=2-k by omega] at h
 exact h
theorem uu2(hs:0<E)(hp:Child P k):0≤p.cost E P k:=by
 rcases hp with ⟨rfl,h⟩|⟨rfl,h⟩
 · exact p.uvc hs h
 · exact p.uvm hs h
theorem rRY(hs:kCp G C E)(hp:Child P k):
  p.cost E P k*p.W/(unitC C)^(4-k)*uvh G C k=deg (p.image P) p.D:=by
 rcases hp with ⟨rfl,h⟩|⟨rfl,h⟩
 · exact p.mfh hs h
 · rw[uvh,show 2-1=1 by decide,pow_one]
   exact p.uvo hs h
theorem uvi(q:bbV N G C)(hs:kCp G C E)(hp:Parent P axis)
  (ht:lGN N C P z s x)(a:ℚ):
  boa N p.π p.D (unitC C) p.W 4 (p.image P) x (p.a9j E axis P/(E*Dual.V)) 2
   (usZ a z s):=by
 have hi:=p.ind hp.prime hp.dGM
 obtain⟨Q,hQ⟩:=p.uvg q hp
 exact⟨Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size),
  div_nonneg (p.hF7 hs.aaS hp) (mul_pos hs.aaS Dual.hHe).le,
  ⟨_,⟨Q⟩,(p.rRZ hs hp).le⟩,
  (p.rRW hp.prime hi).le.trans ht.1,fun _=>p.uu6 hp ht a⟩
theorem kCL(q:bbV N G C)(hs:kCp G C E)(hp:Child P k)
  (ht:hHr N C P k z s b r)(a:ℚ):
  boa N p.π p.D (unitC C) p.W 4 (p.image P) (kCr z b k) (p.cost E P k) k
   (kCu a z s r):=by
 have hi:=p.rSB hp
 obtain⟨Q,hQ⟩:=p.rRU q hp
 exact⟨Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size),p.uu2 hs.aaS hp,
  ⟨_,⟨Q⟩,(p.rRY hs hp).le⟩,
  (p.rRW hp.prime hi).le.trans ht.1,fun _=>p.uu5 hp ht a⟩
theorem rRX(q:bbV N G C)(hp:Parent P axis)(hj:Child J k)(h:P≤J)
  {Q:pud N p.π (p.image J) 4 l}(hq:rYO Q 1):
  (rqh axis G C:ℚ)≤Q.T.mass 2 (p.image P):=by
 have hi:=p.ind hp.prime hp.dGM
 have hc:=p.center hp.prime hi
 have hd:=Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size)
 change dim (p.image P)=2 at hd
 have hr:=hq (p.image P) (p.prime hp.prime hi) (Ideal.map_mono h)
  (by rw[hc,hd,hp.size]) (by omega)
 rw[hc,hd] at hr
 exact hr _ (q.floor hp)
end hEU
end
end
end ahk.Geo
end
end
noncomputable section
namespace baw.baA
open Finset MvPolynomial abk.Geometry
open scoped Classical
variable{σ K L τ F:Type} [Field K][Field L][Algebra K L][Field F][Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable{w:σ→ℕ}{s t:ℕ}
variable{f g:MvPolynomial σ K}{x y:MvPolynomial τ F}
variable{I:Ideal (MvPolynomial σ K)}{J:Ideal (MvPolynomial τ F)}
variable{δ:MvPolynomial σ K →ₐ[K] L}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{ρ:MvPolynomial σ K →+* MvPolynomial σ L}
variable[Fintype σ]{N:Net K σ}
variable{n b r:ℕ}
variable{c p:ℕ}{u:Finset σ}
variable[Fintype τ][Infinite F]{κ:Type} [Fintype κ]
/- AtlasFactors71 -/
section
variable(E:(Fin 3 ⊕ κ) ≃ τ){D:Submodule F (MvPolynomial τ F)}
theorem uvn(N:Net K σ)(I:Ideal A)(hu:IsUnit f):van N I f=0:=by
 by_cases hp:I.IsPrime
 · exact Nat.eq_zero_of_not_pos fun hh=>
    hp.ne_top (Ideal.eq_top_of_isUnit_mem _ ((bcj N hp hu.ne_zero).mp hh) hu)
 simp[van,hp]
theorem kCE(N:Net K σ)(hp:Restriction π)(hD:amg D)
  (hd:dim (⊥ : Ideal B)≤n+1)(hf:f≠0):
  ∃(k:ℕ) (q:ℕ→ A),(∀i<k,Prime (q i)∧q i∣f) ∧
   (∑i∈range k,agx E D n (π (q i)))≤agx E D n (π f) ∧
   ∀I,(∑i∈range k,van N I (q i))=van N I f:=by
 induction f using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>exact(hf rfl).elim
 | h₂ a ha=>
  exact⟨0,fun _=>1,by simp,by rw[sum_range_zero];exact rqn E hD hd _,
   fun I=>by rw[sum_range_zero,uvn _ _ ha]⟩
 | h₃ a p ha hpr ih=>
  obtain⟨k,q,hq,hm,hv⟩:=ih ha
  let g:=Function.update q k p
  have he:g k=p:=Function.update_self _ _ _
  have hl {i:ℕ} (hi:i<k):g i=q i:=Function.update_of_ne hi.ne _ _
  refine⟨k+1,g,?_,?_,?_⟩
  · intro i hi
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | hu
    · rw[he];exact⟨hpr,dvd_mul_right _ _⟩
    rw[hl hu]
    exact⟨(hq i hu).1,(hq i hu).2.trans (dvd_mul_left _ _)⟩
  · rw[sum_range_succ,he,map_mul,add_comm]
    refine(add_le_add le_rfl (le_trans (le_of_eq ?_) hm)).trans
     (aE5 E D hD hd ((map_ne_zero_iff π hp.1).mpr hpr.ne_zero)
      ((map_ne_zero_iff π hp.1).mpr ha))
    exact sum_congr rfl fun i hi=>by rw[hl (mem_range.mp hi)]
  intro I
  rw[sum_range_succ,he,bci _ _ hpr.ne_zero ha,add_comm,←hv I]
  congr 1
  exact sum_congr rfl fun i hi=>by rw[hl (mem_range.mp hi)]
theorem kCJ(hD:amg D)(hd:dim (⊥ : Ideal B)≤n+1)(hx:x≠0)(hy:y∣x):
  agx E D n y≤agx E D n x:=
 hJu (hEW.replicate hD n) (by simpa using hd) (fyP E _)
  (fyP E _) (ug5 E hy hx)
theorem Restriction.clear(hp:Restriction π)(hx:x≠0):
  ∃(f:A) (y:B),f≠0∧π f=x*y∧π f∣x:=by
 obtain⟨f,g,he,hg⟩:=hp.2 x
 refine⟨f,π g,?_,he,?_⟩
 · exact(map_ne_zero_iff π hp.1).mp (by rw[he];exact mul_ne_zero hx hg.ne_zero)
 rw[he]
 exact(mul_dvd_mul_left x (hg.dvd:π g∣1)).trans (by rw[mul_one])
end
section
variable{E:(Fin 3 ⊕ κ) ≃ τ}{D:Submodule F (MvPolynomial τ F)}
variable{ι:Type}{U:Finset ι}{J':ι→Ideal (MvPolynomial τ F)}
variable {m : ι → ℕ} {W «Z» count : ι → ℚ} {C : ℕ} {P : ahk.aeH}
variable{d:ℕ→ℕ}{R v:ℚ}{lim:κ→ℕ}
/- AtlasLayer71 -/
section
def orders(N:Net K σ)(π:A →ₐ[K] B)(J':ι→Ideal B)(C:ℕ)(f:A)(i:ι):=
 (van N ((J' i).comap π) f:ℚ)/C
def rate(E:(Fin 3 ⊕ κ) ≃ τ)(D:Submodule F B)(n:ℕ)(D₀:ℕ)(x:B):=
 normalized (agx E D (n+1) x) D₀
theorem fyv.gbX
  (p:fyv E lim (fyZ F π (N.V t)) (n+2) R d)
  (hd:P.dim=n+2)(h:0<R):ahk.Profile P.dim R (ratio d 1) (ratio d 2):=by
 rw[hd]
 have he:=P.good
 unfold ahk.rpB at he
 rcases he with he|he
 · have hn:n=1:=by omega
   subst n
   exact p.three.gbX h
 · have hn:n=2:=by omega
   subst n
   exact p.four.gbX h
structure kCq(N:Net K σ) (π:A →ₐ[K] B) (J':ι→Ideal B)
  (U:Finset ι)(P:ahk.aeH)(n C:ℕ)(D:Submodule F B)(D₀:ℕ)
  (W:ι→ℚ)(m:ι→ℕ) where
 direct:Restriction π
 positive:0<C
 size:P.dim=n+2
 fAl:∀i,pud N π (J' i) (n+2) (m i)
 dim_eq:∀i∈U,dim (J' i)=n
 distinct:Set.InjOn J' U
 nonneg:∀i∈U,0≤W i
 weight:∀i∈U,charge P.E P.V D₀ C (W i)*m i≤deg (J' i) D
theorem uva(p:fyv E lim (fyZ F π (N.V t)) (n+2) R d)
  (hh:kCq N π J' U P n C (fy4 E F lim) (d 0) W m)
  (hr:0<R)(ht:t≤N.T)(hv:v≤t/((C:ℚ)*88024))
  (hz : ∀ i ∈ U, (N.top ((J' i).comap π):ℚ)/((C:ℚ)*88024) ≤ «Z» i)
  (hf:∀f:A,Prime f→(∀x∈enlarge (fyZ F π (N.V t)),π f∣x) →
   P.kCi U W count (orders N π J' C f) (rate E (fy4 E F lim) n (d 0) (π f))):
  P.kCn ℕ U W «Z» count R v := by
 let D:=fy4 E F lim
 have hD:amg D:=p.d3a.good
 have hd:=p.d3a.dim_le
 have h₀:(0:ℚ)<d 0:=Nat.cast_pos.mpr (p.d3a.positive 0 (by omega))
 have hc:(0:ℚ)<C:=Nat.cast_pos.mpr hh.positive
 have hg:0<P.E:=lt_trans zero_lt_one P.agl
 have hV:=P.volume
 have hi:kCm D n:=p.second
 obtain⟨x,hx,hdiv,hprice,S,hS,hfee⟩:=separated E (m:=14448) (D:=88024) (by decide)
  p.d3a p.pos p.sub hi
 obtain⟨g,y,hg',he,hy⟩:=hh.direct.clear hx
 obtain⟨k,q,hq,hm,ho⟩:=kCE E N hh.direct hD hd hg'
 refine⟨ratio d 1,ratio d 2,p.gbX hh.size hr,range k,fun _=>1/88024,
  fun i=>rate E D n (d 0) (π (q i)),fun i=>orders N π J' C (q i),?_,?_,?_⟩
 · intro i h
   obtain⟨hq₁,hq₂⟩:=hq i (mem_range.mp h)
   exact⟨by norm_num,hf _ hq₁ (fun a ha=>(map_dvd π hq₂).trans (hy.trans (hdiv a ha)))⟩
 · have h:=hm.trans (kCJ E hD hd hx hy)
   exact kCK (q:=fun i=>agx E D (n+1) (π (q i))) h₀
    ((add_le_add h le_rfl).trans hprice)
 · have h:=kCF hD hh.dim_eq hh.distinct hh.fAl
    (fun i h=>kCs hg hV h₀ hc (hh.nonneg i h)) hh.weight hS ht hg' he
   exact kCN hg hV h₀ hc hh.nonneg
    (fun i h=>kCy hc (ho ((J' i).comap π)) hv (hz i h))
    (fun _ _=>le_max_left _ _) h hfee
end
/- AtlasMoving71 -/
section
def rpH(N:Net K σ)(π:A →ₐ[K] B)(J:Ideal B)(C:ℕ):=
 ∃g∈J.comap π, ∃j,N.w j=C∧pderiv j g∉J.comap π
theorem kCq.agu(p:ℕ)[IsAlgClosed K][Fact p.Prime][CharP K p]
  (h:kCq N π J' U P n C D (d 0) W m)
  (q:aCN D (enlarge (fyZ F π (N.V t))) ⊥ (n+2) d)(hi:kCm D n)
  (hd:Fintype.card σ=n+2+r)
  (hc:∀i∈U,dim ((J' i).comap π)=n+r)
  {j:σ}(hf:f≠0)(hf':pderiv j f≠0)(hw:N.w j=C)
  (hy:NZ (Ideal.span {π f}) (π (pderiv j f)))
  (hx:π (pderiv j f)∈aDf E (π f))
  (hz:P.Y≤rate E D n (d 0) (π f))
  (hl:∀i∈U,orders N π J' C f i≤rate E D n (d 0) (π f)/P.Y ∨
   (rpH N π (J' i) C∧(m i:ℚ)=P.E*C*C)):
  P.kCi U W count (orders N π J' C f) (rate E D n (d 0) (π f)):=by
 let B₀:=aDf E (π f)
 have hB:amg B₀:=fyP E _
 obtain⟨S,hS,hs⟩:=bnP q.good hB q.dim_le
  ((map_ne_zero_iff π h.direct.1).mpr hf) hy (rpZ E _) hx
 have hm:=hi _ hB
 have hv:=q.fyK.2
 rw[deg,q.fyK.1] at hv
 rw[hv] at hm
 have hD:(0:ℚ)<d 0:=Nat.cast_pos.mpr (q.positive _ (Nat.zero_le _))
 have h₁:(d 0:ℚ)*(∑i∈U,agW S (J' i)*deg (J' i) D) ≤
   agx E D (n+1) (π f)^2:=
  (mul_le_mul_of_nonneg_left ((rpR q.good h.distinct).trans hs) hD.le).trans hm
 refine Or.inr (Or.inl ⟨_,uts
  (cost:=fun i=>van N ((J' i).comap π) f)
  (b:=fun i=>m i) (a:=fun i=>agW S (J' i)) (val:=fun i=>deg (J' i) D)
  (lt_trans zero_lt_one P.agl) P.volume hD (Nat.cast_pos.mpr h.positive)
  h.weight (fun i _=>rpS _ _) h₁ hz ?_ ?_⟩)
 · intro i hq
   have ht:=(h.fAl i).pair h.direct (h.dim_eq _ hq) q.dim_le hS hf hf' hy
   rw[hw] at ht
   exact dOR ht
 · intro i hq
   rcases hl i hq with ha|⟨⟨g,hg,k,hk,hk'⟩,he⟩
   · exact Or.inl ha
   right
   have hh:=rqa (N:=N) (r:=r) p h.direct (h.fAl i).prime
    (h.dim_eq i hq) q.dim_le hS hf hf' hy hg hk' (hk.trans hw.symm)
    (by rw[hc i hq,hd];omega) (by rw[hc i hq,h.dim_eq i hq])
   rw[hw] at hh
   rw[he]
   have hE:=P.agl
   refine(mul_le_mul_of_nonneg_left hh (mul_nonneg (zero_le_one.trans hE.le) (Nat.cast_nonneg _))).trans_eq ?_
   ring
end
end
end baw.baA
end
end
/- AtlasRateJet71 -/
section
noncomputable section
namespace baw.baA
open MvPolynomial Finset abk.Geometry
open scoped Classical
variable{σ τ ι κ ν K:Type} [Field K][Fintype σ][Fintype τ][Fintype κ][Fintype ν][Fintype ι]
variable{E:(Fin 3 ⊕ ι) ≃ σ}{F:(Fin 3 ⊕ κ) ≃ τ}{e:(τ ⊕ ν) ≃ σ}
variable{j:(κ ⊕ ν) ≃ ι}{A:ι→ℕ}{D w:ℕ}
variable{f:MvPolynomial σ K}
def owe(E:(Fin 3 ⊕ ι) ≃ σ)(f:MvPolynomial σ K):=
 ou2 (wt (fsQ E) f) (wt (fsP E) f)
theorem Aligned.fyY(h:Aligned E F e j)(f:MvPolynomial σ K):
  wt (fsQ F) (dIt e K f)=wt (fsQ E) f:=by
 rw[uoY]
 simp only[fsQ,unm,h.jet]
 rfl
theorem Aligned.fyW(h:Aligned E F e j)(f:MvPolynomial σ K):
  wt (fsP F) (dIt e K f)=wt (fsP E) f:=by
 rw[uoY]
 simp only[fsP,unm,h.jet]
 rfl
theorem Aligned.fy9(h:Aligned E F e j)(f:MvPolynomial σ K)(i:κ):
  wt (fsT F i) (dIt e K f)=wt (fsT E (j (.inl i))) f:=by
 rw[uoY]
 simp only[fsT,unm,h.seed]
 rfl
def uu7(F:(Fin 3 ⊕ κ) ≃ τ)(e:(τ ⊕ ν) ≃ σ)(B:κ→ℕ)
  (f:MvPolynomial σ K):=
 rate F (fy4 F (Param K ν) B) (Fintype.card τ-2)
  (fzb (Fintype.card τ) B) (dIt e K f)
variable[Infinite K]
theorem Aligned.uu8{F:(Fin 3 ⊕ Fin 0) ≃ τ}{j:(Fin 0 ⊕ ν) ≃ ι}
  (h:Aligned E F e j)(B:Fin 0→ℕ)(hf:f≠0):
  uu7 F e B f= owe E f/pwN:=by
 letI:Infinite (Param K ν):=Infinite.of_injective (algebraMap K (Param K ν))
  (algebraMap K _).injective
 have ht:Fintype.card τ=3:=by rw[←Fintype.card_congr F];simp
 rw[uu7,rate,ht,show 3-2+1=2 by decide,
  fzh B ((map_ne_zero_iff _ (fyV e K)).mpr hf),h.fyY,h.fyW]
 rfl
theorem Aligned.uve{F:(Fin 3 ⊕ Fin 1) ≃ τ}{j:(Fin 1 ⊕ ν) ≃ ι}
  (h:Aligned E F e j)(B:Fin 1→ℕ)(hf:f≠0):
  uu7 F e B f=3/4*(owe E f/pwN) +
   (wt (fsT E (j (.inl 0))) f:ℚ)*88024/(4*((B 0:ℚ)+1)):=by
 letI:Infinite (Param K ν):=Infinite.of_injective (algebraMap K (Param K ν))
  (algebraMap K _).injective
 have ht:Fintype.card τ=4:=by rw[←Fintype.card_congr F];simp
 rw[uu7,rate,ht,show 4-2+1=3 by decide,
  fzi B ((map_ne_zero_iff _ (fyV e K)).mpr hf),h.fyY,h.fyW,h.fy9]
 rfl
end baw.baA
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open ahk.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:aeP μ}
variable{k l:ℕ}
local notation "unitC" => baw.avW.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
/- AtlasSmallFactor71 -/
section
theorem uvp{u:(Fin 5 →₀ ℕ)→ℕ}(hu:∀a b,u (a+b)=u a+u b)
  (hd:F∣H)(hn:H≠0):wt u F≤wt u H:=by
 obtain⟨g,rfl⟩:=hd
 unfold wt
 rw[bcA u hu (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
 exact Nat.le_add_right _ _
theorem bb1{m w:ℕ}{A₀:Fin 2→ℕ}
  (hd:F∣H)(hn:H≠0)(hb:H∈ba8 slots Ω m w A₀):
  F∈ba8 slots Ω m w A₀:=by
 rw[ba9 slots] at hb ⊢
 exact⟨(uvp (bcs slots) hd hn).trans hb.1,
  (uvp (bcr slots) hd hn).trans hb.2.1,
  fun i=>(uvp (fy8 slots i) hd hn).trans (hb.2.2 i)⟩
def baF(F:R):=F∈ba8 slots Ω 88021 28892 aEO
theorem bcc(h:baF F)(i:Fin 5):degreeOf i F<bb9:=by
 obtain⟨hx,_,hs⟩:=(ba9 slots).mp h
 have h₁:=hs 0
 have h₂:=hs 1
 rw[fy9] at h₁ h₂
 change degreeOf 3 F≤3611999 at h₁
 change degreeOf 4 F≤277199 at h₂
 apply Nat.lt_of_le_of_lt _ (show 3611999<bb9 by decide)
 apply MvPolynomial.degreeOf_le_iff.mpr
 intro d hd
 have he:=(Finset.le_sup (f:=fsQ slots) hd).trans hx
 change d 0+d 1+d 2≤88021 at he
 have hv:=MvPolynomial.degreeOf_le_iff.mp h₁ d hd
 have hw:=MvPolynomial.degreeOf_le_iff.mp h₂ d hd
 fin_cases i
 · change d 0≤_;omega
 · change d 1≤_;omega
 · change d 2≤_;omega
 · exact hv
 · exact hw.trans (by decide)
theorem rqx(h:baF F)(hi:degreeOf i₀ F≠0):pderiv i₀ F≠0:=by
 apply MvPolynomial.pderiv_ne_zero_of_natCast_ne_zero
 rw[Ne,CharP.cast_eq_zero_iff Ω bb9]
 exact fun hd=>(bcc h i₀).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hi) hd)
theorem bb2(h:baF F)(hp:Prime F):∃i,pderiv i F≠0:=by
 by_contra! hh
 have hzero:F.vars= ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact rqx h (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi) (hh i)
 have he:=MvPolynomial.vars_eq_empty_iff_eq_C.mp hzero
 have hn:F.coeff 0≠0:=fun h=>hp.ne_zero (by rw[he,h,map_zero])
 apply hp.not_unit
 rw[he]
 exact(isUnit_iff_ne_zero.mpr hn).map MvPolynomial.C
def Fixed(F:R):=degreeOf 3 F=0∧degreeOf 4 F=0
theorem Fixed.deriv(h:Fixed F)(i:Fin 5):Fixed (pderiv i F):=
 ⟨Nat.eq_zero_of_le_zero ((bb0 3 i F).trans h.1.le),
  Nat.eq_zero_of_le_zero ((bb0 4 i F).trans h.2.le)⟩
theorem rqf(q:bbV N G C)(h:baF F)(hn:¬ Fixed F):
  ∃i,pderiv i F≠0∧N.w i=C:=by
 by_cases h₃:degreeOf 3 F=0
 · exact⟨4,rqx h (fun h₄=>hn ⟨h₃,h₄⟩),q.second⟩
 exact⟨3,rqx h h₃,q.first⟩
end
/- AtlasFixed71 -/
section
local notation "BaseJet" => MvPolynomial (Fin 3) Ω
local notation "embed" => (rename (rqG slots) : MvPolynomial (Fin 3) Ω →ₐ[Ω] R)
theorem nsx:Function.Injective (rqG slots):=
 fun _ _ he=>Sum.inl.inj (slots.injective he)
theorem Fixed.pxk(h:Fixed F):∃f:BaseJet,embed f=F:=by
 apply MvPolynomial.exists_rename_eq_of_vars_subset_range _ _ nsx
 intro i hi
 have hh:=MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi
 fin_cases i
 · exact⟨0,rfl⟩
 · exact⟨1,rfl⟩
 · exact⟨2,rfl⟩
 · exact(hh h.1).elim
 · exact(hh h.2).elim
theorem nkx(f:BaseJet):Fixed (embed f):=by
 have he (i:Fin 5) (hi:∀j,rqG slots j≠i):degreeOf i (embed f)=0:=by
  by_contra hn
  obtain⟨j,_,h⟩:=MvPolynomial.mem_vars_rename _ _
   (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hn)
  exact hi j h
 exact⟨he 3 (by intro j;fin_cases j<;>decide),he 4 (by intro j;fin_cases j<;>decide)⟩
theorem uu9(hp:Parent P true):psN P= ⊥ := by
 have hd:dim (psN P)=3:=hp.jets
 exact(hJX (show(⊥ : Ideal BaseJet).IsPrime from inferInstance)
  (hp.prime.comap embed).ne_top bot_le (by rw[pwB,Fintype.card_fin];exact hd.ge)).symm
theorem Fixed.linked(hf:Fixed F)(h₀:F≠0)(hp:Parent P axis)
  (hm:F∈P):axis=false:=by
 cases axis
 · rfl
 obtain⟨f,rfl⟩:=hf.pxk
 have he:f∈psN P:=hm
 rw[uu9 hp,Ideal.mem_bot] at he
 exact False.elim (h₀ (by rw[he,map_zero]))
theorem Fixed.dvd(hf:Fixed F)(hF:Prime F)(hp:Parent P axis)
  (hm:F∈P)(h:Fixed H)(hh:H∈P):F∣H:=by
 obtain rfl:=hf.linked hF.ne_zero hp hm
 have hd:dim (psN P)=2:=hp.jets
 obtain⟨g,hg,he⟩:=sjW hp.prime nsx
  (show dim (psN P)+1=Fintype.card (Fin 3) by rw[hd,Fintype.card_fin])
 have hx (y:R) (hy:Fixed y) (hi:y∈P):embed g∣y:=by
  obtain⟨f,rfl⟩:=hy.pxk
  have hf':f∈P.comap embed:=hi
  rw[he,Ideal.mem_span_singleton] at hf'
  exact map_dvd embed hf'
 exact((hF.irreducible.dvd_iff.mp (hx F hf hm)).resolve_left hg.not_isUnit).dvd.trans (hx H h hh)
theorem Fixed.bound(q:bbV N G C)(hf:Fixed F)(hF:Prime F)
  (hs:baF F)(hp:Parent P axis):van N P F≤G:=by
 by_contra! ht
 have hm:=(bcj N hp.prime hF.ne_zero).mp ((Nat.zero_le _).trans_lt ht)
 obtain⟨i,hi⟩:=bb2 hs hF
 have hd:=(bcj N hp.prime hi).mp
  ((Nat.sub_pos_of_lt ((q.high i).trans_lt ht)).trans_le (rqB N hp.prime hF.ne_zero hi))
 have hu:=hf.dvd hF hp hm (hf.deriv i) hd
 exact(kfc hi).not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hu hi)
end
section
open MvPolynomial (support_rename_of_injective)
variable{f:MvPolynomial (Fin 3) Ω}
variable{u v:Submodule Ω (MvPolynomial (Fin 3) Ω)}
/- AtlasFixedJet71 -/
section
abbrev lI2:=MvPolynomial (Fin 3) Ω
abbrev pxe:lI2 →ₐ[Ω] R:=rename (rqG slots)
abbrev suI:=carry pxe
structure m7k(P:Ideal R) (f:lI2) (b a:ℕ):Prop where
 prime:Prime (pxe f)
 equation:psN P=Ideal.span {f}
 first:∀u v,amg u→amg v →
  mixed P [suI u,suI v,S]=b*mixed (psN P) [u,v]
 second:∀u v,amg u→amg v →
  mixed P [suI u,suI v,T]=a*mixed (psN P) [u,v]
theorem m7k.mem{m n:ℕ}(q:m7k P f m n):pxe f∈P:=by
 change f∈psN P
 rw[q.equation];exact Ideal.mem_span_singleton_self _
theorem m7k.test{m n:ℕ}(q:m7k P f m n)(hp:Parent P false)
  (h:Fixed F):F∈P↔pxe f∣F:=by
 exact⟨(nkx f).dvd q.prime hp q.mem h,fun hd=>P.mem_of_dvd hd q.mem⟩
theorem uvd(hp:P.IsPrime)(hd:dim P=3)(hi:dim (psN P)=2)
  (hU:amg U):∃b:ℕ, ∀u v,amg u→amg v →
  mixed P [suI u,suI v,U]=b*mixed (psN P) [u,v]:=by
 obtain⟨b,hb⟩:=utu hp pxe (by change dim P≤dim (psN P)+1;rw[hd,hi]) hU
 refine⟨b,fun u v hu hv=> ?_⟩
 have hl:hEW [u,v]:=
  ((show hEW [] by simp[hEW]).cons hv).cons hu
 have hx:=hb _ hl (show dim (psN P)≤2 from hi.le)
 have h₁:amg (suI u):=rOX pxe hu
 have h₂:amg (suI v):=rOX pxe hv
 rw[ptn (I:=P) ((hDS h₂ hU).cons h₁) hd.le
  (((List.Perm.swap U (suI v) []).cons (suI u)).trans
   (List.Perm.swap U (suI u) [suI v]))]
 exact hx
theorem m7s(hp:Parent P false):∃f b a,m7k P f b a:=by
 have hd:dim (psN P)=2:=hp.jets
 obtain⟨f,hf,he⟩:=sjW hp.prime nsx
  (show dim (psN P)+1=Fintype.card (Fin 3) by rw[hd,Fintype.card_fin])
 obtain⟨b,hb⟩:=uvd hp.prime hp.size hd geD
 obtain⟨a,ha⟩:=uvd hp.prime hp.size hd hGD
 exact⟨f,b,a,hf,he,hb,ha⟩
end
/- AtlasJetCarry71 -/
section
abbrev aoc:Submodule Ω lI2:=fy4 fzd Ω (adu fy2 aEO)
theorem ggV(f:lI2):wt (fsQ slots) (pxe f)=wt (fsQ fzd) f:=by
 rw[pxe,wt,support_rename_of_injective nsx,Finset.sup_image]
 apply Finset.sup_congr rfl
 intro a ha
 simp only[fsQ,Function.comp_apply,Finsupp.mapDomain_apply_of_injective nsx]
 rfl
theorem sjE(f:lI2):wt (fsP slots) (pxe f)=wt (fsP fzd) f:=by
 rw[pxe,wt,support_rename_of_injective nsx,Finset.sup_image]
 apply Finset.sup_congr rfl
 intro a ha
 simp only[fsP,Function.comp_apply,Finsupp.mapDomain_apply_of_injective nsx]
 rfl
theorem rTz(f:lI2)(m w:ℕ):
  pxe f∈ba8 slots Ω m w ![0,0]↔
  f∈ba8 fzd Ω m w (fun _=>0):=by
 rw[ba9 slots,ba9 fzd,ggV,sjE]
 have hx:∀i:Fin 2,wt (fsT slots i) (pxe f)≤ ![0,0] i:=by
  intro i
  rw[fy9]
  fin_cases i
  · exact(nkx f).1.le
  · exact(nkx f).2.le
 simp[hx]
theorem uvq(h:F∈ba8 slots Ω i j ![0,0]):Fixed F:=by
 have hs:=((ba9 slots).mp h).2.2
 have h₃:=hs 0
 have h₄:=hs 1
 rw[fy9] at h₃ h₄
 exact⟨Nat.eq_zero_of_le_zero h₃,Nat.eq_zero_of_le_zero h₄⟩
theorem uu1(m w:ℕ):suI (ba8 fzd Ω m w (fun _=>0)) =
  ba8 slots Ω m w ![0,0]:=by
 ext F
 constructor
 · rintro ⟨f,hf,rfl⟩
   exact(rTz f m w).mpr hf
 intro hF
 obtain⟨f,rfl⟩:=(uvq hF).pxk
 exact⟨f,(rTz f m w).mp hF,rfl⟩
theorem rPf : suI aoc = «Y» := by
 rw [«Y»,← uu1]
 congr 1
 unfold aoc fy4
 congr 1
 funext i
 exact Fin.elim0 i
end
/- AtlasFixedArea71 -/
section
variable{m:ℕ}
theorem rPg:amg aoc:=hFj ..
theorem sjU(hf:f≠0):
  mixed (Ideal.span {f}) [aoc,aoc]=88024^2*owe slots (pxe f):=by
 have hs:dWq aoc (aDf fzd f) f:=
  fyD fzd (D:=88024) (m:=14448) (by decide) _ hf
 have he:agx fzd aoc 2 f=mixed (Ideal.span {f}) [aoc,aoc]:=by
  unfold agx mixed
  rw[hs.symbol (n:=2) (pwH fzd Ω (adu fy2 aEO)) rPg (fyP ..) (by rw[pwB];decide)]
  rfl
 rw[←he,owe,ggV,sjE]
 have hu:=fzh (E:=fzd) (adu fy2 aEO) hf
 rw[baA.normalized,rYF,Dual.V,pwN] at hu
 unfold aoc
 linarith only[hu]
theorem m7k.uu3(q:m7k P f m n):
  hDJ P=(m:ℚ)*owe slots (pxe f):=by
 have hf:f≠0:=fun h=>q.prime.ne_zero (by rw[h,map_zero])
 have h:=q.first _ _ rPg rPg
 rw[rPf,q.equation,sjU hf] at h
 rw[hDJ,h]
 ring
theorem m7k.ssY(q:m7k P f m n):
  ggq P=(n:ℚ)*owe slots (pxe f):=by
 have hf:f≠0:=fun h=>q.prime.ne_zero (by rw[h,map_zero])
 have h:=q.second _ _ rPg rPg
 rw[rPf,q.equation,sjU hf] at h
 rw[ggq,h]
 ring
end
end
end ahk.Geo
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.Flow
open baw baw.baA abk.Geometry ahk.Height MvPolynomial
/- IrisGeoDirectFixed -/
section
variable{C Z₀ J:Ideal R}{F:R}{d:ℕ}
local notation "v" => MvPolynomial.X
abbrev rQ7:=MvPolynomial (Fin 2) Ω
abbrev st3:rQ7 →ₐ[Ω] R:=rename svR
theorem pair_inj:Function.Injective svR:=by intro i j;fin_cases i<;>fin_cases j<;>decide
theorem svV(f:rQ7)(i:Fin 5)(hi:2≤ i):
  degreeOf i (st3 f)=0:=by
 by_contra h
 obtain⟨j,_,he⟩:=mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
 subst i
 fin_cases j<;>revert hi<;>decide
theorem ggF(q:baC Z₀ F d)(hb:1≤bbg F):gc9 Z₀:=by
 apply bot_unique
 intro f hf
 rw[Ideal.mem_bot]
 by_contra hn
 have h₁:=(q.test (st3 f) (svV f 2 le_rfl)).mp hf
 have h₂:=syc 4 h₁ ((map_ne_zero_iff _ (rename_injective _ pair_inj)).mpr hn)
 rw[svV f 4 (by decide)] at h₂
 exact(not_le_of_gt hb) h₂
theorem stQ(hp:C.IsPrime)(he:geN∈C)(hs:¬ gdy C 3):
  dim (psN C)=dim C:=by
 obtain⟨c,hc⟩:=not_forall_not.mp hs
 obtain⟨d,hd⟩:=not_forall_not.mp (umo he hs)
 let e:R →ₐ[Ω] lI2:=aeval ![v 0,v 1,v 2,MvPolynomial.C c,MvPolynomial.C d]
 let f:=bb3 C
 have hf (g:R):g∈C↔f g=0:=by
  rw[←RingHom.mem_ker]
  exact Iff.of_eq (congrArg (fun I=>g∈I) (bb6 C).symm)
 have hh:(f.comp pxe).comp e=f:=by
  ext i
  unfold e
  rw[AlgHom.comp_apply,AlgHom.comp_apply,aeval_X]
  fin_cases i
  · exact congrArg f (rename_X _ _)
  · exact congrArg f (rename_X _ _)
  · exact congrArg f (rename_X _ _)
  · rw[hf,map_sub,sub_eq_zero] at hc
    exact(congrArg f (rename_C _ _)).trans hc.symm
  rw[hf,map_sub,sub_eq_zero] at hd
  exact(congrArg f (rename_C _ _)).trans hd.symm
 have heq:(psN C).comap e=C:=by
  ext g
  change pxe (e g)∈C↔_
  rw[hf,hf]
  exact iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun hh g))
 have hv:=ie7 e (hp.comap pxe)
 rw[show(C.comap pxe).comap e=C from heq] at hv
 exact(ie7 pxe hp).antisymm hv
theorem uvf(h:psN J=psN C):J.comap st3=C.comap st3:=by
 let e:=rename (![0,1]:Fin 2→Fin 3) (R:=Ω)
 have he:pxe.comp e=st3:=by
  ext i
  unfold e
  rw[AlgHom.comp_apply,rename_X,pxe,rename_X,st3,rename_X]
  fin_cases i<;>rfl
 rw[←he]
 exact congrArg (fun I:Ideal lI2=>I.comap e) h
theorem uvj(h:Parent Z₀ false)(h₀:gc9 Z₀)(hp:C.IsPrime)(hl:Z₀≤C)
  (hs:¬ gc9 C):dim (psN C)≤1:=by
 have ht:psN Z₀<psN C:=by
  refine lt_of_le_of_ne (fun _ hx=>hl hx) ?_
  intro he
  exact hs ((uvf he).symm.trans h₀)
 have he:=hHz (h.prime.comap pxe) ht (hp.comap pxe).ne_top
 change dim (psN C)<dim (psN Z₀) at he
 have hd:dim (psN Z₀)=2:=h.jets
 omega
theorem uvk(h:Parent Z₀ false)(h₀:gc9 Z₀)(hp:C.IsPrime)(hl:Z₀≤C)
  (hs:¬ gc9 C)(hv:J.IsPrime)(hd:dim J=1)(hj:C≤J)
  (he:geN∈J)(hs':¬ gdy J 3):
  C.comap st3=J.comap st3:=by
 apply uvf
 refine hJX (hp.comap pxe) (hv.comap pxe).ne_top (fun _ hx=>hj hx) ?_
 rw[show dim (psN J)=1 from (stQ hv he hs').trans hd]
 exact uvj h h₀ hp hl hs
end
/- IrisGeoStaticPlane -/
section
variable{J:Ideal R}{i:Fin 2}
local notation "v" => MvPolynomial.X
local notation "B₁" => frame 1 1
theorem dUY(f:rQ7):bbh (st3 f)=f.totalDegree:=by
 rw[bbh,st3,wt,support_rename_of_injective pair_inj,Finset.sup_image,totalDegree]
 apply Finset.sup_congr rfl
 intro m hm
 have hh:Finsupp.mapDomain svR m 2=0:=by
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mp (svV f 2 le_rfl).le
  rw[st3,support_rename_of_injective pair_inj]
  exact Finset.mem_image_of_mem _ hm
 change Finsupp.mapDomain svR m (svR 0)+Finsupp.mapDomain svR m (svR 1)+
  Finsupp.mapDomain svR m 2=m.degree
 rw[Finsupp.mapDomain_apply_of_injective pair_inj,Finsupp.mapDomain_apply_of_injective pair_inj,
   hh,Finsupp.degree_eq_sum,Fin.sum_univ_two,add_zero]
theorem rXI:carry st3 (standard (Fin 2) Ω)≤B₁:=by
 rintro _ ⟨f,hf,rfl⟩
 change st3 f∈B₁
 rw[frame,ba9]
 have hh:bbh (st3 f)≤1:=by
  rw[dUY];simpa[standard,mem_restrictTotalDegree] using hf
 refine⟨hh,?_,?_⟩
 · apply Finset.sup_le
   intro m hm
   have hu:=(Finset.le_sup (f:=fsQ slots) hm).trans hh
   have hv:=degreeOf_le_iff.mp (svV f 2 le_rfl).le _ hm
   change m 0+m 1+m 2≤1 at hu
   change m 1+2*m 2≤1
   omega
 intro j
 rw[fy9]
 fin_cases j
 · exact(svV f 3 (by decide)).le
 exact(svV f 4 (by decide)).le
theorem svT(h:J.IsPrime)(hd:dim J=1)(hv:gdy J (svR i)):
  dim (J.comap st3)=1:=by
 have hm:=(ie7 st3 h).trans hd.le
 by_contra hn
 have hz:dim (J.comap st3)=0:=by omega
 let T:=rQ7 ⧸ J.comap st3
 let:(J.comap st3).IsPrime:=h.comap _
 let:Module.Finite Ω T:=moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hz
 let f:=Ideal.Quotient.mkₐ Ω (J.comap st3)
 obtain⟨a,ha⟩:=ssD (IsIntegral.of_finite Ω (f (v i))).isAlgebraic
 have hh:v i-MvPolynomial.C a∈J.comap st3:=by
  rw[←Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
  exact ha
 apply hv a
 rwa[Ideal.mem_comap,st3,map_sub,rename_X,rename_C] at hh
theorem svU(h:J.IsPrime)(hd:dim J=1)
  (hv:gdy J 0∨gdy J 1):
  ∃f:rQ7,st3 f≠0∧f∈J.comap st3 ∧
   (bbh (st3 f):ℚ)≤mixed J [B₁]:=by
 have hi:dim (J.comap st3)=1:=by
  rcases hv with hv|hv
  · exact svT (i:=0) h hd hv
  exact svT (i:=1) h hd hv
 obtain⟨f,hf,he⟩:=sjW h pair_inj
  (show dim (J.comap st3)+1=Fintype.card (Fin 2) by rw[hi];decide)
 have hh:J.comap st3=Ideal.span {f}:=he
 have hn:f≠0:=fun hz=>hf.ne_zero (by simp[hz])
 refine⟨f,hf.ne_zero,by rw[hh];exact Ideal.mem_span_singleton_self _,?_⟩
 have hu:=ifC (J.comap st3)
 rw[deg,hi,List.replicate_succ,List.replicate_zero,hh,affineDegree_span_singleton hn] at hu
 obtain⟨d,hp,hm⟩:=rPp h st3 (hd.trans hi.symm)
 have hb:=hm [standard (Fin 2) Ω] (by simpa[hEW] using ptD (Fin 2) Ω) (by simp[hi])
 rw[List.map_cons,List.map_nil,hh,hu] at hb
 rw[dUY]
 apply le_trans _ (hJu (by simp[hEW]) hd.le
  (rOX st3 (ptD _ _)) (gdo ..) rXI)
 rw[hb]
 exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hp)
end
end ahk.Geo.Flow
end
end
end
end
section
set_option backward.isDefEq.respectTransparency false
/- Removing the common divisor before restricting seed variables keeps the
   first mixed degree and allows the surviving seed width to be counted. -/
noncomputable section
namespace baw.baA
section
open Module Finset MvPolynomial abk.Geometry
open scoped Classical Pointwise
variable{σ τ ι κ ν K:Type} [Field K][Fintype σ][Fintype τ]
 [Fintype ι][Fintype κ][Fintype ν]
variable{V:Submodule K (MvPolynomial σ K)}{c f:MvPolynomial σ K}
variable{E:(Fin 3 ⊕ ι) ≃ σ}{F:(Fin 3 ⊕ κ) ≃ τ}
variable{e:(τ ⊕ ν) ≃ σ}{j:(κ ⊕ ν) ≃ ι}
section
theorem Primitive.apx[Infinite K](h:Primitive V)(e:(τ ⊕ ν) ≃ σ):
  Primitive (enlarge (fyZ (Param K ν) (dIt e K) V)):=by
 intro x hx
 letI:Infinite (Param K ν):=Infinite.of_injective (algebraMap K (Param K ν))
  (algebraMap K _).injective
 let π:=dIt e K
 obtain⟨a,y,ha,he,hd⟩:=(restricted e K).clear hx.ne_zero
 have aux (g:MvPolynomial σ K) (hg:g≠0) (hu:x∣π g):
   ∃p:MvPolynomial σ K,Prime p∧x∣π p∧p∣g:=by
  induction g using UniqueFactorizationMonoid.induction_on_prime with
  | h₁=>exact(hg rfl).elim
  | h₂ u hh=>exact(hx.not_isUnit (isUnit_of_dvd_unit hu (hh.map π))).elim
  | h₃ u p h0 hp ih=>
   rw[map_mul] at hu
   rcases hx.dvd_or_dvd hu with he|he
   · exact⟨p,hp,he,dvd_mul_right _ _⟩
   obtain⟨b,hb,hb',hb''⟩:=ih h0 he
   exact⟨b,hb,hb',hb''.trans (dvd_mul_left _ _)⟩
 obtain⟨p,hp,hx',hp'⟩:=aux a ha (show x∣π a from ⟨y,he⟩)
 obtain⟨g,hg,hn⟩:=h p hp
 refine⟨π g,fyE _ hg,?_⟩
 intro hd'
 have ht:Ideal.span {x}≠ ⊤ := (Ideal.isPrime_span_singleton_of_prime hx).ne_top
 exact hn (fyX e hp ht (Ideal.mem_span_singleton.mpr hx')
  (((map_dvd π hp').trans hd).trans hd'))
theorem fy0{L:Type} [Field L][Algebra K L]
  (π:MvPolynomial σ K →ₐ[K] MvPolynomial τ L):
  fyZ L π (auB c V)=auB (π c) (fyZ L π V):=by
 apply le_antisymm
 · apply Submodule.span_le.mpr
   rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
   exact⟨π g,fyF L π hg,(map_mul π c g).symm⟩
 · rintro _ ⟨x,hx,rfl⟩
   have hm:fyZ L π V≤aqm (fyZ L π (auB c V)) (π c):=by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    change π c*π g∈fyZ L π (auB c V)
    rw[←map_mul]
    exact fyF L π (show c*g∈auB c V from ⟨g,hg,rfl⟩)
   exact hm hx
theorem fyO:
  enlarge (auB c V)=auB c (enlarge V):=by
 apply le_antisymm
 · apply fyN
   rintro _ ⟨g,hg,rfl⟩ u hu
   exact⟨g*monomial u 1,dOn hg hu,(mul_assoc c g _).symm⟩
 · rintro _ ⟨x,hx,rfl⟩
   have hm:enlarge V≤aqm (enlarge (auB c V)) c:=by
    apply fyN
    intro g hg u hu
    change c*(g*monomial u 1)∈enlarge (auB c V)
    rw[←mul_assoc]
    exact dOn (show c*g∈auB c V from ⟨g,hg,rfl⟩) hu
   exact hm hx
theorem aCN.fyQ{A:ι→ℕ}{n:ℕ}{d:ℕ→ℕ}
  (p:aCN (fy4 E K A) (auB c V) ⊥ (n+2) d)
  (hc:c≠0)[Module.Finite K V](hpr:Primitive V)
  (hf:f∈V)(ht:fyu E V f)[Infinite K]:
  agx E (fy4 E K A) (n+1) f=(d 1:ℚ):=by
 have hn:V≠ ⊥ := by
  intro hz
  rw[hz,Submodule.mem_bot] at hf
  exact ht.1 hf
 have:=p.good.2
 have agt:aeH (fy4 E K A) V ⊥ (n+2) d:=by
  unfold aeH
  rw[←fy7 hc]
  exact p.agt
 have q:=aCN.initial p.good p.fyA hn p.dim_le agt p.positive
 obtain⟨⟨g,hg⟩,htg,hz,hu⟩:=((fyT E hn).and
  (fyU q.fyA q.good q.free)).choose
 have hfree:=hpr.free htg.1
 have hstep:=hu.rank hz hg
 rw[bot_sup_eq] at hstep
 have hcap:=fyD E (m:=14448) (D:=88024) (by decide) (fun i=>A i+1) htg.1
 have hb:=hz.aFO q.dim_le
 rw[bot_sup_eq] at hb
 obtain⟨htd,hval⟩:=(q.advance hfree hb hstep).fyK
 rw[deg,htd,mixed] at hval
 rw[agx,ht.eq hf htg hg,mixed,hcap.symbol q.fyA q.good (fyP E _) q.dim_le]
 exact hval
end
section
def fyy(τ:Type)[Fintype τ]:τ →₀ ℕ:=
 Finsupp.equivFunOnFinite.symm (fun _=>1)
theorem fyz(i:τ):fyy τ i=1:=rfl
theorem Aligned.fy5(h:Aligned E F e j)(hf:f∈V)
  (ht:fyu E V f):
  ∃g∈enlarge (fyZ (Param K ν) (dIt e K) V),
   fyu F (enlarge (fyZ (Param K ν) (dIt e K) V)) g ∧
   wt (fsQ F) g=wt (fsQ E) f+3 ∧
   wt (fsP F) g=wt (fsP E) f+3 ∧
   ∀i,wt (fsT F i) g=wt (fsT E (j (.inl i))) f+1:=by
 let a:=dIt e K f
 let b:MvPolynomial τ (Param K ν):=monomial (fyy τ) 1
 have ha:a≠0:=(map_ne_zero_iff _ (fyV e K)).mpr ht.1
 have hb:b≠0:=by
  apply support_nonempty.mp
  simp[b,support_monomial]
 have hj:wt (fsQ F) (a*b)=wt (fsQ E) f+3:=by
  rw[←h.fyY f]
  change wt _ (a*b)=wt _ a+_
  unfold wt
  rw[bcA _ (bcs F) ha hb]
  simp[b,support_monomial,fsQ,fyz]
 have hi:wt (fsP F) (a*b)=wt (fsP E) f+3:=by
  rw[←h.fyW f]
  change wt _ (a*b)=wt _ a+_
  unfold wt
  rw[bcA _ (bcr F) ha hb]
  simp[b,support_monomial,fsP,fyz]
 have hs (i:κ):wt (fsT F i) (a*b)=wt (fsT E (j (.inl i))) f+1:=by
  rw[←h.fy9 f i]
  change wt _ (a*b)=wt _ a+_
  unfold wt
  rw[bcA _ (fy8 F i) ha hb]
  simp[b,support_monomial,fsT,fyz]
 refine⟨a*b,dOn (fyF _ _ hf) (fun i=>(fyz i).le),
  ⟨mul_ne_zero ha hb,?_⟩,hj,hi,hs⟩
 unfold aDf
 rw[hj,hi]
 exact fyB F (h.fto ht.2) le_rfl le_rfl (fun i=>(hs i).symm.le)
theorem fyv.fyR{A:κ→ℕ}{n:ℕ}{d:ℕ→ℕ}{R:ℚ}
  (h:Aligned E F e j)(hc:c≠0)(hpr:Primitive V)
  (hf:f∈V)(ht:fyu E V f)[Infinite K]
  (p:fyv F A (fyZ (Param K ν) (dIt e K) (auB c V)) (n+2) R d):
  ∃g:MvPolynomial τ (Param K ν),g≠0 ∧
   agx F (fy4 F (Param K ν) A) (n+1) g=(d 1:ℚ) ∧
   wt (fsQ F) g=wt (fsQ E) f+3 ∧
   wt (fsP F) g=wt (fsP E) f+3 ∧
   ∀i,wt (fsT F i) g=wt (fsT E (j (.inl i))) f+1:=by
 letI:Infinite (Param K ν):=Infinite.of_injective (algebraMap K (Param K ν))
  (algebraMap K _).injective
 obtain⟨g,hg,hg',hrest⟩:=h.fy5 hf ht
 have:=(fyP F g).2
 have:Module.Finite (Param K ν) (enlarge (fyZ (Param K ν) (dIt e K) V)):=
  Submodule.finiteDimensional_of_le hg'.2
 have hs:=p.d3a
 rw[fy0,fyO] at hs
 exact⟨g,hg'.1,hs.fyQ ((map_ne_zero_iff _ (fyV e K)).mpr hc)
  (hpr.apx e) hg hg',hrest⟩
end
end
section
open Module MvPolynomial abk.Geometry
open scoped Classical
variable{σ ι K:Type} [Field K][Fintype σ][Fintype ι]
variable{V:Submodule K (MvPolynomial σ K)}{c:MvPolynomial σ K}
variable{E:(Fin 3 ⊕ ι) ≃ σ}{A:ι→ℕ}
theorem fy6(hc:c≠0):
  finrank K (auB c V)=finrank K V:=by
 have hi:Function.Injective (LinearMap.mulLeft K c):=fun _ _ h=>mul_left_cancel₀ hc h
 exact(Submodule.equivMapOfInjective _ hi V).symm.finrank_eq
theorem fyv.aEI{n:ℕ}{d:ℕ→ℕ}{r:ℚ} [Infinite K]
  (h:fyv E A V n r d)(ord:MonomialOrder σ)(hv:V≤ba8 E K 88021 28892 A):
  6*(finrank K V:ℚ)/(92151602049024 * ∏i,((A i:ℚ)+1))≤ratio d n:=by
 have hn:V≠ ⊥ := by
  intro hz
  exact h.pos (bot_unique (fyN (by
   intro f hf u _
   rw[hz,Submodule.mem_bot] at hf
   simp[hf])))
 obtain⟨e,he⟩:=fyJ ord h.size hv hn le_rfl
 obtain⟨a,ha⟩:=h.d3a.agt 0 n (zero_add _)
 obtain⟨b,hb⟩:=he.d3a.agt 0 n (zero_add _)
 have hn':d n=e n:=by
  exact_mod_cast (ha (a+b) (a+b) (by omega) (by omega)).symm.trans
   (hb (a+b) (a+b) (by omega) (by omega))
 rw[ratio,hn',h.volume,←he.volume]
 exact he.bound
end
end baw.baA
end
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
section
local instance fyG:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
local instance fyH:Infinite (Generic 2):=Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable{U V:System}{c f:R}{r:ℚ}{d e:ℕ→ℕ}
theorem fzg(hc:c≠0)(hpr:Primitive V)
  (hf:f∈V)(ht:fyu slots V f)
  (q:fyv fzd (adu fy2 aEO)
   (fyZ (Generic 2) (dIt slots Ω) (auB c V)) 3 r d)
  (p:fyv fyS (adu fy3 aEO)
   (fyZ (Generic 1) (dIt fza Ω) (auB c V)) 4 r e):
  4*ratio e 1-3*ratio d 1=((wt (fsT slots 1) f:ℚ)+1)/277200:=by
 obtain⟨a,ha,ha',haj,hai,_⟩:=fyv.fyR (n:=1) fyw hc hpr hf ht q
 obtain⟨b,hb,hb',hbj,hbi,hbs⟩:=fyv.fyR (n:=2) fyx hc hpr hf ht p
 have ht₃:=fzh (E:=fzd) (adu fy2 aEO) ha
 have ht₄:=fzi (E:=fyS) (adu fy3 aEO) hb
 have hd:d 0=fzb 3 (adu fy2 aEO):=q.volume
 have he:e 0=fzb 4 (adu fy3 aEO):=p.volume
 have hi:fy3 (.inl 0)=1:=rfl
 have hl:adu fy3 aEO 0=277199:=rfl
 rw[ha',haj,hai,←hd] at ht₃
 rw[hb',hbj,hbi,hbs 0,hi,hl,←he] at ht₄
 unfold baw.baA.normalized at ht₃ ht₄
 unfold ratio
 push_cast at ht₄
 rw[mul_div_right_comm] at ht₃ ht₄
 linarith only[ht₃,ht₄]
end
section
local instance fyI:Infinite (Generic 2):=Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable{U V:System}{c f:R}{r:ℚ}{d e:ℕ→ℕ}
theorem fze(hc:c≠0)[Module.Finite Ω V]
  (hf:f∈V)(ht:fyu slots V f)
  (hv:V≤ba8 slots Ω 88021 28892 aEO):
  finrank Ω (auB c V)≤3612000*(wt (fsT slots 1) f+1) *
   finrank (Generic 2) (fyZ (Generic 2) (dIt slots Ω) (auB c V)):=by
 have h:=fyw.rank MonomialOrder.lex ht.2
 rw[fy6 hc,fy0,
  fy6 ((map_ne_zero_iff _ (fyV slots Ω)).mpr hc)]
 refine h.trans (Nat.mul_le_mul_right _ ?_)
 rw[Fin.prod_univ_two]
 change (wt (fsT slots 0) f+1)*(wt (fsT slots 1) f+1)≤_
 have hs:wt (fsT slots 0) f≤3611999:=((ba9 slots).mp (hv hf)).2.2 0
 exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hs)
theorem fzf
  (hv:U≤ba8 slots Ω 88021 28892 aEO)
  (hr:r≤6*(finrank Ω U:ℚ)/(92151602049024 * ∏u,((aEO u:ℚ)+1)))
  (q:fyv fzd (adu fy2 aEO)
   (fyZ (Generic 2) (dIt slots Ω) U) 3 r d)
  (p:fyv fyS (adu fy3 aEO)
   (fyZ (Generic 1) (dIt fza Ω) U) 4 r e):
  r≤ min 1 (4*p.four.r₁-3*q.three.r₁)*q.three.r₃:=by
 have hn:U≠ ⊥ := by
  intro hz
  have hh:fyZ (Generic 2) (dIt slots Ω) U= ⊥ := by simp[fyZ,hz]
  apply q.pos
  rw[hh]
  exact bot_unique (fyN (by intro f hf _ _;rw[Submodule.mem_bot] at hf;simp[hf]))
 obtain⟨c,hc,hdiv,hpr⟩:=fzc hn
 let V:=aqm U c
 have hV:V≤ba8 slots Ω 88021 28892 aEO:=
  fun _ h=>fyM slots hc (hv h)
 have:=(fyC slots Ω 88021 28892 aEO).2
 have:Module.Finite Ω V:=Submodule.finiteDimensional_of_le hV
 obtain⟨⟨f,hf⟩,ht⟩:=(fyT slots (show V≠ ⊥ from fyL hn hdiv)).choose
 have he:auB c V=U:=fy1 U hdiv
 have hw:=fzg (d:=d) (e:=e) (r:=r) hc hpr hf ht
  (by rw[he];exact q) (by rw[he];exact p)
 have hc':=fze hc hf ht hV
 rw[he] at hc'
 have hm:=q.aEI MonomialOrder.lex (fyw.fto hv)
 have ht':wt (fsT slots 1) f≤277199:=((ba9 slots).mp (hV hf)).2.2 1
 have hl:((wt (fsT slots 1) f:ℚ)+1)/277200≤1:=by
  have:(wt (fsT slots 1) f:ℚ)≤277199:=by exact_mod_cast ht'
  linarith
 change r≤ min 1 (4*ratio e 1-3*ratio d 1)*ratio d 3
 rw[hw,min_eq_right hl]
 refine hr.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity)))
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr hc'
 norm_num[Fin.prod_univ_two,aEO] at hh ⊢
 linarith only[hh]
end
end ahk.Geo
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- AtlasStaticCount71 -/
namespace baw.uvr
open Polynomial MvPolynomial Finset
open K1 (I K node)
open a6C (L a7X)
open dZW (dZ0 kbG d0b)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH)
open dRo.mvx (mvJ mvO mvN toGeo5 mv7 mwc
 mvP mv1 mvA mvz mvy mvH mvI
 mvG mv3 mv4 mv5)
open bd8.dTf
open lEO (lEJ)
open scoped Polynomial BigOperators TensorProduct Pointwise
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
noncomputable section
open dRo.mCk
section
abbrev rR4:ℕ:=178363
def rR0(k:ℕ):ℕ:=
 max (4*k) (2+(2*k*(mDk-rR4)+(rR4-k)-1)/(rR4-k))
theorem rR1{k:ℕ}(hk:k≤136504):rR0 k≤546500:=by
 unfold rR0
 apply max_le
 · omega
 have hd:0<rR4-k:=by unfold rR4;omega
 have hh:=(Nat.div_lt_iff_lt_mul hd).mpr (show 2*k*(mDk-rR4)+(rR4-k)-1 <
   546499*(rR4-k) by unfold rR4 mDk;omega)
 omega
structure rR2 where
 gfZ:ℕ
 word:I→K
structure Decode(M:rR2) (Γ:Finset K) where
 scalar:K→ Polynomial K
 distinct:Set.InjOn scalar (Γ:Set K)
 degree:∀z∈Γ,(scalar z).natDegree≤ mCn+M.gfZ
 akt:∀z∈Γ,rR4≤(univ.filter fun i:I=>(scalar z).eval (node i)=M.word i).card
def rSa(M:rR2){Γ:Finset K}
  (F:Decode M Γ)(γ:K):Fin 4→dVZ:=
 let ι:=algebraMap (Polynomial L) dVZ
 let sL:=a7X (F.scalar γ)
 ![ι sL,ι sL.derivative,ι (hasse2 sL),0]
lemma rSb (M : rR2) {Γ : Finset K}
    (F : Decode M Γ) : Set.InjOn (rSa M F) (Γ : Set K) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [rSa, Matrix.cons_val_zero] at h0
  have hL : a7X (F.scalar a) = a7X (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) dVZ h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
theorem rR5(M:rR2){Γ:Finset K}
  (_F:Decode M Γ){C:Ideal bdH}(hP:C.IsPrime)(hdim:mvy C 1)
  {c:mwh}(_hc:geX c.1){D:bdH}(hD:mwv D c)(hprop:D∉C)
  (pt:K→Fin 4→dVZ)(hinj:Set.InjOn pt (Γ:Set K))
  {Γ_C:Finset K}(hsub:Γ_C⊆Γ)
  (honC:∀γ∈Γ_C,C≤ mv4 (pt γ))
  (honD:∀γ∈Γ_C,MvPolynomial.eval (pt γ) D=0):
  (Γ_C.card:ℚ)≤ mxj C c:=by
 classical
 let cs:Fin 4→mwh:= ![c,myy,myy,myy]
 have hcov:mwi cs:=mxi (i:=1) (by simp[cs,mx4,mx3,myy,myx])
 have hdiv:=mxr hcov C ∅ 0 hP (by simp) (by simpa using hdim) D
  (by simpa[cs] using hD) hprop Γ_C (fun γ=>mv4 (pt γ)) (fun _=>1)
  (fun a ha b hb heq=>hinj (hsub ha) (hsub hb) (mv5 heq))
  (fun γ hγ=>myh hP hdim (honC γ hγ) hprop (honD γ hγ))
 have hsum: ∑γ∈Γ_C,((1:ℕ):ℚ)*mya cs (mv4 (pt γ)) ∅ = (Γ_C.card:ℚ):=by
  simp[mye]
 rw[hsum] at hdiv
 simpa[cs,mxj] using hdiv
def rR7(M:rR2){Γ:Finset K}
  (F:Decode M Γ)(γ:K):Fin 4→dVZ:=
 let ι:=algebraMap (Polynomial L) dVZ
 let sL:=a7X (F.scalar γ)
 ![ι sL,ι sL.derivative,0,0]
lemma rR8 (M : rR2) {Γ : Finset K}
    (F : Decode M Γ) : Set.InjOn (rR7 M F) (Γ : Set K) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [rR7, Matrix.cons_val_zero] at h0
  have hL : a7X (F.scalar a) = a7X (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) dVZ h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
lemma rR6(M:rR2){Γ:Finset K}
  (F:Decode M Γ)(γ:K){f:bdH}
  (hZ:mCj f)(hE:∀m∈f.support,m 2=0):
  MvPolynomial.eval (rR7 M F γ) f=MvPolynomial.eval (rSa M F γ) f:=by
 rw[MvPolynomial.eval_eq',MvPolynomial.eval_eq']
 refine Finset.sum_congr rfl fun m hm=> ?_
 congr 1
 refine Finset.prod_congr rfl fun i _=> ?_
 fin_cases i
 · rfl
 · rfl
 · change rR7 M F γ 2^m 2=rSa M F γ 2^m 2
   rw[hE m hm,pow_zero,pow_zero]
 · change rR7 M F γ 3^m 3=rSa M F γ 3^m 3
   rw[hZ m hm,pow_zero,pow_zero]
theorem rSd(M:rR2){Γ:Finset K}
  (F:Decode M Γ){C:Ideal bdH}{c:dVZ}
  (hY:MvPolynomial.X 0-MvPolynomial.C c∈C)
  (pt:K→Fin 4→dVZ)
  (hpt0:∀γ∈Γ,pt γ 0=algebraMap (Polynomial L) dVZ (a7X (F.scalar γ)))
  {Γ_C:Finset K}(hsub:Γ_C⊆Γ)
  (honC:∀γ∈Γ_C,C≤ mv4 (pt γ)):
  Γ_C.card≤1:=by
 refine Finset.card_le_one.mpr fun a ha b hb=> ?_
 have h1:=RingHom.mem_ker.mp (honC a ha hY)
 have h2:=RingHom.mem_ker.mp (honC b hb hY)
 simp only[map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,sub_eq_zero] at h1 h2
 rw[hpt0 a (hsub ha)] at h1
 rw[hpt0 b (hsub hb)] at h2
 have hL:a7X (F.scalar a)=a7X (F.scalar b):=
  IsFractionRing.injective (Polynomial L) dVZ (h1.trans h2.symm)
 exact F.distinct (hsub ha) (hsub hb)
  (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
theorem rSe (M : rR2) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 980 ≤ M.gfZ) (hhi : M.gfZ ≤ 5433)
    {C : Ideal bdH} (hP : C.IsPrime) (hdim : mvy C 1)
    {P : dTg} (hCh : geX P) (h : ℕ) (hh : h = 1 ∨ h = 2)
    (hact : (h = 1 → 1 ≤ P.2.1) ∧ (h = 2 → 1 ≤ P.2.2.1))
    {R : bdH} (hRcap : mwv R (P, 0)) (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0)
    (hRinC : R ∈ C) (hsep_nC : mDx h R ∉ C)
    (pt : K → Fin 4 → dVZ)
    (hinj : Set.InjOn pt (Γ : Set K))
    (heval_eq : ∀ γ ∈ Γ, ∀ f : bdH, mCj f → (h = 1 → ∀ m ∈ f.support, m 2 = 0) →
      MvPolynomial.eval (pt γ) f = MvPolynomial.eval (rSa M F γ) f)
    (hdeg_pos : 1 ≤ mxj C (P, 0))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ mv4 (pt γ)) :
    (Γ_C.card : ℚ) ≤ (rR0 (mCn + M.gfZ) : ℚ) * mxj C (P, 0) := by
  classical
  set m := M.gfZ
  set k := mCn + m
  have hkT : k < rR4 := by dsimp only [k, m, mCn, rR4]; omega
  have hkp : k < bb9 := by dsimp only [k, m, mCn, bb9]; omega
  have hk3 : 3 ≤ k := by dsimp only [k, m, mCn]; omega
  have hRZ : mCj R := mDa hRcap
  have hsepCap : mwv (mDx h R) (P, 0) := by
    rcases P with ⟨d, t, u, w⟩
    rcases hh with rfl | rfl
    · exact mxR (mDi (by omega) (by omega) le_rfl (by omega) le_rfl) (mCY hRcap)
    · exact mxR (mDi (by omega) (by omega) (by omega) (by omega) le_rfl) (mCZ hRcap)
  have hsepZ : mCj (mDx h R) := mDe h hRZ
  have hsepE : h = 1 → ∀ m ∈ (mDx h R).support, m 2 = 0 := fun h1 => by
    subst h1; simp only [mDx, ↓reduceIte]; exact mCi (hRE rfl) 1
  let Γ_bad := Γ_C.filter fun γ => MvPolynomial.eval (pt γ) (mDx h R) = 0
  let Γ_good := Γ_C.filter fun γ => MvPolynomial.eval (pt γ) (mDx h R) ≠ 0
  have hcard_split : Γ_C.card = Γ_bad.card + Γ_good.card := by
    have := Finset.card_filter_add_card_filter_not
      (s := Γ_C) (p := fun γ => MvPolynomial.eval (pt γ) (mDx h R) = 0)
    simpa [Γ_bad, Γ_good] using this.symm
  have hbad_le : (Γ_bad.card : ℚ) ≤ mxj C (P, 0) :=
    rR5 M F hP hdim hCh hsepCap hsep_nC pt hinj
      ((Finset.filter_subset _ _).trans hsub)
      (fun γ hγ => honC γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have hdeg_s : ∀ γ ∈ Γ, (F.scalar γ).natDegree ≤ k := F.degree
  have hhits_s := F.akt
  have hnn : 0 ≤ mxj C (P, 0) := le_trans (by norm_num) hdeg_pos
  rcases Finset.eq_empty_or_nonempty Γ_good with hge | ⟨γ_ex, hγ_ex⟩
  · rw [hcard_split, hge, Finset.card_empty, add_zero]
    have h1C : (1 : ℚ) ≤ (rR0 k : ℚ) := by
      have : 1 ≤ rR0 k := le_trans (by omega : 1 ≤ 4 * k) (le_max_left _ _)
      exact_mod_cast this
    calc (Γ_bad.card : ℚ) ≤ 1 * mxj C (P, 0) := by simpa using hbad_le
      _ ≤ (rR0 k : ℚ) * mxj C (P, 0) := mul_le_mul_of_nonneg_right h1C hnn
  · have hfib : ∀ i : I, (∃ γ ∈ Γ_good, (F.scalar γ).eval (node i) ≠ M.word i) →
        ((Γ_good.filter fun γ => (F.scalar γ).eval (node i) = M.word i).card : ℚ) ≤
          (2 * k : ℚ) * mxj C (P, 0) := by
      intro i ⟨γ0, hγ0, hmiss⟩
      let Q := mDz h R k (d0b i) (algebraMap K L (M.word i))
      have hQ_cap : mwv Q (myl (2 * k) (P, 0)) :=
        mC0 hCh h hh hact hRcap k hk3 _ _
      have hQZ : mCj Q := mDg h hRZ k _ _
      have hQE : h = 1 → ∀ m ∈ Q.support, m 2 = 0 := by
        intro h1; subst h1
        have hQE_cd : ∀ r, ∀ m ∈ (mCo 1 R k r).support, m 2 = 0 := by
          intro r m hm
          have hE0 : ∀ n ∈ (MvPolynomial.X (0 : Fin 4) : bdH).support, n 2 = 0 := by
            intro n hn; rw [MvPolynomial.support_X, Finset.mem_singleton] at hn; subst hn
            exact Finsupp.single_eq_of_ne (by decide)
          have hE1 : ∀ n ∈ (MvPolynomial.X (1 : Fin 4) : bdH).support, n 2 = 0 := by
            intro n hn; rw [MvPolynomial.support_X, Finset.mem_singleton] at hn; subst hn
            exact Finsupp.single_eq_of_ne (by decide)
          have hEpow : ∀ e, ∀ n ∈ (mDx 1 R ^ e).support, n 2 = 0 := by
            intro e
            induction e with
            | zero =>
              intro n hn
              rw [pow_zero, show (1 : bdH) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hn
              have := MvPolynomial.support_C_subset hn; rw [Finset.mem_singleton] at this; subst this; rfl
            | succ e ihe =>
              intro n hn; rw [pow_succ] at hn
              obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
              simp [ihe m1 hm1, hsepE rfl m2 hm2]
          unfold mCo at hm
          split_ifs at hm
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, hE0 m2 hm2]
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, hE1 m2 hm2]
          · exfalso; omega
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, mCh (hRE rfl) _ m2 hm2]
        intro m hm
        unfold Q mDz at hm
        rw [sub_eq_add_neg] at hm
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1' | h2'
        · have hsumE : ∀ (s : Finset ℕ) (f : ℕ → bdH),
              (∀ r ∈ s, ∀ n ∈ (f r).support, n 2 = 0) → ∀ n ∈ (∑ r ∈ s, f r).support, n 2 = 0 := by
            intro s f hf
            induction s using Finset.induction_on with
            | empty => intro n hn; simp at hn
            | insert a s ha ihs =>
              intro n hn; rw [Finset.sum_insert ha] at hn
              rcases Finset.mem_union.mp (MvPolynomial.support_add hn) with ha' | hs'
              · exact hf a (Finset.mem_insert_self a s) n ha'
              · exact ihs (fun r hr => hf r (Finset.mem_insert_of_mem hr)) n hs'
          refine hsumE _ _ (fun r _ n hn => ?_) m h1'
          obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
          have := MvPolynomial.support_C_subset hm1; rw [Finset.mem_singleton] at this; subst this
          simp [hQE_cd r m2 hm2]
        · rw [MvPolynomial.support_neg] at h2'
          obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2')
          have := MvPolynomial.support_C_subset hm1; rw [Finset.mem_singleton] at this; subst this
          have hEpow : ∀ e, ∀ n ∈ (mDx 1 R ^ e).support, n 2 = 0 := by
            intro e
            induction e with
            | zero =>
              intro n hn
              rw [pow_zero, show (1 : bdH) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hn
              have := MvPolynomial.support_C_subset hn; rw [Finset.mem_singleton] at this; subst this; rfl
            | succ e ihe =>
              intro n hn; rw [pow_succ] at hn
              obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
              simp [ihe m1 hm1, hsepE rfl m2 hm2]
          simp [hEpow _ m2 hm2]
      have hQ_eval : ∀ γ ∈ Γ_good,
          MvPolynomial.eval (pt γ) Q =
            MvPolynomial.eval (pt γ) (mDx h R) ^ (2 * (k - h) - 1) *
              algebraMap (Polynomial L) dVZ
                (Polynomial.C ((a7X (F.scalar γ)).eval (d0b i) - algebraMap K L (M.word i))) := by
        intro γ hγ
        have hγΓ : γ ∈ Γ := hsub (Finset.mem_filter.mp hγ).1
        rw [heval_eq γ hγΓ Q hQZ hQE, heval_eq γ hγΓ (mDx h R) hsepZ hsepE]
        have hR0 : MvPolynomial.eval (mDv (a7X (F.scalar γ))) R = 0 := by
          have := RingHom.mem_ker.mp (honC γ (Finset.mem_filter.mp hγ).1 hRinC)
          rw [heval_eq γ hγΓ R hRZ hRE] at this
          simpa [rSa, mDv] using this
        have hdegL : (a7X (F.scalar γ)).natDegree ≤ k := by
          rw [a7X, Polynomial.natDegree_map]; exact hdeg_s γ hγΓ
        simpa [rSa, mDv, Q] using
          mCJ h hh hRZ hRE (by omega) hkp (d0b i) (algebraMap K L (M.word i))
            (a7X (F.scalar γ)) hdegL hR0
      have hQ_nC : Q ∉ C := by
        intro hQinC
        have h0 : MvPolynomial.eval (pt γ0) Q = 0 :=
          RingHom.mem_ker.mp (honC γ0 (Finset.mem_filter.mp hγ0).1 hQinC)
        rw [hQ_eval γ0 hγ0] at h0
        have hS0 : MvPolynomial.eval (pt γ0) (mDx h R) ≠ 0 :=
          (Finset.mem_filter.mp hγ0).2
        have hdiff0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hS0)
        have hC0 : Polynomial.C ((a7X (F.scalar γ0)).eval (d0b i) - algebraMap K L (M.word i)) = 0 :=
          IsFractionRing.injective (Polynomial L) dVZ (by simpa using hdiff0)
        have hsub0 : (a7X (F.scalar γ0)).eval (d0b i) - algebraMap K L (M.word i) = 0 :=
          Polynomial.C_eq_zero.mp hC0
        have hev : (a7X (F.scalar γ0)).eval (d0b i) = algebraMap K L ((F.scalar γ0).eval (node i)) := by
          rw [a7X, d0b, Polynomial.eval_map_apply]
        rw [hev, sub_eq_zero] at hsub0
        exact hmiss ((algebraMap K L).injective hsub0)
      have hcut := rR5 M F hP hdim (mxa hCh (2 * k)) hQ_cap hQ_nC
        pt hinj (Γ_C := Γ_good.filter fun γ => (F.scalar γ).eval (node i) = M.word i)
        ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub))
        (fun γ hγ => honC γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
        (fun γ hγ => by
          have hγg := (Finset.mem_filter.mp hγ).1
          have hhit : (F.scalar γ).eval (node i) = M.word i := (Finset.mem_filter.mp hγ).2
          rw [hQ_eval γ hγg]
          have hev : (a7X (F.scalar γ)).eval (d0b i) = algebraMap K L (M.word i) := by
            rw [a7X, d0b, Polynomial.eval_map_apply, hhit]
          rw [hev, sub_self, map_zero, map_zero, mul_zero])
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hcut.trans_eq (mxl hdim hCh (c := (P, 0)) (2 * k))
    let dNat : ℕ := ⌊(2 * k : ℚ) * mxj C (P, 0)⌋₊
    have hinc := mC1 hkT M.word F.scalar
      (F.distinct.mono ((Finset.filter_subset _ _).trans hsub))
      (fun γ hγ => hdeg_s γ (hsub (Finset.mem_filter.mp hγ).1))
      (fun γ hγ => hhits_s γ (hsub (Finset.mem_filter.mp hγ).1))
      dNat (fun i hi => Nat.le_floor (hfib i hi))
    have hincQ : ((rR4 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ) ≤
        ((mDk - rR4 : ℕ) : ℚ) * ((2 * k : ℚ) * mxj C (P, 0)) := by
      have h1 : (((rR4 - k) * (Γ_good.card - 1) : ℕ) : ℚ) ≤ (((mDk - rR4) * dNat : ℕ) : ℚ) := by
        exact_mod_cast hinc
      push_cast at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Nat.floor_le (mul_nonneg (by positivity : (0 : ℚ) ≤ (2 * k : ℚ)) hnn)) (Nat.cast_nonneg _))
    have hpos_g : 1 ≤ Γ_good.card := Finset.card_pos.mpr ⟨γ_ex, hγ_ex⟩
    have hTpos : (0 : ℚ) < ((rR4 - k : ℕ) : ℚ) := by exact_mod_cast (show 0 < rR4 - k by omega)
    have hceil_le : ((2 * k * (mDk - rR4) : ℕ) : ℚ) ≤
        (((2 * k * (mDk - rR4) + (rR4 - k) - 1) / (rR4 - k) : ℕ) : ℚ) * ((rR4 - k : ℕ) : ℚ) := by
      have hnat : 2 * k * (mDk - rR4) ≤
          (2 * k * (mDk - rR4) + (rR4 - k) - 1) / (rR4 - k) * (rR4 - k) := by
        have hD : 0 < rR4 - k := by omega
        have hdm := Nat.div_add_mod (2 * k * (mDk - rR4) + (rR4 - k) - 1) (rR4 - k)
        have hmod := Nat.mod_lt (2 * k * (mDk - rR4) + (rR4 - k) - 1) hD
        rw [Nat.mul_comm] at hdm
        omega
      exact_mod_cast hnat
    have hCstat_ge : (2 : ℚ) + (((2 * k * (mDk - rR4) + (rR4 - k) - 1) / (rR4 - k) : ℕ) : ℚ) ≤
        (rR0 k : ℚ) := by
      exact_mod_cast (le_max_right (4 * k) (2 + (2 * k * (mDk - rR4) + (rR4 - k) - 1) / (rR4 - k)))
    have hgood_le : ((Γ_good.card - 1 : ℕ) : ℚ) ≤
        (((2 * k * (mDk - rR4) + (rR4 - k) - 1) / (rR4 - k) : ℕ) : ℚ) * mxj C (P, 0) := by
      have hmul : ((rR4 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ) ≤
          ((rR4 - k : ℕ) : ℚ) *
            ((((2 * k * (mDk - rR4) + (rR4 - k) - 1) / (rR4 - k) : ℕ) : ℚ) * mxj C (P, 0)) := by
        calc ((rR4 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ)
            ≤ ((mDk - rR4 : ℕ) : ℚ) * ((2 * k : ℚ) * mxj C (P, 0)) := hincQ
          _ = ((2 * k * (mDk - rR4) : ℕ) : ℚ) * mxj C (P, 0) := by push_cast; ring
          _ ≤ ((((2 * k * (mDk - rR4) + (rR4 - k) - 1) / (rR4 - k) : ℕ) : ℚ) *
                ((rR4 - k : ℕ) : ℚ)) * mxj C (P, 0) := mul_le_mul_of_nonneg_right hceil_le hnn
          _ = _ := by ring
      exact le_of_mul_le_mul_left hmul hTpos
    have hcardQ : (Γ_C.card : ℚ) = (Γ_bad.card : ℚ) + 1 + ((Γ_good.card - 1 : ℕ) : ℚ) := by
      have : Γ_C.card = Γ_bad.card + 1 + (Γ_good.card - 1) := by omega
      exact_mod_cast this
    rw [hcardQ]
    calc (Γ_bad.card : ℚ) + 1 + ((Γ_good.card - 1 : ℕ) : ℚ)
        ≤ mxj C (P, 0) + mxj C (P, 0) +
            (((2 * k * (mDk - rR4) + (rR4 - k) - 1) / (rR4 - k) : ℕ) : ℚ) * mxj C (P, 0) := by
          linarith
      _ = (2 + (((2 * k * (mDk - rR4) + (rR4 - k) - 1) / (rR4 - k) : ℕ) : ℚ)) * mxj C (P, 0) := by
          ring
      _ ≤ (rR0 k : ℚ) * mxj C (P, 0) := mul_le_mul_of_nonneg_right hCstat_ge hnn
theorem rSc(M:rR2){Γ:Finset K}
  (F:Decode M Γ)(hlo:980≤M.gfZ)(hhi:M.gfZ≤5433)
  {C:Ideal bdH}(hP:C.IsPrime)(hdim:mvy C 1)
  {P:dTg}(hCh:geX P)(h:ℕ)(hh:h=1∨h=2)
  (hact:(h=1→1≤P.2.1)∧(h=2→1≤P.2.2.1))
  {R:bdH}(hRcap:mwv R (P,0))(hRE:h=1→ ∀m∈R.support,m 2=0)
  (hRinC:R∈C)(hsep_nC:mDx h R∉C)
  (hdeg_pos:1≤ mxj C (P,0))
  {Γ_C:Finset K}(hsub:Γ_C⊆Γ)
  (honC:∀γ∈Γ_C,C≤ mv4 (rSa M F γ)):
  (Γ_C.card:ℚ)≤(rR0 (mCn+M.gfZ):ℚ)*mxj C (P,0):=
 rSe M F hlo hhi hP hdim hCh h hh hact hRcap hRE hRinC hsep_nC
  (rSa M F) (rSb M F) (fun _ _ _ _ _=>rfl) hdeg_pos hsub honC
lemma rR9(M:rR2){Γ:Finset K}
  (F:Decode M Γ){C:Ideal bdH}(hP:C.IsPrime)(hdim:mvy C 1)
  {P:dTg}(hCh:geX P)(hd:1≤P.1)
  (pt:K→Fin 4→dVZ)(hinj:Set.InjOn pt (Γ:Set K))
  {γ:K}(hγ:γ∈Γ)(honC:C≤ mv4 (pt γ))
  (hY:MvPolynomial.X 0-MvPolynomial.C (pt γ 0)∉C):
  1≤ mxj C (P,0):=by
 have hcap:mwv (MvPolynomial.X 0-MvPolynomial.C (pt γ 0)) (P,0):=
  mxV (mxR (mDi hd (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl) mxM) (mxK _ _)
 have hc:=rR5 M F hP hdim hCh hcap hY pt hinj (Γ_C:={γ})
  (Finset.singleton_subset_iff.mpr hγ)
  (fun a ha=>by rw[Finset.mem_singleton.mp ha];exact honC)
  (fun a ha=>by rw[Finset.mem_singleton.mp ha];simp)
 simpa using hc
end
/- AtlasStaticLower71 -/
section
theorem rSg(M:rR2){Γ:Finset K}
  (F:Decode M Γ)(hlo:980≤M.gfZ)(hhi:M.gfZ≤5433)
  {d:ℕ}(hd1:1≤d)(hdp:d<bb9)
  {R:bdH}(hirr:Irreducible R)
  (hRcap:mwv R ((d,d,0,d),0))
  {Γ_R:Finset K}(hsub:Γ_R⊆Γ)
  (honR:∀γ∈Γ_R,MvPolynomial.eval (rSa M F γ) R=0):
  (Γ_R.card:ℚ)≤(rR0 (mCn+M.gfZ):ℚ)*(d:ℚ)^2:=by
 classical
 set k:=mCn+M.gfZ
 have hRZ:mCj R:=mDa hRcap
 have hRE:∀m∈R.support,m 2=0:=fun m hm=>Nat.eq_zero_of_le_zero (hRcap m hm).2.1
 by_cases hsep0:MvPolynomial.pderiv 1 R=0
 ·
  have hZ0:∀m∈R.support,m 1=0:=by
   intro m hm
   by_contra hne
   have hpos:0< m 1:=Nat.pos_of_ne_zero hne
   have hlt:m 1<bb9:=by
    have hm_cap:=hRcap m hm
    simp only[gfj,Set.mem_ofPred_eq] at hm_cap
    omega
   let m':=m-Finsupp.single 1 1
   have hm_eq:m'+Finsupp.single 1 1=m:=by
    ext i;simp only[m',Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply]
    split_ifs with hi
    · subst hi;omega
    · omega
   have hc:=congrArg (fun p:bdH=>p.coeff m') hsep0
   rw[MvPolynomial.coeff_pderiv,AddMonoidAlgebra.coeff_zero,hm_eq] at hc
   have hm'1:(m' 1+1:ℕ)=m 1:=by
    have:=congrFun (congrArg DFunLike.coe hm_eq) 1
    simp at this;omega
   change R.coeff m*((m' 1+1:ℕ):dVZ)=0 at hc
   rw[hm'1] at hc
   rcases mul_eq_zero.mp hc with h0 | h0
   · exact MvPolynomial.mem_support_iff.mp hm h0
   · exact mDl hpos hlt h0
  let r:Polynomial dVZ:= ∑m∈R.support,Polynomial.monomial (m 0) (R.coeff m)
  have hR_eq:R=Polynomial.aeval (MvPolynomial.X (0:Fin 4):bdH) r:=by
   rw[R.as_sum,map_sum]
   refine Finset.sum_congr rfl fun m hm=> ?_
   rw[Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,MvPolynomial.smul_eq_C_mul,mul_one]
   rw[MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
    Fin.prod_univ_four,hZ0 m hm,hRE m hm,hRZ m hm,pow_zero,pow_zero,pow_zero,
    mul_one,mul_one,mul_one]
  have hr_irr:Irreducible r:=by
   have hne:r≠0:=fun h0=>hirr.ne_zero (by rw[hR_eq,h0,map_zero])
   let ret:bdH →+* Polynomial dVZ:=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X,0,0,0]
   have hret:∀p:Polynomial dVZ,ret (Polynomial.aeval (MvPolynomial.X 0) p)=p:=by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq=>simp[map_add,hp,hq]
    | monomial n c=>simp[ret,Polynomial.C_mul_X_pow_eq_monomial]
   refine⟨fun hu=>hirr.not_isUnit (by rw[hR_eq];exact hu.map (Polynomial.aeval (MvPolynomial.X 0)).toRingHom),
    fun a b hab=> ?_⟩
   have hmul:R=Polynomial.aeval (MvPolynomial.X 0) a*Polynomial.aeval (MvPolynomial.X 0) b:=by
    rw[hR_eq,hab,map_mul]
   rcases hirr.isUnit_or_isUnit hmul with ha | hb
   · left
     have hu':IsUnit (ret (Polynomial.aeval (MvPolynomial.X 0) a)):=ha.map ret
     rwa[hret] at hu'
   · right
     have hu':IsUnit (ret (Polynomial.aeval (MvPolynomial.X 0) b)):=hb.map ret
     rwa[hret] at hu'
  have hcard1:Γ_R.card≤1:=by
   refine Finset.card_le_one.mpr fun a ha b hb=> ?_
   have hev:∀γ∈Γ_R,r.eval (rSa M F γ 0)=0:=by
    intro γ hγ
    have h0:=honR γ hγ
    rw[hR_eq] at h0
    have hcomp:∀p:Polynomial dVZ,
      MvPolynomial.eval (rSa M F γ) (Polynomial.aeval (MvPolynomial.X 0) p) =
       p.eval (rSa M F γ 0):=by
     intro p
     induction p using Polynomial.induction_on' with
     | add p q hp hq=>simp[map_add,hp,hq]
     | monomial n c=>simp[Polynomial.eval_monomial]
    rwa[hcomp] at h0
   obtain⟨q,hq⟩:=Polynomial.dvd_iff_isRoot.mpr (hev a ha)
   have hlin_nu:¬ IsUnit (Polynomial.X-Polynomial.C (rSa M F a 0)):=by
    intro hu
    have h0:=Polynomial.natDegree_eq_zero_of_isUnit hu
    rw[Polynomial.natDegree_X_sub_C] at h0
    exact one_ne_zero h0
   have hq_u:IsUnit q:=(hr_irr.isUnit_or_isUnit hq).resolve_left hlin_nu
   have hq_ne:q≠0:=hq_u.ne_zero
   have hq_C:q=Polynomial.C (q.coeff 0):=
    Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hq_u)
   have hq0_ne:q.coeff 0≠0:=fun h0=>hq_ne (by rw[hq_C,h0,map_zero])
   have hb0:=hev b hb
   rw[hq,hq_C,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_C] at hb0
   have hab_eq:rSa M F a 0=rSa M F b 0:=
    (sub_eq_zero.mp ((mul_eq_zero.mp hb0).resolve_right hq0_ne)).symm
   exact rSb M F (hsub ha) (hsub hb) (by
    have hL:a7X (F.scalar a)=a7X (F.scalar b):=
     IsFractionRing.injective (Polynomial L) dVZ hab_eq
    have hs:F.scalar a=F.scalar b:=
     Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL
    funext i;simp[rSa,hs])
  have hC1:1≤rR0 k:=le_trans (by dsimp only[k,mCn];omega:1≤4*k) (le_max_left _ _)
  have hd2:1≤d^2:=by nlinarith
  have hnat:Γ_R.card≤rR0 k*d^2:=hcard1.trans (Nat.mul_le_mul hC1 hd2)
  exact_mod_cast hnat
 ·
  let π:bdH →ₐ[dVZ] MvPolynomial (Fin 2) dVZ:=
   MvPolynomial.aeval ![MvPolynomial.X 0,MvPolynomial.X 1,0,0]
  let ι2:MvPolynomial (Fin 2) dVZ →ₐ[dVZ] bdH:=
   MvPolynomial.aeval ![MvPolynomial.X 0,MvPolynomial.X 1]
  have hπι:∀p:MvPolynomial (Fin 2) dVZ,π (ι2 p)=p:=by
   intro p
   induction p using MvPolynomial.induction_on with
   | C c=>simp[π,ι2]
   | add p q hp hq=>rw[map_add,map_add,hp,hq]
   | mul_X p i hp=>
    rw[map_mul,map_mul,hp]
    fin_cases i<;>simp[π,ι2]
  have hιπ_free:∀f:bdH,mCj f→(∀m∈f.support,m 2=0)→ι2 (π f)=f:=by
   intro f hfZ hfE
   rw[f.as_sum,map_sum,map_sum]
   refine Finset.sum_congr rfl fun m hm=> ?_
   rw[MvPolynomial.monomial_eq,map_mul,map_mul,MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq,MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq]
   congr 1
   rw[Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_four,
    hfE m hm,hfZ m hm,pow_zero,pow_zero,mul_one,mul_one]
   simp[π,ι2]
  have hR_irr2:Irreducible (π R):=by
   refine⟨fun hu=>hirr.not_isUnit (by rw[←hιπ_free R hRZ hRE];exact hu.map ι2.toRingHom),fun a b hab=> ?_⟩
   have hmul:R=ι2 a*ι2 b:=by rw[←hιπ_free R hRZ hRE,hab,map_mul]
   rcases hirr.isUnit_or_isUnit hmul with ha | hb
   · left;simpa[hπι] using ha.map π.toRingHom
   · right;simpa[hπι] using hb.map π.toRingHom
  let C:Ideal bdH:=Ideal.span {MvPolynomial.X 3,MvPolynomial.X 2,R}
  have hker_sub:∀p:bdH,p-ι2 (π p)∈Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set bdH):=by
   intro p
   induction p using MvPolynomial.induction_on with
   | C c=>simp[π,ι2]
   | add p q hp hq=>
    rw[map_add,map_add,show p+q-(ι2 (π p)+ι2 (π q))=(p-ι2 (π p))+(q-ι2 (π q)) by ring]
    exact Ideal.add_mem _ hp hq
   | mul_X p i hp=>
    rw[map_mul,map_mul]
    have hid:p*MvPolynomial.X i-ι2 (π p)*ι2 (π (MvPolynomial.X i)) =
      (p-ι2 (π p))*MvPolynomial.X i+ι2 (π p)*(MvPolynomial.X i-ι2 (π (MvPolynomial.X i))):=by
     ring
    rw[hid]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
    fin_cases i
    · simp[π,ι2]
    · simp[π,ι2]
    · change MvPolynomial.X 2-ι2 (π (MvPolynomial.X 2))∈_
      simp only[π,ι2,MvPolynomial.aeval_X,Matrix.cons_val_two,Matrix.head_cons,
       Matrix.tail_cons,map_zero,sub_zero]
      exact Ideal.subset_span (Or.inr rfl)
    · change MvPolynomial.X 3-ι2 (π (MvPolynomial.X 3))∈_
      simp only[π,ι2,MvPolynomial.aeval_X,Matrix.cons_val_three,Matrix.head_cons,
       Matrix.tail_cons,map_zero,sub_zero]
      exact Ideal.subset_span (Or.inl rfl)
  have hC_eq:C=(Ideal.span {π R}).comap π.toRingHom:=by
   apply le_antisymm
   · rw[Ideal.span_le]
     rintro f (rfl | rfl | rfl)
     · simp[π]
     · simp[π]
     · exact Ideal.subset_span rfl
   · intro f hf
     rw[Ideal.mem_comap,Ideal.mem_span_singleton] at hf
     obtain⟨q,hq⟩:=hf
     have hq':π f=π R*q:=hq
     have hspan_le:Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set bdH)≤C:=
      Ideal.span_mono (by intro x hx;rcases hx with rfl | rfl<;>simp)
     have hιπ_mem:ι2 (π f)∈C:=by
      rw[hq',map_mul,hιπ_free R hRZ hRE]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
     have:=Ideal.add_mem C (hspan_le (hker_sub f)) hιπ_mem
     rwa[sub_add_cancel] at this
  have hC_prime:C.IsPrime:=by
   rw[hC_eq]
   have:(Ideal.span {π R}).IsPrime:=
    (Ideal.span_singleton_prime hR_irr2.ne_zero).mpr hR_irr2.prime
   exact Ideal.IsPrime.comap π.toRingHom
  have hsep_nC:mDx 1 R∉C:=by
   intro hmem
   rw[hC_eq,Ideal.mem_comap,Ideal.mem_span_singleton] at hmem
   obtain⟨q,hq⟩:=hmem
   have hq':π (mDx 1 R)=π R*q:=hq
   have hd1:(π (mDx 1 R)).degreeOf 1<(π R).degreeOf 1:=by
    have hEq:π (mDx 1 R)=MvPolynomial.pderiv 1 (π R):=by
     rw[show mDx 1 R=MvPolynomial.pderiv 1 R by simp[mDx]]
     rw[R.as_sum,map_sum,map_sum,map_sum,map_sum]
     refine Finset.sum_congr rfl fun m hm=> ?_
     have hmon:MvPolynomial.monomial m (R.coeff m) =
       MvPolynomial.C (R.coeff m)*MvPolynomial.X 0^m 0*MvPolynomial.X 1^m 1:=by
      rw[MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
       Fin.prod_univ_four,hRE m hm,hRZ m hm,pow_zero,pow_zero,mul_one,mul_one,mul_assoc]
     rw[hmon]
     simp[π,Derivation.leibniz,MvPolynomial.pderiv_X]
    rw[hEq]
    have hpos1:0<(π R).degreeOf 1:=by
     by_contra h0;push Not at h0
     have hz:MvPolynomial.pderiv 1 (π R)=0:=by
      ext e;rw[MvPolynomial.coeff_pderiv,AddMonoidAlgebra.coeff_zero]
      have:e+Finsupp.single 1 1∉(π R).support:=by
       intro hmem'
       have:=MvPolynomial.le_degreeOf_of_mem_support 1 hmem'
       simp at this;omega
      rw[MvPolynomial.notMem_support_iff.mp this];simp
     rw[←hEq] at hz
     have hsepZ:=mDe 1 hRZ
     have hsepE:∀m∈(mDx 1 R).support,m 2=0:=by
      simp only[mDx, ↓reduceIte];exact mCi hRE 1
     have:=hιπ_free (mDx 1 R) hsepZ hsepE
     rw[hz,map_zero] at this
     exact hsep0 (by simpa[mDx] using this.symm)
    rw[MvPolynomial.degreeOf_eq_sup,Finset.sup_lt_iff hpos1]
    intro e he
    rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_pderiv] at he
    have hne_c:(π R).coeff (e+Finsupp.single 1 1)≠0:=by
     intro h0;exact he (by simp[h0])
    have hle:=MvPolynomial.le_degreeOf_of_mem_support 1 (MvPolynomial.mem_support_iff.mpr hne_c)
    simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hle
    omega
   have hne_s:π (mDx 1 R)≠0:=by
    intro h0
    have hsepZ:=mDe 1 hRZ
    have hsepE:∀m∈(mDx 1 R).support,m 2=0:=by
     simp only[mDx, ↓reduceIte];exact mCi hRE 1
    have:=hιπ_free (mDx 1 R) hsepZ hsepE
    rw[h0,map_zero] at this
    exact hsep0 (by simpa[mDx] using this.symm)
   have hq_ne:q≠0:=fun h0=>hne_s (by rw[hq',h0,mul_zero])
   have hdeg_mul:=MvPolynomial.degreeOf_mul_eq (n:=1) hR_irr2.ne_zero hq_ne
   rw[←hq'] at hdeg_mul
   omega
  let cs:Fin 4→mwh:= ![((d,d,0,d),0),mwU,mwC,((d,d,0,d),0)]
  have hChD:geX (d,d,0,d):=by unfold geX;dsimp only;omega
  have hcov:mwi cs:=
   ⟨⟨2,by simp[cs,mwC]⟩,⟨2,by simp[cs,mwC]⟩,
    ⟨2,by simp[cs,mwC]⟩,⟨1,by simp[cs,mwU]⟩⟩
  have hP0_prime:(Ideal.span ({MvPolynomial.X 3}:Set bdH)).IsPrime:=
   (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 3)).mpr MvPolynomial.prime_X
  have hX3_reg:IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal bdH) (MvPolynomial.X 3)):=
   IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by
    simp[MvPolynomial.X_ne_zero]))
  have hdim3:mvy (Ideal.span ({MvPolynomial.X 3}:Set bdH)) 3:=by
   simpa using mvG hX3_reg mvH
  have hX2_nP0:MvPolynomial.X 2∉Ideal.span ({MvPolynomial.X 3}:Set bdH):=by
   rw[Ideal.mem_span_singleton]
   intro ⟨q,hq⟩
   have:=congrArg (MvPolynomial.eval ![0,0,1,0]) hq
   simp at this
  have hP1_prime:(Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set bdH)).IsPrime:=by
   let π32:bdH →+* MvPolynomial (Fin 2) dVZ:=π.toRingHom
   have heq:Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set bdH)=RingHom.ker π32:=by
    apply le_antisymm
    · rw[Ideal.span_le];rintro f (rfl | rfl)<;>simp[π32,π]
    · intro f hf
      have h0:π f=0:=RingHom.mem_ker.mp hf
      have hsub:=hker_sub f
      rw[h0,map_zero,sub_zero] at hsub
      exact hsub
   rw[heq];exact RingHom.ker_isPrime π32
  have hX2_reg:IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X 3}:Set bdH)) (MvPolynomial.X 2)):=
   IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hX2_nP0)
  have hP1_eq:Ideal.span ({MvPolynomial.X 3}:Set bdH)⊔Ideal.span {MvPolynomial.X 2} =
    Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set bdH):=by
   rw[←Ideal.span_union];congr 1
  have hdim2:mvy (Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set bdH)) 2:=by
   rw[←hP1_eq];exact mvG hX2_reg hdim3
  have hR_nP1:R∉Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set bdH):=by
   intro hmem
   have hker:π R=0:=by
    have hle:Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set bdH)≤RingHom.ker π.toRingHom:=by
     rw[Ideal.span_le];rintro f (rfl | rfl)<;>simp[π]
    exact RingHom.mem_ker.mp (hle hmem)
   exact hR_irr2.ne_zero hker
  have hR_reg:IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set bdH)) R):=
   IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hR_nP1)
  have hC_sup:Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set bdH)⊔Ideal.span {R}=C:=by
   dsimp only[C];rw[←Ideal.span_union];congr 1;ext x;simp[or_assoc,or_comm]
  have hdim1:mvy C 1:=by
   rw[←hC_sup];exact mvG hR_reg hdim2
  have hdegC_le:mxj C ((d,d,0,d),0)≤(d:ℚ)^2:=by
   have hstep0:=myi cs ⊥ ({0,2,3}:Finset (Fin 4)) 1 (by decide) (by simpa using mvH)
    (MvPolynomial.X 3) (by simpa[cs] using mxP) hX3_reg
   have hstep1:=myi cs (Ideal.span {MvPolynomial.X 3}) ({0,3}:Finset (Fin 4)) 2 (by decide)
    (by simpa using hdim3) (MvPolynomial.X 2) (by simpa[cs,mwC] using mxO) hX2_reg
   have hstep2:=myi cs (Ideal.span {MvPolynomial.X 3,MvPolynomial.X 2}) ({0}:Finset (Fin 4)) 3 (by decide)
    (by simpa using hdim2) R (by simpa[cs] using hRcap) hR_reg
   rw[bot_sup_eq] at hstep0
   rw[hP1_eq] at hstep1
   rw[hC_sup] at hstep2
   have hbot:=myb cs (fun i=>by fin_cases i<;>[exact hChD;exact mw7;exact mw6;exact hChD])
   have hfin:insert (1:Fin 4) ({0,2,3}:Finset (Fin 4))=Finset.univ:=by decide
   have hins1:insert (2:Fin 4) ({0,3}:Finset (Fin 4))=({0,2,3}:Finset (Fin 4)):=by decide
   have hins2:insert (3:Fin 4) ({0}:Finset (Fin 4))=({0,3}:Finset (Fin 4)):=by decide
   rw[hfin] at hstep0;rw[hins1] at hstep1;rw[hins2] at hstep2
   have hcur:=myc hdim1 (cs:=cs)
    (fun i=>by fin_cases i<;>[exact hChD;exact mw7;exact mw6;exact hChD])
    (by
     have h1:cs 1=mwU:=rfl
     have h2:cs 2=mwC:=rfl
     have h3:cs 3=((d,d,0,d),0):=rfl
     rw[h1,h2,h3]
     simp only[mx4,mx3,mwX,mwW,mwU,mwC,myy,myx]
     omega)
   have hI4:I4 (cs 0) (cs 1) (cs 2) (cs 3)=(d:ℤ)^2:=by
    simp only[cs,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
     Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,I4,mwU,mwC,
     M4,M4Z,mw0]
    ring
   calc mxj C ((d,d,0,d),0)
     = mya cs C {0}:=hcur.symm
    _≤ mya cs (Ideal.span {MvPolynomial.X 3,MvPolynomial.X 2}) {0,3}:=hstep2
    _≤ mya cs (Ideal.span {MvPolynomial.X 3}) {0,2,3}:=hstep1
    _≤ mya cs ⊥ Finset.univ:=hstep0
    _=(I4 (cs 0) (cs 1) (cs 2) (cs 3):ℚ):=hbot
    _=(d:ℚ)^2:=by rw[hI4];push_cast;rfl
  have honC:∀γ∈Γ_R,C≤ mv4 (rR7 M F γ):=by
   intro γ hγ
   rw[show C=Ideal.span {MvPolynomial.X 3,MvPolynomial.X 2,R} from rfl,Ideal.span_le]
   rintro f (rfl | rfl | rfl)
   · simp[mv4,RingHom.mem_ker,rR7]
   · simp[mv4,RingHom.mem_ker,rR7]
   · rw[SetLike.mem_coe,mv4,RingHom.mem_ker,rR6 M F γ hRZ hRE]
     exact honR γ hγ
  by_cases hconstY:∃c:dVZ,MvPolynomial.X 0-MvPolynomial.C c∈C
  · obtain⟨c,hc⟩:=hconstY
    have hc1:=rSd M F hc (rR7 M F) (fun _ _=>rfl) hsub honC
    have hC1:1≤rR0 k:=le_trans (by dsimp only[k,mCn];omega:1≤4*k) (le_max_left _ _)
    have hd2:1≤d^2:=by nlinarith
    exact_mod_cast (hc1.trans (Nat.mul_le_mul hC1 hd2))
  · push Not at hconstY
    rcases Finset.eq_empty_or_nonempty Γ_R with rfl | ⟨γ0,hγ0⟩
    · simp;positivity
    · have hdeg1:=rR9 M F hC_prime hdim1 hChD hd1
       (rR7 M F) (rR8 M F) (hsub hγ0) (honC γ0 hγ0)
       (hconstY (rR7 M F γ0 0))
      have hcnt:=rSe M F hlo hhi hC_prime hdim1 hChD 1 (Or.inl rfl)
       ⟨fun _=>hd1,fun h=>by omega⟩ hRcap (fun _=>hRE)
       (Ideal.subset_span (by simp)) hsep_nC
       (rR7 M F) (rR8 M F)
       (fun γ _ f hfZ hfE=>rR6 M F γ hfZ (hfE rfl))
       hdeg1 hsub honC
      exact hcnt.trans (mul_le_mul_of_nonneg_left hdegC_le (Nat.cast_nonneg _))
theorem rSf(M:rR2){Γ:Finset K}
  (F:Decode M Γ)(hlo:980≤M.gfZ)(hhi:M.gfZ≤5433)
  {d0:ℕ}(hdp:d0<bb9)
  {R:bdH}(hRne:R≠0)(hRcap:mwv R ((d0,d0,0,d0),0))
  {Γ_R:Finset K}(hsub:Γ_R⊆Γ)
  (honR:∀γ∈Γ_R,MvPolynomial.eval (rSa M F γ) R=0):
  (Γ_R.card:ℚ)≤546500*(d0:ℚ)^2:=by
 classical
 set k:=mCn+M.gfZ
 have hC_le_cp:(rR0 k:ℚ)≤546500:=by exact_mod_cast rR1 (by unfold k mCn;omega)
 suffices hgen:∀(D:ℕ) (P:bdH) (Γ_P:Finset K),
   P≠0→ P.totalDegree≤D→D<bb9 →
   mCj P→(∀m∈P.support,m 2=0) →
   Γ_P⊆Γ→(∀γ∈Γ_P,MvPolynomial.eval (rSa M F γ) P=0) →
   (Γ_P.card:ℚ)≤(rR0 k:ℚ)*(P.totalDegree:ℚ)^2 by
  have htd_le:R.totalDegree≤d0:=by
   refine Finset.sup_le fun m hm=> ?_
   have hm_cap:=hRcap m hm
   simp only[gfj,Set.mem_ofPred_eq] at hm_cap
   rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_four];omega
  have hres:=hgen d0 R Γ_R hRne htd_le hdp (mDa hRcap)
   (fun m hm=>Nat.eq_zero_of_le_zero (hRcap m hm).2.1) hsub honR
  have htdQ:(R.totalDegree:ℚ)≤(d0:ℚ):=by exact_mod_cast htd_le
  calc (Γ_R.card:ℚ)≤(rR0 k:ℚ)*(R.totalDegree:ℚ)^2:=hres
   _≤(546500:ℚ)*(d0:ℚ)^2:=
     mul_le_mul hC_le_cp (sq_le_sq' (by linarith) htdQ) (sq_nonneg _) (by norm_num)
 intro D
 induction D using Nat.strong_induction_on with
 | ind D ih=>
  intro P Γ_P hPne hPtd hDp hPZ hPE hPsub honP
  by_cases htd0:P.totalDegree=0
  ·
   have hP_C:P=MvPolynomial.C (P.coeff 0):=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
   have hc0:P.coeff 0≠0:=fun h0=>hPne (by rw[hP_C,h0,map_zero])
   have hempty:Γ_P= ∅ := by
    rw[Finset.eq_empty_iff_forall_notMem]
    intro γ hγ
    have h0:=honP γ hγ
    rw[hP_C,MvPolynomial.eval_C] at h0
    exact hc0 h0
   simp only[hempty,Finset.card_empty,Nat.cast_zero]
   positivity
  · by_cases hirr:Irreducible P
    · have hPcap:mwv P ((P.totalDegree,P.totalDegree,0,P.totalDegree),0):=by
       intro m hm
       have hdeg:m.degree≤P.totalDegree:=MvPolynomial.le_totalDegree hm
       rw[Finsupp.degree_eq_sum,Fin.sum_univ_four] at hdeg
       simp only[gfj,Set.mem_ofPred_eq]
       have h2:=hPE m hm;have h3:=hPZ m hm
       omega
      exact rSg M F hlo hhi (Nat.pos_of_ne_zero htd0) (lt_of_le_of_lt hPtd hDp)
       hirr hPcap hPsub honP
    ·
     have hnu:¬ IsUnit P:=by
      intro hu
      obtain⟨u,hu⟩:=hu
      have h1:(P*(u⁻¹:bdHˣ)).totalDegree=0:=by
       rw[←hu,Units.mul_inv];simp
      rw[MvPolynomial.totalDegree_mul_of_isDomain hPne (Units.ne_zero _)] at h1
      omega
     have hfac:∃A B:bdH,P=A*B∧ ¬ IsUnit A∧ ¬ IsUnit B:=by
      rw[irreducible_iff] at hirr
      push Not at hirr
      exact hirr hnu
     obtain⟨A,B,hAB,hAnu,hBnu⟩:=hfac
     have hAne:A≠0:=fun h0=>hPne (by rw[hAB,h0,zero_mul])
     have hBne:B≠0:=fun h0=>hPne (by rw[hAB,h0,mul_zero])
     have hAtd_pos:0<A.totalDegree:=by
      by_contra h0;push Not at h0
      have hAC:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
      exact hAnu (by rw[hAC];exact(isUnit_iff_ne_zero.mpr (fun h=>hAne (by rw[hAC,h,map_zero]))).map MvPolynomial.C)
     have hBtd_pos:0<B.totalDegree:=by
      by_contra h0;push Not at h0
      have hBC:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
      exact hBnu (by rw[hBC];exact(isUnit_iff_ne_zero.mpr (fun h=>hBne (by rw[hBC,h,map_zero]))).map MvPolynomial.C)
     have htd_add:P.totalDegree=A.totalDegree+B.totalDegree:=by
      rw[hAB];exact MvPolynomial.totalDegree_mul_of_isDomain hAne hBne
     have hdeg_add_var:∀i:Fin 4,(A*B).degreeOf i=A.degreeOf i+B.degreeOf i:=
      fun i=>MvPolynomial.degreeOf_mul_eq hAne hBne
     have hP3:P.degreeOf 3=0:=by
      rw[MvPolynomial.degreeOf_eq_sup]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun n hn=>le_of_eq (hPZ n hn))
     have hP2:P.degreeOf 2=0:=by
      rw[MvPolynomial.degreeOf_eq_sup]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun n hn=>le_of_eq (hPE n hn))
     have hAZ:mCj A:=by
      intro m hm
      have hle:=MvPolynomial.le_degreeOf_of_mem_support 3 hm
      rw[hAB,hdeg_add_var 3] at hP3;omega
     have hBZ:mCj B:=by
      intro m hm
      have hle:=MvPolynomial.le_degreeOf_of_mem_support 3 hm
      rw[hAB,hdeg_add_var 3] at hP3;omega
     have hAE:∀m∈A.support,m 2=0:=by
      intro m hm
      have hle:=MvPolynomial.le_degreeOf_of_mem_support 2 hm
      rw[hAB,hdeg_add_var 2] at hP2;omega
     have hBE:∀m∈B.support,m 2=0:=by
      intro m hm
      have hle:=MvPolynomial.le_degreeOf_of_mem_support 2 hm
      rw[hAB,hdeg_add_var 2] at hP2;omega
     let Γ_A:=Γ_P.filter fun γ=>MvPolynomial.eval (rSa M F γ) A=0
     let Γ_B:=Γ_P.filter fun γ=>MvPolynomial.eval (rSa M F γ) B=0
     have hcov:Γ_P⊆Γ_A ∪ Γ_B:=by
      intro γ hγ
      have h0:=honP γ hγ
      rw[hAB,map_mul] at h0
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ,h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ,h2⟩)
     have hcard_le:Γ_P.card≤Γ_A.card+Γ_B.card:=
      (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
     have hA_cnt:=ih A.totalDegree (by omega) A Γ_A hAne le_rfl (by omega) hAZ hAE
      ((Finset.filter_subset _ _).trans hPsub) (fun γ hγ=>(Finset.mem_filter.mp hγ).2)
     have hB_cnt:=ih B.totalDegree (by omega) B Γ_B hBne le_rfl (by omega) hBZ hBE
      ((Finset.filter_subset _ _).trans hPsub) (fun γ hγ=>(Finset.mem_filter.mp hγ).2)
     calc (Γ_P.card:ℚ)≤(Γ_A.card:ℚ)+(Γ_B.card:ℚ):=by exact_mod_cast hcard_le
      _≤(rR0 k:ℚ)*(A.totalDegree:ℚ)^2+(rR0 k:ℚ)*(B.totalDegree:ℚ)^2:=
        add_le_add hA_cnt hB_cnt
      _≤(rR0 k:ℚ)*((A.totalDegree:ℚ)+(B.totalDegree:ℚ))^2:=by
        have hnnC:(0:ℚ)≤(rR0 k:ℚ):=Nat.cast_nonneg _
        have hnnAB:(0:ℚ)≤2*(A.totalDegree:ℚ)*(B.totalDegree:ℚ):=by positivity
        nlinarith
      _=(rR0 k:ℚ)*(P.totalDegree:ℚ)^2:=by rw[htd_add];push_cast;rfl
end
end
end baw.uvr
section
/- AtlasActive71 -/
section
noncomputable section
namespace ahk.aeH
open Finset
open scoped Classical
variable{ι κ:Type}{I J:Finset ι}{P:aeH}
variable{w N t:ι→ℚ}{x y v R:ℚ}
def kCC(B:Finset ι)(f:B→ℚ)(i:ι):ℚ:=
 if h:i∈B then f ⟨i,h⟩ else 0
theorem kCD(f:J→ℚ)(i:J):kCC J f i=f i:=by
 rw[kCC,dif_pos i.property]
theorem kCP(h:J⊆I)(hw:∀i∈I,i∉J→w i=0)
  (f:ι→ℚ):(∑i∈I,w i*f i)= ∑i∈J.attach,w i*f i:=by
 rw[Finset.sum_attach J (fun i=>w i*f i)]
 exact(sum_subset h (by intro i hi hn;rw[hw i hi hn,zero_mul])).symm
theorem kCi.inclusion{a:J→ℚ}
  (h:J⊆I)(hw:∀i∈I,i∉J→w i=0)
  (ha:P.kCi J.attach (fun i=>w i) (fun i=>N i) a y):
  P.kCi I w N (kCC J a) y:=by
 rcases ha with ⟨hy,hm⟩|⟨f,hf⟩|⟨S,hS,D,hD,h₁,h₂,h₃⟩
 · left
   refine⟨hy,?_⟩
   intro i hi
   unfold kCC
   split
   next hj=>exact hm ⟨i,hj⟩ (mem_attach ..)
   exact le_rfl
 · right;left
   refine⟨kCC J f,hf.degree,?_,?_,?_⟩
   · intro i hi
     by_cases hj:i∈J
     · simp only[kCC,dif_pos hj];exact hf.aL6 ⟨i,hj⟩ (mem_attach ..)
     simp[kCC,hj]
   · intro i hi
     by_cases hj:i∈J
     · simp only[kCC,dif_pos hj];exact hf.alt ⟨i,hj⟩ (mem_attach ..)
     left
     simp only[kCC,dif_neg hj]
     exact div_nonneg (P.degree.le.trans hf.degree) P.degree.le
   rw[kCP h hw]
   simp only[kCD];exact hf.rpM
 right;right
 refine⟨S.image Subtype.val,?_,D,hD,?_,h₂,?_⟩
 · intro i hi
   obtain⟨j,_,rfl⟩:=mem_image.mp hi
   exact h j.property
 · rw[sum_image (fun _ _ _ _ he=>Subtype.ext he)]
   exact h₁
 rw[kCP h hw,sum_image (fun _ _ _ _ he=>Subtype.ext he)]
 simp only[kCD];exact h₃
theorem kCn.inclusion(h:J⊆I)(hw:∀i∈I,i∉J→w i=0)
  (ha:P.kCn κ J.attach (fun i=>w i) (fun i=>t i) (fun i=>N i) R v):
  P.kCn κ I w t N R v:=by
 obtain⟨r₁,r₂,hp,S,m,y,a,hf,hz,hs⟩:=ha
 refine⟨r₁,r₂,hp,S,m,y,fun j=>kCC J (a j),
  fun j hj=>⟨(hf j hj).1,kCi.inclusion h hw (hf j hj).2⟩,hz,?_⟩
 rw[kCP h hw]
 simp only[kCD]
 exact hs
end ahk.aeH
end
end
/- AtlasLens71 -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open ahk.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:aeP μ}
variable{k l:ℕ}
local notation "unitC" => baw.avW.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
variable{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
variable{Q:aeH}
def h4z:ℚ:=88024/21672
def intrinsic(F:R):=owe slots F/Dual.V
theorem oAW(F:R):0≤ intrinsic F:=
 div_nonneg (pvx ..) Dual.hHe.le
theorem igE(hd:F∣H)(hn:H≠0):intrinsic F≤ intrinsic H:=by
 apply div_le_div_of_nonneg_right _ Dual.hHe.le
 unfold owe
 rw[pvw,pvw]
 exact add_le_add
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (uvp (bcs slots) hd hn)) (by norm_num))
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (uvp (bcr slots) hd hn)) (by norm_num))
theorem h4s(F:R):h4z*degreeOf 2 F≤ intrinsic F:=by
 have h₁:degreeOf 2 F≤wt (fsQ slots) F:=by
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro d hd
  exact le_trans (Nat.le_add_left _ _) (Finset.le_sup (f:=fsQ slots) hd)
 have h₂:2*degreeOf 2 F≤wt (fsP slots) F:=by
  rw[MvPolynomial.degreeOf_eq_sup]
  obtain h | h:=F.support.eq_empty_or_nonempty
  · simp[h]
  obtain⟨d,hd,he⟩:=F.support.exists_mem_eq_sup h (fun d=>d 2)
  rw[he]
  exact le_trans (Nat.le_add_left _ _) (Finset.le_sup (f:=fsP slots) hd)
 rw[intrinsic,owe,pvw,h4z,Dual.V]
 have h₃:(degreeOf 2 F:ℚ)≤wt (fsQ slots) F:=by exact_mod_cast h₁
 have h₄:2*(degreeOf 2 F:ℚ)≤wt (fsP slots) F:=by exact_mod_cast h₂
 linarith only[h₃,h₄]
structure Lens(τ ι ν:Type) [Fintype τ] [Fintype ι] [Fintype ν] where
 e:(τ ⊕ ν) ≃ Fin 5
 u:(Fin 3 ⊕ ι) ≃ τ
 lim:ι→ℕ
 n:ℕ
 card:Fintype.card τ=n+2
 add:n+Fintype.card ν=3
 coeff:ℚ
 positive:0<coeff
 h4x:R→ℚ
 agx:∀{F:R},F≠0→uu7 u e lim F=h4x F
 rel:∀F:R,coeff*intrinsic F≤h4x F
 dvd:∀{F H:R},F∣H→H≠0→h4x F≤h4x H
 primary:∀{P axis},Parent P axis→independent e P
 aav:ℚ→Bool→Ideal R→ℚ
 nn:∀{P axis E},0<E→ Parent P axis→0≤aav E axis P
 degree:∀{P axis E G C},kCp G C E→ Parent P axis →
  aav E axis P/(E*Dual.V)*(fzb (n+2) lim:ℚ)/(unitC C)^2 *
   rqh axis G C=deg (P.map (dIt e Ω)) (fy4 u (Param Ω ν) lim)
def kEv:Lens (Fin 3) (Fin 0) (Fin 2) where
 e:=slots
 u:=fzd
 lim:=adu fy2 aEO
 n:=1
 card:=Fintype.card_fin _
 add:=by simp
 coeff:=1
 positive:=zero_lt_one
 h4x:=intrinsic
 agx:=fyw.uu8 _
 rel:=by intro F;rw[one_mul]
 dvd:=igE
 primary:=fun hp=>hFg hp.dGM
 aav:=fun E axis P=>akY axis E*a7k P
 nn:=fun he hp=>mul_nonneg (mult_pos he _).le (hDI hp)
 degree:=uu4
def hEU.rate(p:hEU)(F:R):=3/4*intrinsic F +
 (wt (fsT slots (p.o (.inl 0))) F:ℚ)*88024/(4*((adu p.o aEO 0:ℚ)+1))
def hEU.lens(p:hEU):Lens (Fin 4) (Fin 1) (Fin 1) where
 e:=p.e
 u:=fyS
 lim:=adu p.o aEO
 n:=2
 card:=Fintype.card_fin _
 add:=by simp
 coeff:=3/4
 positive:=by norm_num
 h4x:=p.rate
 agx:=p.h.uve _
 rel:=by intro F;unfold rate;exact le_add_of_nonneg_right (by positivity)
 dvd:=by
  intro F H hd hn
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (igE hd hn) (by norm_num)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (uvp (fy8 slots _) hd hn)) (by norm_num)
 primary:=fun hp=>p.ind hp.prime hp.dGM
 aav:=p.a9j
 nn:=p.hF7
 degree:=p.rRZ
end ahk.Geo
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- AtlasLensControl71 -/
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open ahk.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:aeP μ}
variable{k l:ℕ}
local notation "unitC" => baw.avW.factor
section
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
variable{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
variable{Q:aeH}
namespace Lens
variable(l₀:Lens τ ι ν)
local notation "Fν" => Param Ω ν
section
local instance:Infinite (Param Ω ν):=Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
abbrev π:=dIt l₀.e Ω
abbrev image(P:Ideal R):=P.map l₀.π
abbrev D:=fy4 l₀.u Fν l₀.lim
abbrev W:=fzb (l₀.n+2) l₀.lim
structure Compatible(Q:aeH) (E:ℚ):Prop where
 size:Q.dim=l₀.n+2
 agl:Q.E=E
 volume:Q.V=Dual.V
 threshold:Q.Y≤l₀.coeff*h4z
 kRm:E*Dual.V≤Q.C*l₀.coeff
def h4A(Q:aeH)(P:Ideal R):= ∃F d,baC P F d∧Q.Y≤l₀.h4x F
theorem direct:Restriction l₀.π:=restricted l₀.e Ω
theorem prime(hp:Parent P axis):(l₀.image P).IsPrime:=
 (hFc l₀.e hp.prime (l₀.primary hp)).1
theorem center(hp:Parent P axis):(l₀.image P).comap l₀.π=P:=
 (hFc l₀.e hp.prime (l₀.primary hp)).2
theorem dim_eq(hp:Parent P axis):dim (l₀.image P)=l₀.n:=by
 have he:=hE9 l₀.e hp.prime (l₀.primary hp)
 rw[hp.size] at he
 have:=l₀.add
 unfold image π
 omega
theorem fAl(q:bbV N G C)(hp:Parent P axis):
  Nonempty (pud N l₀.π (l₀.image P) (l₀.n+2) (rqh axis G C)):=by
 have ha:=l₀.add
 obtain⟨p,_⟩:=q.parent l₀.direct (l₀.prime hp) (n:=l₀.n+2)
  (r:=Fintype.card ν) (axis:=axis) (by rw[l₀.center hp];exact hp)
  (by rw[l₀.dim_eq hp,l₀.center hp,hp.size];exact ha) (by omega)
 exact⟨p⟩
theorem kut(F:R):0≤l₀.h4x F:=
 (mul_nonneg l₀.positive.le (oAW F)).trans (l₀.rel F)
theorem a5c(h:F≠0):
  rate l₀.u l₀.D l₀.n l₀.W (l₀.π F)=l₀.h4x F:=by
 have he:=l₀.agx h
 rw[uu7,l₀.card,Nat.add_sub_cancel] at he
 exact he
theorem aqa(hs:kCp G C E)(hm:l₀.Compatible Q E)(hp:Parent P axis):
  baw.baA.charge Q.E Q.V l₀.W C (l₀.aav E axis P)*rqh axis G C=deg (l₀.image P) l₀.D:=by
 rw[baw.baA.charge,hm.agl,hm.volume]
 refine Eq.trans ?_ (l₀.degree hs hp)
 unfold baw.avW.factor
 ring
theorem floor(hm:l₀.Compatible Q E)(h:l₀.h4A Q P)(hF:F≠0)(hP:F∈P):
  Q.Y≤l₀.h4x F∧Q.Y*degreeOf 2 F≤l₀.h4x F:=by
 have he:Q.Y*degreeOf 2 F≤l₀.h4x F:=calc
  _≤l₀.coeff*h4z*degreeOf 2 F:=mul_le_mul_of_nonneg_right hm.threshold (Nat.cast_nonneg _)
  _≤l₀.coeff*intrinsic F:=by
   rw[mul_assoc]
   exact mul_le_mul_of_nonneg_left (h4s _) l₀.positive.le
  _≤_:=l₀.rel F
 refine⟨?_,he⟩
 by_cases hd:degreeOf 2 F=0
 · obtain⟨f,d,hf,hc⟩:=h
   exact hc.trans (l₀.dvd ((hf.test F hd).mp hP) hF)
 exact(le_mul_of_one_le_right Q.degree.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd)).trans he
theorem uvs(hm:l₀.Compatible Q E)(h:l₀.h4A Q P)
  (q:bbV N G C)(hp:Parent P true)(hf:Prime F)(hs:baF F):
  (van N P F:ℚ)/C≤l₀.h4x F/Q.Y:=by
 by_cases ht:F∈P
 · have hc:=l₀.floor hm h hf.ne_zero ht
   obtain⟨f,d,hf',_⟩:=h
   obtain⟨i,hi⟩:=bb2 hs hf
   have hd:bb5.card=dim P:=by rw[hp.size];decide
   have hu:=Polar.bound (p:=bb9) hp.prime (q.solves hp.prime hp.asH)
    hd q.aCv hf hi hf'.polar hf'.free hf'.prime.not_isUnit (bcc hs 2)
   apply le_trans (b:=((max (degreeOf 2 F) 1:ℕ):ℚ))
   · apply(div_le_iff₀ (Nat.cast_pos.mpr q.pos)).mpr
     rw[mul_comm]
     exact_mod_cast hu
   rw[le_div_iff₀ Q.degree,mul_comm,Nat.cast_max,Nat.cast_one,mul_max_of_nonneg _ _ Q.degree.le,mul_one]
   exact max_le hc.2 hc.1
 rw[Nat.eq_zero_of_not_pos (mt (bcj N hp.prime hf.ne_zero).mp ht),Nat.cast_zero,zero_div]
 exact div_nonneg (l₀.kut _) Q.degree.le
end
/- AtlasLensTargets71 -/
section
local instance:Infinite (Param Ω ν):=Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{j₀:ℕ}{d₀:ℕ→ℕ}
def ido(Q:aeH)(U₀:Finset κ)(M:κ→Ideal R)(count:κ→ℚ):Prop:=
 ∀F:R,Prime F→Fixed F→ baF F →
  owe slots F<Q.L→ ∀I⊆U₀,(∀i∈I,F∈M i) →
  (∑i∈I,count i)≤Q.A*owe slots F^3
theorem targets(q:bbV N G C)(hs:kCp G C E)(hm:l₀.Compatible Q E)
  (hn:Set.InjOn M U₀)(hp:∀i,Parent (M i) (ax i))
  (hw:∀i∈U₀,w i=l₀.aav E (ax i) (M i)):
  Nonempty (kCq N l₀.π (fun i=>l₀.image (M i)) U₀ Q l₀.n C l₀.D l₀.W
   w (fun i=>rqh (ax i) G C)):=by
 refine⟨⟨l₀.direct,hs.pos,hm.size,fun i=>(l₀.fAl q (hp i)).some,fun i _=>l₀.dim_eq (hp i),?_,?_,?_⟩⟩
 · intro i hi j hj he
   exact hn hi hj ((l₀.center (hp i)).symm.trans ((congrArg (Ideal.comap l₀.π) he).trans (l₀.center (hp j))))
 · intro i hi
   rw[hw i hi];exact l₀.nn hs.aaS (hp i)
 intro i hi
 rw[hw i hi]
 exact(l₀.aqa hs hm (hp i)).le
theorem pxA(hm:l₀.Compatible Q E)(F:R):
  Q.E*owe slots F≤Q.C*l₀.h4x F:=by
 rw[hm.agl]
 calc
  _=E*Dual.V*intrinsic F:=by rw[intrinsic,Dual.V];ring
  _≤Q.C*l₀.coeff*intrinsic F:=mul_le_mul_of_nonneg_right hm.kRm (oAW _)
  _≤_:=by rw[mul_assoc];exact mul_le_mul_of_nonneg_left (l₀.rel _) Q.constant.le
theorem order_eq(q:Parent P axis)(F:R):
  (van N ((l₀.image P).comap l₀.π) F:ℚ)/C=(van N P F:ℚ)/C:=by rw[l₀.center q]
theorem uvB(q:bbV N G C)(hs:kCp G C E)(hm:l₀.Compatible Q E)
  (hp:∀i,Parent (M i) (ax i))(hw:∀i∈U₀,0≤w i)(hc:ido Q U₀ M count)
  (hf:Prime F)(hh:Fixed F)(hb:baF F):
  Q.kCi U₀ w count (orders N l₀.π (fun i=>l₀.image (M i)) C F) (l₀.h4x F):=by
 let I:=U₀.filter (fun i=>F∈M i)
 refine Or.inr (Or.inr ⟨I,filter_subset _ _,owe slots F,pvx ..,
  fun ht=>hc F hf hh hb ht I (filter_subset _ _) (fun i h=>(mem_filter.mp h).2),
  l₀.pxA hm F,?_⟩)
 rw[mul_sum,show I=U₀.filter (fun i=>F∈M i) from rfl,Finset.sum_filter]
 apply sum_le_sum
 intro i hi
 rw[baA.orders,l₀.center (hp i)]
 split
 · rw[mul_comm Q.E]
   refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
   rw[hm.agl,div_le_iff₀ (Nat.cast_pos.mpr hs.pos),←hs.ratio]
   exact Nat.cast_le.mpr (hh.bound q hf hb (hp i))
 next he=>
  rw[Nat.eq_zero_of_not_pos (mt (bcj N (hp i).prime hf.ne_zero).mp he),
   Nat.cast_zero,zero_div,mul_zero]
theorem rqA(q:bbV N G C)(hp:Parent P false):rpH N l₀.π (l₀.image P) C:=by
 obtain⟨f,hf,hd⟩:=(show psy P from hp.asH)
 rw[rpH,l₀.center hp]
 rcases hd with hd|hd
 · exact⟨f,hf,3,q.first,hd⟩
 · exact⟨f,hf,4,q.second,hd⟩
end
/- AtlasLensFactor71 -/
section
local instance:Infinite (Param Ω ν):=Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{j₀:ℕ}{d₀:ℕ→ℕ}
theorem volume_eq(p:fyv l₀.u l₀.lim (fyZ Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀):
  d₀ 0=l₀.W:=p.volume
theorem rp7(p:fyv l₀.u l₀.lim (fyZ Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀):
  N.V j₀≠ ⊥ := by
 intro he
 have h:fyZ Fν l₀.π (N.V j₀)= ⊥ := by simp[fyZ,he]
 apply p.pos
 rw[h]
 exact bot_unique (fyN (by intro f hf _ _;rw[Submodule.mem_bot] at hf;simp[hf]))
theorem kCG(q:bbV N G C)(hs:kCp G C E)(hm:l₀.Compatible Q E)
  (p:fyv l₀.u l₀.lim (fyZ Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
  (hbox:N.V j₀≤ba8 slots Ω 88021 28892 aEO)
  (hp:∀i,Parent (M i) (ax i))(hl:∀i∈U₀,l₀.h4A Q (M i))
  (hd:kCq N l₀.π (fun i=>l₀.image (M i)) U₀ Q l₀.n C l₀.D (d₀ 0) w
   (fun i=>rqh (ax i) G C))
  (hc:ido Q U₀ M count)(hf:Prime F)
  (hdiv:∀f∈enlarge (fyZ Fν l₀.π (N.V j₀)),l₀.π F∣f):
  Q.kCi U₀ w count (baA.orders N l₀.π (fun i=>l₀.image (M i)) C F)
   (rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F)):=by
 have he:rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F)=l₀.h4x F:=by
  rw[l₀.volume_eq p];exact l₀.a5c hf.ne_zero
 by_cases ht:∃i∈U₀,F∈M i
 · obtain⟨i,hi,hh⟩:=ht
   have hu:l₀.π F∈l₀.image (M i):=by
    rw[←Ideal.mem_comap,l₀.center (hp i)]
    exact hh
   obtain⟨g,hg,hg',hg''⟩:=rp4 l₀.e (l₀.rp7 p) hf
    (l₀.prime (hp i)).ne_top hu hdiv
   have hb:baF F:=bb1 hg'' hg' (hbox hg)
   by_cases h:Fixed F
   · rw[he]
     exact l₀.uvB q hs hm hp hd.nonneg hc hf h hb
   obtain⟨j,hj,hw⟩:=rqf q hb h
   have hy:=rp5 l₀.e hf (l₀.prime (hp i)).ne_top hu hj
   have hdim:Fintype.card (Fin 5)=l₀.n+2+Fintype.card ν:=by
    have:=l₀.add;rw[Fintype.card_fin];omega
   refine hd.agu (E:=l₀.u) bb9 p.d3a p.second hdim ?_ hf.ne_zero hj hw hy
    (rp3 l₀.e l₀.u j F) ?_ ?_
   · intro i' _
     rw[l₀.center (hp i'),(hp i').size,l₀.add]
   · rw[he]
     exact(l₀.floor hm (hl i hi) hf.ne_zero hh).1
   intro k hk
   have hpk:=hp k
   cases hh':ax k with
   | true=>
    rw[hh'] at hpk
    left
    rw[baA.orders,l₀.center hpk,he]
    exact l₀.uvs hm (hl k hk) q hpk hf hb
   | false=>
    rw[hh'] at hpk
    right
    refine⟨l₀.rqA q hpk,?_⟩
    simp[rqh,hs.ratio,hm.agl]
 push Not at ht
 left
 rw[he]
 refine⟨l₀.kut _,?_⟩
 intro i hi
 rw[baA.orders,l₀.center (hp i),Nat.eq_zero_of_not_pos
  (mt (bcj N (hp i).prime hf.ne_zero).mp (ht i hi)),Nat.cast_zero,zero_div]
end
/- AtlasLensSource71 -/
section
local instance:Infinite (Param Ω ν):=Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{j₀:ℕ}{d₀:ℕ→ℕ}
theorem axa(q:bbV N G C)(hs:kCp G C E)(hm:l₀.Compatible Q E)
  (p:fyv l₀.u l₀.lim (fyZ Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
  (ht:j₀≤N.T)(hx:0<x)(hbox:N.V j₀≤ba8 slots Ω 88021 28892 aEO)
  (hn:Set.InjOn M U₀)(hp:∀i,Parent (M i) (ax i))
  (hw:∀i∈U₀,w i=l₀.aav E (ax i) (M i))
  (hl:∀i∈U₀,l₀.h4A Q (M i))(hc:ido Q U₀ M count)
  (hz:∀i∈U₀,age N C (M i)≤t i):
  Q.kCn ℕ U₀ w t count x (j₀/unitC C):=by
 have h:=l₀.targets q hs hm hn hp hw
 rw[←l₀.volume_eq p] at h
 exact uva p h.some hx ht le_rfl
  (by intro i hi;rw[l₀.center (hp i)];exact hz i hi)
  (fun _=>l₀.kCG q hs hm p hbox hp hl h.some hc)
theorem ido.lift(hc:ido Q U₀ M count){I:Finset κ}(hi:I⊆U₀):
  ido Q I.attach (fun j=>M j) (fun j=>count j):=by
 intro F hf hh hb hl S hS hs
 have h:=hc F hf hh hb hl (S.image Subtype.val)
  (by intro i h;obtain⟨k,_,rfl⟩:=mem_image.mp h;exact hi k.property)
  (by intro i h;obtain⟨k,hk,rfl⟩:=mem_image.mp h;exact hs k hk)
 rw[sum_image (fun _ _ _ _ he=>Subtype.ext he)] at h
 exact h
theorem source(q:bbV N G C)(hs:kCp G C E)(hm:l₀.Compatible Q E)
  (hF:Focus N l₀.π l₀.u l₀.lim (unitC C) (l₀.n+2) rows)
  (hbox:∀j,N.V j≤ba8 slots Ω 88021 28892 aEO)
  (hw:∀i∈U₀,0≤w i)(ht:∀i∈U₀,0≤t i)
  (hprice:∀i∈U₀,Q.f*w i≤count i)
  (hn:∀i∈U₀,w i≠0→ ∀j∈U₀,w j≠0→M i=M j→i=j)
  (hp:∀i∈U₀,w i≠0→ Parent (M i) (ax i)∧w i=l₀.aav E (ax i) (M i) ∧
   l₀.h4A Q (M i)∧age N C (M i)≤t i)
  (hc:ido Q U₀ M count):Q.Source ℕ rows U₀ w t count:=by
 refine⟨hw,ht,hprice,?_⟩
 intro I hI _ i hi hR
 obtain⟨j,d,hj,he,hd⟩:=hF.axa i hi hR
 let J:=I.filter (fun k=>w k≠0)
 have hj':J⊆I:=filter_subset _ _
 have hU:=hj'.trans hI
 have hne (k:J):w k≠0:=(mem_filter.mp k.property).2
 have hp' (k:J):=hp k (hU k.property) (hne k)
 rw[←he]
 apply aeH.kCn.inclusion hj' (fun k hk hn=>by
  by_contra h;exact hn (mem_filter.mpr ⟨hk,h⟩))
 exact l₀.axa (M:=fun k:J=>M k) (ax:=fun k=>ax k) q hs hm hd hj hR (hbox j)
  (fun k _ i _ h=>Subtype.ext (hn k (hU k.property) (hne k) i (hU i.property) (hne i) h))
  (fun k=>(hp' k).1) (fun k _=>(hp' k).2.1) (fun k _=>(hp' k).2.2.1)
  (hc.lift hU) (fun k _=>(hp' k).2.2.2)
end
end Lens
end
/- AtlasPaneSum71 -/
section
namespace hEU
variable(p:hEU)
variable{ι:Type}{U₀:Finset ι}{M:ι→Ideal R}
variable{f:ι→Bool}{t:ι→ℚ}{d₀:ι→ℕ}
local instance:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
def cfa(E b r:ℚ)(P:Ideal R)(k:ℕ):=share b k r (p.cost E P k)
theorem hFR(hs:0<E)(hb:0≤b)(hr:0≤r)(hp:Child P k):
  0≤p.cfa E b r P k:=by
 have:=p.uu2 hs hp
 unfold cfa share
 split<;>positivity
theorem kBy(q:bbV N G C)(hs:kCp G C E)(hz:0≤z)(hs':0<s)
  (hF:Focus N p.π fyS (adu p.o aEO) (unitC C) 4 rows)
  (hn:Set.InjOn M U₀)(hp:∀i∈U₀,Parent (M i) (f i))
  (ht:∀i∈U₀,lGN N C (M i) z s (t i))(hl:∀i∈U₀,z≤t i):
  kBq rows z s (E*Dual.V) U₀ (fun i=>p.a9j E (f i) (M i)) t:=by
 refine hF.kBy (L:=fun i=>p.image (M i)) hs' hz (mul_pos hs.aaS Dual.hHe) ?_
  (fun i hi=>p.uvi q hs (hp i hi) (ht i hi)) hl
 intro i hi j hj h
 have h₁:=hp i hi
 have h₂:=hp j hj
 have h₃:=p.compare h₁.prime (p.ind h₁.prime h₁.dGM) h₂.prime (p.ind h₂.prime h₂.dGM) h
 exact hn hi hj (hJX h₁.prime h₂.prime.ne_top h₃ (by rw[h₁.size,h₂.size]))
theorem kCw(hn:∀i∈U₀, ∀j∈U₀,M i≤M j→i=j)
  (hp:∀i∈U₀,Child (M i) (d₀ i)):
  ∀i∈U₀, ∀j∈U₀,p.image (M i)≤p.image (M j)→i=j:=by
 intro i hi j hj h
 exact hn i hi j hj (p.compare (hp i hi).prime (p.rSB (hp i hi)) (hp j hj).prime
  (p.rSB (hp j hj)) h)
theorem kCH(q:bbV N G C)(hs:kCp G C E)(hs':0<s)(hb:0≤b)
  (hF:Focus N p.π fyS (adu p.o aEO) (unitC C) 4 rows)
  (hn:∀i∈U₀, ∀j∈U₀,M i≤M j→i=j)
  (hp:∀i∈U₀,Child (M i) (d₀ i))
  (ht:∀i∈U₀,hHr N C (M i) (d₀ i) z s b (t i))
  (hl:∀i∈U₀,0≤t i)(hr:∀i∈U₀,t i≤kCt s):
  a6H rows z s b (∑i∈U₀,p.cfa E b (t i) (M i) (d₀ i)):=
 hF.kCH (L:=fun i=>p.image (M i)) (q:=fun i=>p.cost E (M i) (d₀ i)) (k:=d₀)
  hs' hb (p.kCw hn hp) (fun i hi=>p.kCL q hs (hp i hi) (ht i hi))
  (fun i hi=>(hp i hi).small) hl hr
end hEU
end
end ahk.Geo
end
namespace ahk.Dual
/- IrisDualRoot -/
section
structure Step where
 g:ℕ
 v:ℕ
 y:ℕ
def Step.aaS(a:Step):Bool:=
 decide ((unit+gch 119700000 a.g)*unit≤a.v^2)
def Phase.gbZ(P:Phase)(g:ℕ):=gb1 (P.L₂*g)
def Phase.argument(P:Phase)(g h:ℕ):=
 khE (gch (gch g g) h) (P.gbZ g)
def Step.root(a:Step)(P:Phase)(h:ℕ):Bool:=
 decide (P.gbZ a.g=0∨(P.argument a.g h)^3*unit≤a.y^4)
def Step.top(a:Step)(P:Phase)(h:ℕ):ℕ:=
 if P.gbZ a.g=0 then 265*unit else
  min (265*unit) (gch 649064 (gch a.g h)+gch 167182 a.y)
variable{a:Step}{P:Phase}{z:Entry}{h t y:ℕ}
theorem Step.gbD(hv:a.aaS=true):
  1+val 119700000*val a.g≤(val a.v)^2:=by
 apply le_trans (add_le_add le_rfl (gbE _ _))
 rw[←val_unit, ←val_add]
 have h':=Nat.cast_le (α:=ℚ) |>.mpr (of_decide_eq_true hv)
 push_cast at h'
 have:=gck
 unfold val Certificate.rat
 field_simp
 push_cast
 linarith only[h']
theorem gb3(hv:t^3*unit≤y^4):(val t)^3≤(val y)^4:=by
 have h':=Nat.cast_le (α:=ℚ) |>.mpr hv
 push_cast at h'
 have:=gck
 unfold val Certificate.rat
 field_simp
 linarith only[h']
theorem Phase.gb0(P:Phase)(g:ℕ):
  val (P.gbZ g)≤a5d (P.L₂*val g):=
 gb2 (gcp _ _).ge
theorem Phase.ga4(P:Phase)(g h:ℕ)(hu:0<P.gbZ g):
  val g ^2*val h/a5d (P.L₂*val g)≤val (P.argument g h):=by
 have hn:=P.gb0 g
 apply(div_le_iff₀ ((val_pos hu).trans_le hn)).mpr
 apply le_trans _ (mul_le_mul_of_nonneg_left hn (gcn _))
 apply le_trans _ (ub0 _ hu)
 rw[sq]
 exact(mul_le_mul_of_nonneg_right (gbE _ _) (gcn _)).trans (gbE _ _)
theorem Step.d4F(hz:ps8 P z)(hb:P.gaZ z)
  (hg:z.G≤val a.g)(hh:z.J-z.G/2≤val h)
  (hu:a.root P h=true):z.N≤val (a.top P h):=by
 have hn:z.N≤val (265*unit):=by rw[gcq];norm_num;exact hz.limit
 unfold top
 split
 · exact hn
 rename_i he
 rw[val_min,val_add]
 refine le_min hn ?_
 have hp:0<P.gbZ a.g:=Nat.pos_of_ne_zero he
 have hx:=(val_pos hp).trans_le (P.gb0 _)
 have hy:=gb3 ((of_decide_eq_true hu).resolve_left he)
 have ht:(val a.g^2*val h/a5d (P.L₂*val a.g))^3≤val a.y^4:=
  (pow_le_pow_left₀ (div_nonneg (mul_nonneg (sq_nonneg _) (gcn _)) hx.le)
   (P.ga4 _ _ hp) _).trans hy
 apply le_trans (hb _ hg _ hh hx _ (gcn a.y) ht)
 rw[mul_assoc]
 exact add_le_add (timesUp₂ _ _ _) (gbE _ _)
theorem Step.uvM(hz:ps8 P z)(hb:P.gaZ z)
  (hg:z.G≤val a.g)(hh:z.J-z.G/2≤val h)
  (hu:a.root P h=true):bGG z (val 0) (val 0) (val (a.top P h)):=
 ⟨by simpa using hz.front,by simpa using hz.sww,d4F hz hb hg hh hu⟩
end
/- IrisDualProjected -/
section
def Phase.uvD(P:Phase)(W:aj0)(d c:ℕ):=
 P.ucX W.r (P.ucC W.r (gch 101000000 d) c)
variable{P:Phase}{W:aj0}{z:Entry}{a:Step}{c d g:ℕ}{D:ℚ→ℚ}
theorem Phase.gaY.bound(hp:0<P.C)(hi:W.gaT z)(hz:z.Basic)
  (hc:0<c)(hh:z.H≤val c)(hq:P.gaY z D)
  (hd:Active z (val W.r)→0<D (val W.r)∧D (val W.r)≤val d):
  val (P.uvD W d c)*z.N≤z.Q:=by
 apply Phase.gaW.kBB hp (hq _ hh) hz hi
 intro ht
 obtain⟨hl,hr⟩:=hd ht
 exact P.gbe W.r (mul_pos (val_pos (by decide)) hl)
  ((mul_le_mul_of_nonneg_left hr (gcn _)).trans (gbE _ _)) hc
theorem Phase.gaY.low(hp:0<P.C)(hi:W.gaT z)(hz:z.Basic)
  (hc:0<W.C)(hg:z.G≤val g)(hq:∀x≥z.G,P.gaY z (fun _=>gbL x)):
  val (P.uvD W (gbM g) W.C)*z.N≤z.Q:=
 (hq _ hg).bound hp hi hz hc hi.front (fun _=>⟨gbO _,gbN g⟩)
theorem Phase.gaY.high(hp:0<P.C)(hi:W.gaT z)(hz:z.Basic)
  (hc:0<W.H)(hh:z.H≤val W.H)
  (hg:z.G≤val g)(hx:0<val g)(hq:∀x≥z.G,P.gaY z (fun _=>jetDegree x)):
  val (P.uvD W (khD g) W.H)*z.N≤z.Q:=
 (hq _ hg).bound hp hi hz hc hh (fun _=>⟨gbC hx,gbB g⟩)
theorem Phase.ulF.bound(hp:0<P.C)(hi:W.gaT z)(hz:z.Basic)
  (hc:0<W.H)(hh:z.H≤val W.H)(hg:z.G≤val a.g)(hx:0<val a.g)
  (hv:a.aaS=true)(hq:P.ulF z):
  val (P.uvD W (up9 a.g W.r a.v) W.H)*z.N≤z.Q:=by
 apply(hq _ hg _ (gcn _) (Step.gbD hv)).bound hp hi hz hc hh
 intro ht
 have hr:0<W.r:=Nat.pos_of_ne_zero fun h=>
  ht.2.1.ne' (by rw[h,val_zero])
 exact⟨lt_of_lt_of_le (gbC hx) (le_max_left _ _),uqa _ _ hr⟩
theorem gbj{l b:ℕ}{x u:ℚ}(hl:val l≤x)
  (hv:x/2≤u)(hb:u≤val b):
  l≤2*b∧u-x/2≤val (b-l/2):=by
 constructor
 · apply val_le.mp
   rw[gcp]
   norm_num
   linarith only[hl,hv,hb]
 · rw[gco]
   apply le_max_of_le_right
   linarith only[hl,hb,m63 l]
end
section
open Certificate
/- IrisDualLow -/
section
def Score.low(s:Score)(P:Phase)(W:aj0)(l g:ℕ):Bool:=
 let u:=P.uqj g
 let q:=P.uvD W (gbM g) W.C
 s.direct P .base l u W.C 364898893 0 q &&
  (if l≤W.g then s.direct P .weak l u (min W.C W.h) (265*unit) 0 q else true) &&
  (if l≤2*W.H then s.direct P .front l u W.H (265*unit) 0 q else true)
variable{P:Phase}{W:aj0}{z:Entry}{p:Parameters}{w:Weights}
variable{l g n ρ:ℕ}
theorem Score.uvC(hp:0<P.C)(hi:W.gaT z)(hz:ps8 P z)
  (hc:0<W.C)(hl:val l≤z.G)(hg:z.G≤val g)(hcase:ulG z.family n ρ)
  (hb:∀x≥z.G,bGG z (P.gbQ x) (val ρ) (val n))
  (hq:∀x≥z.G,P.gaY z (fun _=>gbL x))
  (hs:(w.atTime p W.t).low P W l g=true):
  z.N≤w.charge p z:=by
 have hq':=Phase.gaY.low hp hi hz.toBasic hc hg hq
 have hb':=(hb _ hg).round hz.afs (P.uqk _) le_rfl
 unfold low at hs
 dsimp only at hs
 obtain⟨h₀₁,h₂⟩:=Bool.and_eq_true_iff.mp hs
 obtain⟨h₀,h₁⟩:=Bool.and_eq_true_iff.mp h₀₁
 have side:=fun h:l≤2*W.H=>by
  rw[ite_eq_left h] at h₂
  exact h₂
 generalize hf:z.family=f at hcase
 cases hcase with
 | medium=>
  have hG:z.G≤val W.g:=by simpa[Entry.g,hf,Family.gcl] using hi.g
  have hH:z.H≤val W.h:=by simpa[Entry.h,hf,Family.gcm] using hi.h
  rw[ite_eq_left (val_le.mp (hl.trans hG))] at h₁
  exact ulO hb' hz hf (by rw[val_min];exact le_min hi.front hH) hl hq' hi.right h₁
 | front=>
  have hH:z.H≤val W.H:=by simpa[Entry.sH,hf,Family.gce] using hi.H
  exact ulO hb' hz hf hH hl hq' hi.right (side (gbj hl hz.front hH).1)
 | cheap=>exact ulO hb' hz hf hi.front hl hq' hi.right h₀
end
/- IrisDualHigh -/
section
def Score.high(s:Score)(P:Phase)(W:aj0)(l:ℕ)(a:Step):Bool:=
 if l≤W.G∧l≤2*W.H then
  let h:=W.H-l/2
  let q:=P.uvD W (up9 a.g W.r a.v) W.H
  a.aaS && a.root P h &&
   s.direct P .full l (P.uqu a.g) W.H (265*unit) 0
    (P.uvD W (khD a.g) W.H) &&
   s.direct P .full l («over» unit (up6 a.g h)) W.H (265*unit) 0 q &&
   s.direct P .full l 0 W.H (a.top P h) 0 q
 else true
def Step.check(a:Step)(s:Score)(P:Phase)(W:aj0)(l:ℕ):=
 s.low P W l a.g && s.high P W l a
variable{P:Phase}{W:aj0}{z:Entry}{p:Parameters}{w:Weights}
variable{a:Step}{l:ℕ}
theorem bGG.round_zero{x:ℚ}{u:ℕ}(h:bGG z x 0 265)
  (hn:0≤z.N)(hu:val u≤x):bGG z (val u) (val 0) (val (265*unit)):=by
 have hr:bGG z x 0 (val (265*unit)):=by rw[gcq];norm_num;exact h
 exact hr.round hn hu val_zero.le
theorem Step.sound(hp:0<P.C)(hi:W.gaT z)(hz:ps8 P z)
  (hc:0<W.C)(hd:0<W.H)(hl:val l≤z.G)
  (hx:0<z.G)(hg:z.G≤val a.g)(hr:kBs P z)
  (hs:a.check (w.atTime p W.t) P W l=true):
  z.N≤w.charge p z:=by
 have hx':=hx.trans_le hg
 obtain⟨h₀,h₁⟩:=Bool.and_eq_true_iff.mp hs
 have high:=fun hf:z.family= .full=>by
  have hG:z.G≤val W.G:=by simpa[Entry.sG,hf,Family.gcc] using hi.G
  have hH:z.H≤val W.H:=by simpa[Entry.sH,hf,Family.gce] using hi.H
  have hJ:z.J≤val W.H:=by simpa[Entry.sJ,hf,Family.gcf] using hi.J
  obtain⟨hlt,hh⟩:=gbj hl hz.front hH
  have hj:=(gbj hl hz.sww hJ).2
  have hlg:=val_le.mp (hl.trans hG)
  rw[Score.high,ite_eq_left (And.intro hlg hlt)] at h₁
  simp only[Bool.and_eq_true] at h₁
  exact And.intro hH (And.intro hh (And.intro hj h₁))
 cases hr with
 | low hf hb hq=>exact Score.uvC hp hi hz hc hl hg hf hb hq h₀
 | proper hf hb hq=>
  obtain⟨hH,_,_,⟨⟨⟨_,hs⟩,_⟩,_⟩⟩:=high hf
  have hq':=Phase.gaY.high hp hi hz.toBasic hd hH hg hx' hq
  have hb':=(hb _ hg).round_zero hz.afs (P.uqv _)
  exact Score.ulO hb' hz hf hH hl hq' hi.right hs
 | graph hf hb hq=>
  obtain⟨hH,hh,_,⟨⟨⟨⟨hv,_⟩,_⟩,hs⟩,_⟩⟩:=high hf
  have hq':=Phase.ulF.bound hp hi hz.toBasic hd hH hg hx' hv hq
  have hb':=(hb _ hg _ hh).round_zero hz.afs (up8 _ hx')
  exact Score.ulO hb' hz hf hH hl hq' hi.right hs
 | dormant hf hb hq=>
  obtain⟨hH,_,hj,⟨⟨⟨⟨hv,hu⟩,_⟩,_⟩,hs⟩⟩:=high hf
  have hq':=Phase.ulF.bound hp hi hz.toBasic hd hH hg hx' hv hq
  have hb':=Step.uvM hz hb hg hj hu
  exact Score.ulO hb' hz hf hH hl hq' hi.right hs
end
end
section
open Certificate Finset
/- IrisDualPlan -/
section
structure dFH where
 size:ℕ
 step:ℕ→ Step
def dFH.left(S:dFH)(i:ℕ):=if i=0 then 15000000 else (S.step (i-1)).g
def dFH.check(S:dFH)(s:Score)(P:Phase)(W:aj0):Bool:=
 decide (0<S.size∧2*W.C≤(S.step (S.size-1)).g) &&
  hJ8 S.size fun i=>(S.step i).check s P W (S.left i)
structure a5l where
 atlas:Atlas
 row:ℕ→ℕ
 aha:ℕ→dFH
 w:Weights
def a5l.check(A:a5l)(k:ℕ)(P:Phase)(p:Parameters)(D:dQA):Bool:=
 decide (0<P.C) && A.w.free P &&
  hJ8 A.atlas.size fun i=>
   let W:=A.atlas.aEe i
   let s:=A.w.atTime p W.t
   decide (0<W.C∧0<W.H) && s.small P W && D.ga6 k s P W && (A.aha i).check s P W
def a5l.fits(A:a5l)(b:Bin)(n:ℕ):Bool:=
 A.atlas.covers b.table A.row && A.w.check b n
structure Bound(P:Phase) (p:Parameters) (D:dQA) (b:Bin) (n:ℕ):Prop where
 result:∀{ι:Type*} {I:Finset ι} {r:ι→Entry},
  b.table.Valid→ubM I r b.table→ubL p b r I →
  (∀i∈I,(r i).Basic)→(∀i∈I,Local P D (r i)) →
  (∑i∈I,(r i).N)≤val n
variable{P:Phase}{W:aj0}{z:Entry}{p:Parameters}{w:Weights}
variable{S:dFH}{A:a5l}{D:dQA}{b:Bin}{n:ℕ}
theorem dFH.cover(hs:0<S.size)(hl:val 15000000≤z.G)
  (hu:z.G≤val (S.step (S.size-1)).g):
  ∃i<S.size,val (S.left i)≤z.G∧z.G≤val (S.step i).g:=by
 by_contra! h
 have hh:∀i<S.size,val (S.step i).g<z.G:=by
  intro i
  induction i with
  | zero=>exact fun hi=>h _ hi hl
  | succ i ih=>
   intro hi
   exact h _ hi (by simpa[left] using (ih (Nat.lt_of_succ_lt hi)).le)
 exact(hh (S.size-1) (Nat.sub_lt hs (by decide))).not_ge hu
theorem dFH.sound(hp:0<P.C)(hi:W.gaT z)(hz:ps8 P z)
  (hc:0<W.C)(hd:0<W.H)(hl:val 15000000≤z.G)(hr:kBs P z)
  (hs:S.check (w.atTime p W.t) P W=true):
  z.N≤w.charge p z:=by
 obtain⟨hu,hv⟩:=Bool.and_eq_true_iff.mp hs
 obtain⟨h₀,h₁⟩:=of_decide_eq_true hu
 have hh:z.G≤val (2*W.C):=by
  rw[gcp]
  norm_num
  linarith only[hz.front,hi.front]
 obtain⟨i,hh',hl',hg⟩:=cover h₀ hl (hh.trans (val_le.mpr h₁))
 exact Step.sound hp hi hz hc hd hl' ((val_pos (by decide)).trans_le hl) hg hr
  (hJ9.mp hv i hh')
theorem a5l.bmq{k:ℕ}(hd:D.valid=true)(ha:A.check k P p D=true)
  {i:ℕ}(hi:i<A.atlas.size)(hw:(A.atlas.aEe i).gaT z)
  (hz:z.Basic)(hc:Local P D z)(hk:z.Q≤rat 200 k):
  z.N≤A.w.charge p z:=by
 obtain⟨h₀,h₁⟩:=Bool.and_eq_true_iff.mp ha
 obtain⟨hP,hF⟩:=Bool.and_eq_true_iff.mp h₀
 have hp:=of_decide_eq_true hP
 have hm:=hJ9.mp h₁ i hi
 simp only[Bool.and_eq_true,decide_eq_true_eq] at hm
 obtain⟨⟨⟨⟨hh,hj⟩,hs⟩,hx⟩,hl⟩:=hm
 cases hc with
 | free ht hf hq=>exact Weights.ulY hp hF ht hz hf hq
 | small hc hq=>exact Score.aSP hp hw hz hc hq hs
 | axis hc ha=>exact dQA.sound hp hd hw hc ha hk hx
 | linked hc hg ha=>exact dFH.sound hp hw hc hh hj hg ha hl
theorem a5l.sound{k:ℕ}(hd:D.valid=true)(ha:A.check k P p D=true)
  (hc:A.fits b n=true)(hk:b.upper≤k):Bound P p D b n:=by
 obtain⟨hc',hn⟩:=Bool.and_eq_true_iff.mp hc
 refine⟨?_⟩
 intro ι I r hv hu ht hz hl
 apply ht.bound (Weights.check.sound hn)
 intro z h
 obtain⟨i,hi,hw⟩:=Atlas.ubX hc' hv hu hz h
 refine bmq hd ha hi hw (hz z h) (hl z h) ?_
 have hq:=Finset.single_le_sum (f:=fun j=>(r j).Q)
  (fun j hj=>(hz j hj).charge) h
 exact hq.trans (ht.Q.trans ((hKl (by decide:0<200)).mpr hk))
end
/- IrisDualSource -/
section
structure Sources(κ:Type*) {ι:Type*} (p:Parameters) (P:Phase) (D:dQA)
  (I:Finset ι)(r:ι→Entry)(L:aeP (val p.mass))(Q:ℚ):Prop where
 basic:∀i∈I,(r i).Basic
 kBB:∀i∈I,Local P D (r i)
 total:(∑i∈I,(r i).Q)≤Q
 kCH:a6H L (val 250000) (val p.gap) (val 205000) Q
 sG:aeH.Source κ p.G L I (fun i=>(r i).sG) (fun i=>(r i).t) (fun i=>(r i).N)
 sH:aeH.Source κ p.H L I (fun i=>(r i).sH) (fun i=>(r i).t) (fun i=>(r i).N)
 sJ:aeH.Source κ p.H L I (fun i=>(r i).sJ) (fun i=>(r i).t) (fun i=>(r i).N)
 g:aeH.Source κ p.g L I (fun i=>(r i).g) (fun i=>(r i).t) (fun i=>(r i).N)
 h:aeH.Source κ p.h L I (fun i=>(r i).h) (fun i=>(r i).t) (fun i=>(r i).N)
 H:kBq L (val 250000) (val p.gap) (p.G.E*p.G.V) I
  (fun i=>(r i).H) (fun i=>(r i).t)
 J:kBq L (val 250000) (val p.gap) (p.G.E*p.G.V) I
  (fun i=>(r i).J) (fun i=>(r i).t)
universe u v
variable{κ:Type v}{ι:Type u}{p:Parameters}{P:Phase}{D:dQA}{I:Finset ι}
variable{r:ι→Entry}{L:aeP (val p.mass)}{Q:ℚ}{b:Bin}{n:ℕ}
theorem Sources.mass(h:Sources κ p P D I r L Q){f:ι→ℚ}(hf:∀i∈I,0≤f i):
  kBv I f (fun i=>(r i).t) (val 250000) (val 5310000):=
 ⟨hf,fun i hi=>(h.basic i hi).time,fun i hi=>(h.basic i hi).ubV⟩
theorem Sources.kBH(h:Sources κ p P D I r L Q)
  (hs:b.kBx L Q)(hv:Bin.Valid.{u,v,u,v,u,v,u,v,u} b p)(hd:Bound.{u} P p D b n):
  (∑i∈I,(r i).N)≤val n:=by
 have g:=hv.kBJ hs.2 h.g (h.mass h.g.nonneg)
 have h':=hv.kBK hs.2 h.h (h.mass h.h.nonneg)
 have H:=hv.kBy hs.2 h.H (h.mass h.H.nonneg)
 have J:=hv.kBy hs.2 h.J (h.mass h.J.nonneg)
 apply hd.result hv.aSW _ _ h.basic h.kBB
 · exact⟨hv.gcc hs.2 h.sG,hv.gce hs.2 h.sH,hv.gce hs.2 h.sJ,
    g.kBG,h'.kBG,H.kBG,J.kBG⟩
 · exact⟨h.total.trans hs.1,⟨g.moment₀,g.moment₁⟩,⟨h'.moment₀,h'.moment₁⟩,
    ⟨H.moment₀,H.moment₁⟩,⟨J.moment₀,J.moment₁⟩⟩
end
end
end ahk.Dual
/- IrisConfig -/
namespace ahk.Certificate.Data
def uvx:aeH:=
 ⟨3,(15803/1000),(92151602049024/682029720077824),(88024/21672),(355535099409357/166511162128375),11,
  (1266700866061/1000000000000000),(300/10000),Or.inl rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def uvI:hJJ:=⟨1000000000000000000000,4061646363971945367294,2135202798808468712164,2279444020102021958949,2228967857251052743192,1067553874214686212255,194109345346224428379,411026859625231792781⟩
theorem uvR:uvI.Valid uvx:=by
 constructor<;>norm_num[uvI,uvx,rat]
def uvy:aeH:=
 ⟨4,(15803/1000),(92151602049024/682029720077824),(88024/28896),(474046799212476/166511162128375),11,
  (1266700866061/1000000000000000),(303/10000),Or.inr rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def uvJ:hJJ:=⟨1000000000000000000000,3046234772978959025470,2135202798808468712164,2279444020102021958949,1253794419703717168046,1067553874214686212255,258812460461632571172,964639494536664273485⟩
theorem uvS:uvJ.Valid uvy:=by
 constructor<;>norm_num[uvJ,uvy,rat]
def uvz:aeH:=
 ⟨3,(15803/1000),(92151602049024/682029720077824),(95307986/24914673),(355535099409357/166511162128375),11,
  (1266700866061/1000000000000000),(300/10000),Or.inl rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def uvK:hJJ:=⟨1000000000000000000000,3825375753476676173915,2135202798808468712164,2279444020102021958949,1977187206247680438441,1067553874214686212255,194109345346224428379,411026859625231792781⟩
theorem uvT:uvK.Valid uvz:=by
 constructor<;>norm_num[uvK,uvz,rat]
def uvA:aeH:=
 ⟨4,(15803/1000),(92151602049024/682029720077824),(23087077759/7830325800),(474046799212476/166511162128375),11,
  (1266700866061/1000000000000000),(303/10000),Or.inr rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def uvL:hJJ:=⟨1000000000000000000000,2948418539494231517161,2135202798808468712164,2279444020102021958949,1174567166823450313580,1067553874214686212255,258812460461632571172,964639494536664273485⟩
theorem uvU:uvL.Valid uvA:=by
 constructor<;>norm_num[uvL,uvA,rat]
def uvt:aeH:=
 ⟨3,(404/27),(92151602049024/682029720077824),(88024/21672),(2693087907104/1332089297027),11,
  (1541308001784/1000000000000000),(300/10000),Or.inl rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def uvE:hJJ:=⟨1000000000000000000000,4061646363971945367294,2021702233562360076296,2166492579202104697145,2228967857251052743192,1071618037135278514589,183791112142032734209,918769384299768172090⟩
theorem uvN:uvE.Valid uvt:=by
 constructor<;>norm_num[uvE,uvt,rat]
def uvu:aeH:=
 ⟨4,(404/27),(92151602049024/682029720077824),(88024/28896),(10772351628416/3996267891081),11,
  (1541308001784/1000000000000000),(303/10000),Or.inr rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def uvF:hJJ:=⟨1000000000000000000000,3046234772978959025470,2021702233562360076296,2166492579202104697145,1253794419703717168046,1071618037135278514589,245054816189376978945,1222794468964840214463⟩
theorem uvO:uvF.Valid uvu:=by
 constructor<;>norm_num[uvF,uvu,rat]
def uvv:aeH:=
 ⟨3,(404/27),(92151602049024/682029720077824),(95307986/24914673),(2693087907104/1332089297027),11,
  (1541308001784/1000000000000000),(300/10000),Or.inl rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def uvG:hJJ:=⟨1000000000000000000000,3825375753476676173915,2021702233562360076296,2166492579202104697145,1977187206247680438441,1071618037135278514589,183791112142032734209,918769384299768172090⟩
theorem uvP:uvG.Valid uvv:=by
 constructor<;>norm_num[uvG,uvv,rat]
def uvw:aeH:=
 ⟨4,(404/27),(92151602049024/682029720077824),(23087077759/7830325800),(10772351628416/3996267891081),11,
  (1541308001784/1000000000000000),(303/10000),Or.inr rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def uvH:hJJ:=⟨1000000000000000000000,2948418539494231517161,2021702233562360076296,2166492579202104697145,1174567166823450313580,1071618037135278514589,245054816189376978945,1222794468964840214463⟩
theorem uvQ:uvH.Valid uvw:=by
 constructor<;>norm_num[uvH,uvw,rat]
end ahk.Certificate.Data
end
section
-- Adapted from the Koala 71.00 proof, with the residual coefficients retained.
section
open Finset
namespace ahk
namespace aeH
variable{ι κ:Type*}
def kCj(κ:Type*)(P:aeH)(I:Finset ι)(weight t N:ι→ℚ)(R v r₁ r₂:ℚ):Prop:=
 Profile P.dim R r₁ r₂ ∧
 ∃(K:Finset κ) (mult y:κ→ℚ) (order:κ→ι→ℚ),
  (∀j∈K,0≤ mult j∧P.kCi I weight N (order j) (y j)) ∧
  (∑j∈K,mult j*y j)≤1-r₁ ∧
  (∑i∈I,weight i*(max 0 (v-t i - ∑j∈K,mult j*order j i))^2)
   ≤ P.E*P.V*(r₁^2-r₂)
variable{P:aeH}{I:Finset ι}{weight t N:ι→ℚ}{W a T:ℚ}
theorem kCj.axa{R v r₁ r₂:ℚ}(h:kCj κ P I weight t N R v r₁ r₂):
  kCn κ P I weight t N R v:=⟨r₁,r₂,h⟩
theorem kCj.agu{R v r₁ r₂:ℚ}(F:kCj κ P I weight t N R v r₁ r₂)
  (H:kCo P W a T)
  (hw:∀i∈I,0≤weight i)(hm:W≤ ∑i∈I,weight i)
  (hprice:∀i∈I,P.f*weight i≤N i):
  (max 0 (v-mean I weight t-a*(1-r₁)))^2≤T^2*(r₁^2-r₂):=by
 obtain⟨hp,K,mult,deg,ord,hfactor,hdegree,hbill⟩:=F
 let ajE:=fun i=> ∑j∈K,mult j*ord j i
 let z:=mean I weight t+a*(1-r₁)
 have hM:=H.weight.trans_le hm
 have hStatic:=kCQ H hw hm hprice hfactor hdegree
 have hz:(∑i∈I,weight i*(t i+ajE i))≤(∑i∈I,weight i)*z:=by
  unfold z
  simp only[mul_add,sum_add_distrib,bbH hM]
  exact add_le_add_right hStatic _
 have hJ:=kCR (v:=v) (d:=v) le_rfl hw hz
 simp only[←sq, ←sub_sub,ajE] at hJ
 have ad3:=hJ.trans hbill
 have hT:=H.second.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
 have hT':=mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr hp.kCz)
 apply le_of_mul_le_mul_left _ hM
 unfold z at ad3
 rw[←sub_sub] at ad3
 apply(ad3.trans hT').trans_eq
 ring
end aeH
end ahk
end
section
section
noncomputable section
namespace ahk.aeH
open Finset
open scoped Classical
variable{ι κ:Type}{I J:Finset ι}{P:aeH}
variable{w N t:ι→ℚ}{x y v R:ℚ}
theorem kCj.inclusion{r₁ r₂:ℚ}(h:J⊆I)(hw:∀i∈I,i∉J→w i=0)
  (ha:P.kCj κ J.attach (fun i=>w i) (fun i=>t i) (fun i=>N i) R v r₁ r₂):
  P.kCj κ I w t N R v r₁ r₂:=by
 obtain⟨hp,S,m,y,a,hf,hz,hs⟩:=ha
 refine⟨hp,S,m,y,fun j=>kCC J (a j),
  fun j hj=>⟨(hf j hj).1,kCi.inclusion h hw (hf j hj).2⟩,hz,?_⟩
 rw[kCP h hw]
 simp only[kCD]
 exact hs
end ahk.aeH
end
end
section
noncomputable section
namespace baw.baA
section
open Finset MvPolynomial abk.Geometry
open scoped Classical
variable{σ K L τ F:Type} [Field K][Field L][Algebra K L][Field F][Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable{w:σ→ℕ}{s t:ℕ}
variable{f g:MvPolynomial σ K}{x y:MvPolynomial τ F}
variable{I:Ideal (MvPolynomial σ K)}{J:Ideal (MvPolynomial τ F)}
variable{δ:MvPolynomial σ K →ₐ[K] L}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{ρ:MvPolynomial σ K →+* MvPolynomial σ L}
variable[Fintype σ]{N:Net K σ}
variable{n b r:ℕ}
variable{c p:ℕ}{u:Finset σ}
variable[Fintype τ][Infinite F]{κ:Type} [Fintype κ]
variable{E:(Fin 3 ⊕ κ) ≃ τ}{D:Submodule F (MvPolynomial τ F)}
variable{ι:Type}{U:Finset ι}{J':ι→Ideal (MvPolynomial τ F)}
variable {m : ι → ℕ} {W «Z» count : ι → ℚ} {C : ℕ} {P : ahk.aeH}
variable{d:ℕ→ℕ}{R v:ℚ}{lim:κ→ℕ}
theorem kCB(p:fyv E lim (fyZ F π (N.V t)) (n+2) R d)
  (hh:kCq N π J' U P n C (fy4 E F lim) (d 0) W m)
  (hr:0<R)(ht:t≤N.T)(hv:v≤t/((C:ℚ)*88024))
  (hz : ∀ i ∈ U, (N.top ((J' i).comap π):ℚ)/((C:ℚ)*88024) ≤ «Z» i)
  (hf:∀f:A,Prime f→(∀x∈enlarge (fyZ F π (N.V t)),π f∣x) →
   P.kCi U W count (orders N π J' C f) (rate E (fy4 E F lim) n (d 0) (π f))):
  P.kCj ℕ U W «Z» count R v (ratio d 1) (ratio d 2) := by
 let D:=fy4 E F lim
 have hD:amg D:=p.d3a.good
 have hd:=p.d3a.dim_le
 have h₀:(0:ℚ)<d 0:=Nat.cast_pos.mpr (p.d3a.positive 0 (by omega))
 have hc:(0:ℚ)<C:=Nat.cast_pos.mpr hh.positive
 have hg:0<P.E:=lt_trans zero_lt_one P.agl
 have hV:=P.volume
 have hi:kCm D n:=p.second
 obtain⟨x,hx,hdiv,hprice,S,hS,hfee⟩:=separated E (m:=14448) (D:=88024) (by decide)
  p.d3a p.pos p.sub hi
 obtain⟨g,y,hg',he,hy⟩:=hh.direct.clear hx
 obtain⟨k,q,hq,hm,ho⟩:=kCE E N hh.direct hD hd hg'
 refine⟨p.gbX hh.size hr,range k,fun _=>1/88024,
  fun i=>rate E D n (d 0) (π (q i)),fun i=>orders N π J' C (q i),?_,?_,?_⟩
 · intro i h
   obtain⟨hq₁,hq₂⟩:=hq i (mem_range.mp h)
   exact⟨by norm_num,hf _ hq₁ (fun a ha=>(map_dvd π hq₂).trans (hy.trans (hdiv a ha)))⟩
 · have h:=hm.trans (kCJ E hD hd hx hy)
   exact kCK (q:=fun i=>agx E D (n+1) (π (q i))) h₀
    ((add_le_add h le_rfl).trans hprice)
 · have h:=kCF hD hh.dim_eq hh.distinct hh.fAl
    (fun i h=>kCs hg hV h₀ hc (hh.nonneg i h)) hh.weight hS ht hg' he
   exact kCN hg hV h₀ hc hh.nonneg
    (fun i h=>kCy hc (ho ((J' i).comap π)) hv (hz i h))
    (fun _ _=>le_max_left _ _) h hfee
end
section
open Finset abk.Geometry
open scoped Classical
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→hJd τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
variable{L:ι→Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable{lim:κ→ℕ}{ℓ:ι→ℚ}
variable[Infinite F]
theorem hJH.kCx(H:hJH N π (fy4 e F lim) Λ)(ht:t≤N.T)
  (p:fyv e lim (fyZ F π (N.V t)) 4 R d)
  (he : (t:ℚ)/Λ = a) (hu : «Z» < a) (hs : 0 < s) (hb : 0 ≤ B₀)
  (hn:∀i∈U, ∀k∈U,L i≤L k→i=k)
  (hh : ∀ i ∈ U, boa N π (fy4 e F lim) Λ (d 0) 4 (L i) (kCr «Z» B₀ (k i))
   (q i) (k i) (kCu a «Z» s (ℓ i)))
  (hk:∀i∈U,k i≤1)(hl:∀i∈U,0≤ℓ i)(hr:∀i∈U,ℓ i≤ahk.kCt s):
  p.four.kvr (a-«Z») s B₀ (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) := by
 have ha : (t:ℚ)/Λ = «Z»+(a-«Z») := by rw [he];ring
 have hh':=H.kCv (ℓ:=ℓ) (k:=k) (q:=q) ht p.d3a ha (sub_pos.mpr hu) hs hb hn
  (by simpa only[add_sub_cancel] using hh) hk hl hr
 rw[p.kCO (sub_pos.mpr hu) hb] at hh'
 exact hh'
end
end baw.baA
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open ahk.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:aeP μ}
variable{k l:ℕ}
local notation "unitC" => baw.avW.factor
section
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
variable{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
variable{Q:aeH}
namespace Lens
variable(l₀:Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance:Infinite (Param Ω ν):=Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{j₀:ℕ}{d₀:ℕ→ℕ}
theorem kCA(q:bbV N G C)(hs:kCp G C E)(hm:l₀.Compatible Q E)
  (p:fyv l₀.u l₀.lim (fyZ Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
  (ht:j₀≤N.T)(hx:0<x)(hbox:N.V j₀≤ba8 slots Ω 88021 28892 aEO)
  (hn:Set.InjOn M U₀)(hp:∀i,Parent (M i) (ax i))
  (hw:∀i∈U₀,w i=l₀.aav E (ax i) (M i))
  (hl:∀i∈U₀,l₀.h4A Q (M i))(hc:ido Q U₀ M count)
  (hz:∀i∈U₀,age N C (M i)≤t i):
  Q.kCj ℕ U₀ w t count x (j₀/unitC C) (ratio d₀ 1) (ratio d₀ 2):=by
 have h:=l₀.targets q hs hm hn hp hw
 rw[←l₀.volume_eq p] at h
 exact kCB p h.some hx ht le_rfl
  (by intro i hi;rw[l₀.center (hp i)];exact hz i hi)
  (fun _=>l₀.kCG q hs hm p hbox hp hl h.some hc)
structure kCl(l₀:Lens τ ι ν) (N:Net Ω (Fin 5)) (C:ℕ) (Q:aeH)
  {μ:ℚ}(rows:aeP μ){κ:Type}(U₀:Finset κ)(w t count:κ→ℚ):Prop where
 nonneg:∀i∈U₀,0≤w i
 time:∀i∈U₀,0≤t i
 agx:∀i∈U₀,Q.f*w i≤count i
 axa:∀I⊆U₀,0<(∑i∈I,w i)→ ∀i<rows.n,0<rows.R i →
  ∀(j:ℕ) (d:ℕ→ℕ),j≤N.T→(j:ℚ)/unitC C=rows.level i →
   fyv l₀.u l₀.lim (fyZ Fν l₀.π (N.V j)) (l₀.n+2) (rows.R i) d →
    Q.kCj ℕ I w t count (rows.R i) (rows.level i) (ratio d 1) (ratio d 2)
theorem kCl.source{l₀:Lens τ ι ν}(h:l₀.kCl N C Q rows U₀ w t count)
  (hF:Focus N l₀.π l₀.u l₀.lim (unitC C) (l₀.n+2) rows):
  Q.Source ℕ rows U₀ w t count:=by
 refine⟨h.nonneg,h.time,h.agx,?_⟩
 intro I hI hpos i hi hR
 obtain⟨j,d,hj,he,hd⟩:=hF.axa i hi hR
 exact(h.axa I hI hpos i hi hR j d hj he hd).axa
theorem kCM(q:bbV N G C)(hs:kCp G C E)(hm:l₀.Compatible Q E)
  (hbox:∀j,N.V j≤ba8 slots Ω 88021 28892 aEO)
  (hw:∀i∈U₀,0≤w i)(ht:∀i∈U₀,0≤t i)
  (hprice:∀i∈U₀,Q.f*w i≤count i)
  (hn:∀i∈U₀,w i≠0→ ∀j∈U₀,w j≠0→M i=M j→i=j)
  (hp:∀i∈U₀,w i≠0→ Parent (M i) (ax i)∧w i=l₀.aav E (ax i) (M i) ∧
   l₀.h4A Q (M i)∧age N C (M i)≤t i)
  (hc:ido Q U₀ M count):l₀.kCl N C Q rows U₀ w t count:=by
 refine⟨hw,ht,hprice,?_⟩
 intro I hI _ i hi hR
 intro j d hj he hd
 let J:=I.filter (fun k=>w k≠0)
 have hj':J⊆I:=filter_subset _ _
 have hU:=hj'.trans hI
 have hne (k:J):w k≠0:=(mem_filter.mp k.property).2
 have hp' (k:J):=hp k (hU k.property) (hne k)
 rw[←he]
 apply aeH.kCj.inclusion hj' (fun k hk hn=>by
  by_contra h;exact hn (mem_filter.mpr ⟨hk,h⟩))
 exact l₀.kCA (M:=fun k:J=>M k) (ax:=fun k=>ax k) q hs hm hd hj hR (hbox j)
  (fun k _ i _ h=>Subtype.ext (hn k (hU k.property) (hne k) i (hU i.property) (hne i) h))
  (fun k=>(hp' k).1) (fun k _=>(hp' k).2.1) (fun k _=>(hp' k).2.2.1)
  (hc.lift hU) (fun k _=>(hp' k).2.2.2)
end Lens
end
section
namespace hEU
variable(p:hEU)
variable{ι:Type}{U₀:Finset ι}{M:ι→Ideal R}
variable{f:ι→Bool}{t:ι→ℚ}{d₀:ι→ℕ}
local instance:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
def kCk(p:hEU)(N:Net Ω (Fin 5))(C:ℕ){μ:ℚ}
  (rows:aeP μ)(z s b Q:ℚ):Prop:=
 ∀i<rows.n,0<rows.R i→ ∀(j:ℕ) (d:ℕ→ℕ),j≤N.T →
  (j:ℚ)/unitC C=rows.level i →
  ∀hd:fyv fyS (adu p.o aEO) (fyZ (Generic 1) p.π (N.V j)) 4 (rows.R i) d,
   z<rows.level i→hd.four.kvr (rows.level i-z) s b Q
theorem kCk.kCH{p:hEU}{Q:ℚ}(q:p.kCk N C rows z s b Q)
  (hF:Focus N p.π fyS (adu p.o aEO) (unitC C) 4 rows):
  a6H rows z s b Q:=by
 intro i hi hr ht
 obtain⟨j,d,hj,he,hd⟩:=hF.axa i hi hr
 exact⟨hd.four,q i hi hr j d hj he hd ht⟩
theorem kCI(q:bbV N G C)(hs:kCp G C E)(hs':0<s)(hb:0≤b)
  (hF:Focus N p.π fyS (adu p.o aEO) (unitC C) 4 rows)
  (hn:∀i∈U₀, ∀j∈U₀,M i≤M j→i=j)
  (hp:∀i∈U₀,Child (M i) (d₀ i))
  (ht:∀i∈U₀,hHr N C (M i) (d₀ i) z s b (t i))
  (hl:∀i∈U₀,0≤t i)(hr:∀i∈U₀,t i≤kCt s):
  p.kCk N C rows z s b (∑i∈U₀,p.cfa E b (t i) (M i) (d₀ i)):=by
 intro i hi hR j d hj he hd hu
 refine hF.hE4.kCx (L:=fun i=>p.image (M i))
  (q:=fun i=>p.cost E (M i) (d₀ i)) (k:=d₀) (ℓ:=t) hj hd he hu hs' hb
  (p.kCw hn hp) ?_ (fun i hi=>(hp i hi).small) hl hr
 intro i hi
 rw[hd.volume]
 exact p.kCL q hs (hp i hi) (ht i hi) _
end hEU
end
end ahk.Geo
end
end
end
end
end
section
namespace ahk.aeH
open Finset
/-- The residual pair comes from one layer. The mode records the lens
used for the motion estimate, and the first pane supplies the pressure. -/
inductive Alignment{R:ℚ} (P:j3K R):ℕ→Residual3 R→ Prop
 | base (U:Residual3 R) (h:R≤ min 1 (4*P.r₁-3*U.r₁)*U.r₃):Alignment P 3 U
 | left:Alignment P 4 P.toResidual3
 | right (U:j3K R) (h:R≤ min 1 (1+4*P.r₁-4*U.r₁)*U.r₄):
   Alignment P 5 U.toResidual3
structure kBs(κ:Type*) (F:aeH) (mode:ℕ) {m:ℚ}
  (L:aeP m){ι:Type*}(I:Finset ι)(weight t N:ι→ℚ)(t₀ s b Q:ℚ):Prop where
 nonneg:∀i∈I,0≤weight i
 time:∀i∈I,0≤t i
 agx:∀i∈I,F.f*weight i≤N i
 axa:∀J⊆I,0<(∑i∈J,weight i)→ ∀i<L.n,0<L.R i →
  ∃(P:j3K (L.R i)) (U:Residual3 (L.R i)),
   (t₀<L.level i→ P.kvr (L.level i-t₀) s b Q) ∧
   P.r₁≤1-Certificate.kvt s*(L.level i-Certificate.kvs s) ∧
   Alignment P mode U ∧
   F.kCj κ J weight t N (L.R i) (L.level i) U.r₁ U.r₂
variable{ι κ:Type*}{F:aeH}{mode:ℕ}{m t₀ s b Q:ℚ}
variable{L:aeP m}{I:Finset ι}{weight t N:ι→ℚ}
theorem kBs.source(h:F.kBs κ mode L I weight t N t₀ s b Q):
  F.Source κ L I weight t N:=by
 refine⟨h.nonneg,h.time,h.agx,?_⟩
 intro J hJ hp i hi hR
 obtain⟨_,_,_,_,_,h⟩:=h.axa J hJ hp i hi hR
 exact h.axa
end ahk.aeH
namespace ahk.Dual
open Certificate Finset
structure kBt(κ:Type*) {ι:Type*} (p:Parameters) (P:Phase) (D:dQA)
  (I:Finset ι)(r:ι→Entry)(L:aeP (val p.mass))(Q:ℚ):Prop
  extends Sources κ p P D I r L Q where
 kBD:aeH.kBs κ p.G 3 L I (fun i=>(r i).sG) (fun i=>(r i).t) (fun i=>(r i).N)
  (val 250000) (val p.gap) (val 205000) Q
 kBE:aeH.kBs κ p.H 4 L I (fun i=>(r i).sH) (fun i=>(r i).t) (fun i=>(r i).N)
  (val 250000) (val p.gap) (val 205000) Q
 kBF:aeH.kBs κ p.H 5 L I (fun i=>(r i).sJ) (fun i=>(r i).t) (fun i=>(r i).N)
  (val 250000) (val p.gap) (val 205000) Q
 kBJ:aeH.kBs κ p.g 3 L I (fun i=>(r i).g) (fun i=>(r i).t) (fun i=>(r i).N)
  (val 250000) (val p.gap) (val 205000) Q
 kBK:aeH.kBs κ p.h 4 L I (fun i=>(r i).h) (fun i=>(r i).t) (fun i=>(r i).N)
  (val 250000) (val p.gap) (val 205000) Q
end ahk.Dual
noncomputable section
namespace ahk.Geo.hEU
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
local notation "unitC" => baw.avW.factor
local instance:Infinite (Generic 1):=
 Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
theorem kC3(p:hEU){N:Net Ω (Fin 5)}{C:ℕ}{μ:ℚ}{rows:aeP μ}
  {ι:Type}{U:Finset ι}{L:ι→Ideal (MvPolynomial (Fin 4) (Generic 1))}
  {q ℓ : ι → ℚ} {k : ι → ℕ} {«Z» s B₀ : ℚ}
  (hf:Focus N p.π fyS (adu p.o aEO) (unitC C) 4 rows)(hs:0<s)(hb:0≤B₀)
  (hn:∀i∈U, ∀j∈U,L i≤L j→i=j)
  (hh:∀i∈U, ∀a,boa N p.π p.D (unitC C) p.W 4 (L i)
   (kCr «Z» B₀ (k i)) (q i) (k i) (kCu a «Z» s (ℓ i)))
  (hk:∀i∈U,k i≤1)(hl:∀i∈U,0≤ℓ i)(hr:∀i∈U,ℓ i≤kCt s):
  p.kCk N C rows «Z» s B₀ (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) := by
 intro i hi hR j d hj he hd hu
 refine hf.hE4.kCx (L:=L) (q:=q) (k:=k) (ℓ:=ℓ) hj hd he hu hs hb hn ?_ hk hl hr
 intro j hj
 rw[hd.volume]
 exact hh j hj _
end ahk.Geo.hEU
end
end
section

end
section

end
section

end
section

end
section
-- Adapted from Sky002 and Sky034 with shared residual bounds in the row hypotheses.
namespace ahk.Certificate
open Finset
structure Bin.kBu(b:Bin) (p:Parameters) (Q:ℚ) (ι κ:Type*):Prop where
 aSW:b.table.Valid
 gcc:∀{I:Finset ι} {w t N:ι→ℚ}
  {L:aeP (rat 100000000 p.mass)},hJ7 L 1024 100000000 b.X →
  aeH.kBs κ p.G 3 L I w t N (rat 100000000 250000) (rat 100000000 p.gap)
   (rat 100000000 205000) Q →
  kBw I w t 100000000 b.table.size b.table.right b.table.G
 gce:∀{I:Finset ι} {w t N:ι→ℚ}
  {L:aeP (rat 100000000 p.mass)},hJ7 L 1024 100000000 b.X →
  aeH.kBs κ p.H 4 L I w t N (rat 100000000 250000) (rat 100000000 p.gap)
   (rat 100000000 205000) Q →
  kBw I w t 100000000 b.table.size b.table.right b.table.H
 gcf:∀{I:Finset ι} {w t N:ι→ℚ}
  {L:aeP (rat 100000000 p.mass)},hJ7 L 1024 100000000 b.X →
  aeH.kBs κ p.H 5 L I w t N (rat 100000000 250000) (rat 100000000 p.gap)
   (rat 100000000 205000) Q →
  kBw I w t 100000000 b.table.size b.table.right b.table.H
 kBJ:∀{I:Finset ι} {w t N:ι→ℚ}
  {L:aeP (rat 100000000 p.mass)},hJ7 L 1024 100000000 b.X →
  aeH.kBs κ p.g 3 L I w t N (rat 100000000 250000) (rat 100000000 p.gap)
   (rat 100000000 205000) Q →
  kBv I w t (rat 100000000 250000) (rat 100000000 5310000) →
  kBr I w t 100000000 b.table.size b.table.right b.table.g p.U₀ p.U₁
   (b.table.kBC 0) (b.table.kBC 1)
 kBK:∀{I:Finset ι} {w t N:ι→ℚ}
  {L:aeP (rat 100000000 p.mass)},hJ7 L 1024 100000000 b.X →
  aeH.kBs κ p.h 4 L I w t N (rat 100000000 250000) (rat 100000000 p.gap)
   (rat 100000000 205000) Q →
  kBv I w t (rat 100000000 250000) (rat 100000000 5310000) →
  kBr I w t 100000000 b.table.size b.table.right b.table.h p.kBA.U₀ p.kBA.U₁
   (b.table.kBC 2) (b.table.kBC 3)
 kBy:∀{I:Finset ι} {w t:ι→ℚ}
  {L:aeP (rat 100000000 p.mass)},hJ7 L 1024 100000000 b.X →
  kBq L (rat 100000000 250000) (rat 100000000 p.gap) (p.G.E*p.G.V) I w t →
  kBv I w t (rat 100000000 250000) (rat 100000000 5310000) →
  kBr I w t 100000000 b.table.size b.table.right b.table.B p.kBz.U₀ p.kBz.U₁
   (b.table.kBC 4) (b.table.kBC 5)
end ahk.Certificate
namespace ahk.Dual
open Certificate Finset
universe u v
variable{κ:Type v}{ι:Type u}{p:Parameters}{P:Phase}{D:dQA}{I:Finset ι}
variable{r:ι→Entry}{L:aeP (val p.mass)}{Q:ℚ}{b:Bin}{n:ℕ}
theorem kBt.nonneg(h:kBt κ p P D I r L Q):rat 200 0≤Q:=by
 rw[rat,Nat.cast_zero,zero_div]
 exact(sum_nonneg fun i hi=>(h.basic i hi).charge).trans h.total
theorem kBt.kBH(h:kBt κ p P D I r L Q)
  (hs:b.kBx L Q)(hv:b.kBu p Q ι κ)(hd:Bound.{u} P p D b n):
  (∑i∈I,(r i).N)≤val n:=by
 have g:=hv.kBJ hs.2 h.kBJ (h.toSources.mass h.g.nonneg)
 have h':=hv.kBK hs.2 h.kBK (h.toSources.mass h.h.nonneg)
 have H:=hv.kBy hs.2 h.H (h.toSources.mass h.H.nonneg)
 have J:=hv.kBy hs.2 h.J (h.toSources.mass h.J.nonneg)
 apply hd.result hv.aSW _ _ h.basic h.kBB
 · exact⟨hv.gcc hs.2 h.kBD,hv.gce hs.2 h.kBE,hv.gcf hs.2 h.kBF,
    g.kBG,h'.kBG,H.kBG,J.kBG⟩
 · exact⟨h.total.trans hs.1,⟨g.moment₀,g.moment₁⟩,⟨h'.moment₀,h'.moment₁⟩,
    ⟨H.moment₀,H.moment₁⟩,⟨J.moment₀,J.moment₁⟩⟩
end ahk.Dual
namespace ahk.Certificate
universe u v
theorem Bin.Valid.link{p:Parameters}{b:Bin}{ι:Type u}{κ:Type v}{Q:ℚ}
  (h:Bin.Valid.{u,v,u,v,u,v,u,v,u} b p):b.kBu p Q ι κ:=
 ⟨h.aSW,fun x g=>h.gcc x g.source,
  fun x g=>h.gce x g.source,fun x g=>h.gce x g.source,
  fun x g=>h.kBJ x g.source,fun x g=>h.kBK x g.source,h.kBy⟩
end ahk.Certificate
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- AtlasRecipe71 -/
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open ahk.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:aeP μ}
variable{k l:ℕ}
local notation "unitC" => baw.avW.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open ahk.Dual (Entry Family Phase dQA val)
open ahk.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:dQA}
variable{ρ:Entry}
section
def oaO:ℚ:=95307986/24914673
def hXd:ℚ:=88024/28896
def uwa:ℚ:=23087077759/7830325800
def uv9:ℚ:=val 6000000
def uv8:ℚ:=val 3030000
structure gd8(p:Parameters) (E:ℚ):Prop where
 gap:0<val p.gap
 G:kEv.Compatible p.G E
 H:∀l:hEU,l.lens.Compatible p.H E
 g:kEv.Compatible p.g E
 h:kEw.lens.Compatible p.h E
 sg:p.G.Y=h4z
 sh:p.H.Y=hXd
 wg:p.g.Y= oaO
 wh:p.h.Y=uwa
 fg:2*p.G.f≤uv9
 fg':2*p.g.f≤uv9
 fh:p.H.f≤uv8
 fh':p.h.f≤uv8
 L:p.G.L=11∧p.H.L=11∧p.g.L=11∧p.h.L=11
 A:p.H.A=p.G.A∧p.g.A=p.G.A∧p.h.A=p.G.A
open ahk.Certificate.Data
end
/- AtlasTier71 -/
section
def igA(family:Family)(P:Ideal R):Prop:=family= .base ∨
 ∃F d,baC P F d∧match family with
 | .full=>h4z≤ intrinsic F
 | .weak=>oaO≤ intrinsic F∧uwa≤kEw.rate F
 | .front=>hXd≤kEw.rate F
 | .back=>hXd≤kEI.rate F
 | .base=>True
theorem rTf:oaO≤h4z:=by norm_num[h4z,oaO]
theorem uv7:uwa≤hXd:=by norm_num[uwa,hXd]
theorem rTx{l:hEU}(ht:h4z≤ intrinsic F):hXd≤l.rate F:=by
 have he:hXd=3/4*h4z:=by norm_num[hXd,h4z]
 rw[he,hEU.rate]
 exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ht (by norm_num)) (by positivity)
theorem igA.sG{f:Family}(h:igA f P)(hc:gd8 p E)
  (hu:f.gcc):kEv.h4A p.G P:=by
 rcases h with rfl|⟨F,d,hF,h⟩
 · contradiction
 cases f<;>try contradiction
 exact⟨F,d,hF,by rw[hc.sg];exact h⟩
theorem igA.sH{f:Family}(h:igA f P)(hc:gd8 p E)
  (hu:f.gce):kEw.lens.h4A p.H P:=by
 rcases h with rfl|⟨F,d,hF,h⟩
 · contradiction
 cases f<;>try contradiction
 · exact⟨F,d,hF,by rw[hc.sh];exact rTx (l:=kEw) h⟩
 exact⟨F,d,hF,by rw[hc.sh];exact h⟩
theorem igA.sJ{f:Family}(h:igA f P)(hc:gd8 p E)
  (hu:f.gcf):kEI.lens.h4A p.H P:=by
 rcases h with rfl|⟨F,d,hF,h⟩
 · contradiction
 cases f<;>try contradiction
 · exact⟨F,d,hF,by rw[hc.sh];exact rTx (l:=kEI) h⟩
 exact⟨F,d,hF,by rw[hc.sh];exact h⟩
theorem igA.g{f:Family}(h:igA f P)(hc:gd8 p E)
  (hu:f.gcl):kEv.h4A p.g P:=by
 rcases h with rfl|⟨F,d,hF,h⟩
 · contradiction
 cases f<;>try contradiction
 · exact⟨F,d,hF,by rw[hc.wg];exact rTf.trans h⟩
 exact⟨F,d,hF,by rw[hc.wg];exact h.1⟩
theorem igA.h{f:Family}(h:igA f P)(hc:gd8 p E)
  (hu:f.gcm):kEw.lens.h4A p.h P:=by
 rcases h with rfl|⟨F,d,hF,h⟩
 · contradiction
 cases f<;>try contradiction
 · exact⟨F,d,hF,by rw[hc.wh];exact uv7.trans (rTx (l:=kEw) h)⟩
 · exact⟨F,d,hF,by rw[hc.wh];exact h.2⟩
 exact⟨F,d,hF,by rw[hc.wh];exact uv7.trans h⟩
end
/- AtlasClassify71 -/
section
theorem baC.hXe(h:baC P F d):
  intrinsic F=(2*14448^2/88024^2*bbh F +
   14448*(2*73576-14448)/88024^2*bbi F)/Dual.V:=by
 rw[intrinsic,owe,h.index,pvw]
 rfl
theorem bjr(F:R):kEw.rate F=3/4*intrinsic F+bbg F/(4*B):=by
 rw[hEU.rate,fy9]
 change 3/4*intrinsic F+(bbg F:ℚ)*88024/(4*((277199:ℕ)+1:ℚ))=_
 norm_num[B];ring
theorem rTu(F:R):kEI.rate F=3/4*intrinsic F+bbf F/(4*A):=by
 rw[hEU.rate,fy9]
 change 3/4*intrinsic F+(bbf F:ℚ)*88024/(4*((3611999:ℕ)+1:ℚ))=_
 norm_num[A];ring
theorem baC.full(h:baC P F d)
  (hc:2≤bbi F∨(1≤bbi F∧6≤bbh F)∨11≤bbh F):
  igA .full P:=by
 refine Or.inr ⟨F,d,h,?_⟩
 change h4z≤ intrinsic F
 rw[h.hXe,h4z,Dual.V]
 rcases hc with h₁|⟨h₁,h₂⟩|h₁
 · have:(2:ℚ)≤bbi F:=by exact_mod_cast h₁
   have hx:(1:ℚ)≤bbh F:=by
    have hle:bbi F≤bbh F:=by
     apply MvPolynomial.degreeOf_le_iff.mpr
     intro a ha
     apply le_trans _ (Finset.le_sup (f:=fsQ slots) ha)
     change a 1≤a 0+a 1+a 2
     omega
    exact_mod_cast (show 1≤bbh F by omega)
   linarith only[this,hx]
 · have:(1:ℚ)≤bbi F:=by exact_mod_cast h₁
   have hv:(6:ℚ)≤bbh F:=by exact_mod_cast h₂
   linarith only[this,hv]
 have:(11:ℚ)≤bbh F:=by exact_mod_cast h₁
 linarith only[this,Nat.cast_nonneg (α:=ℚ) (bbi F)]
theorem baC.weak(h:baC P F d)(hy:1≤bbi F)
  (hx:5≤bbh F)(hb:1≤bbg F):igA .weak P:=by
 have he:oaO≤ intrinsic F:=by
  rw[h.hXe,oaO,Dual.V]
  have hy':(1:ℚ)≤bbi F:=by exact_mod_cast hy
  have hx':(5:ℚ)≤bbh F:=by exact_mod_cast hx
  linarith only[hx',hy']
 refine Or.inr ⟨F,d,h,he,?_⟩
 rw[bjr]
 have hb':(1:ℚ)≤bbg F:=by exact_mod_cast hb
 unfold B uwa
 unfold oaO at he
 norm_num
 linarith only[hb',he]
theorem baC.front(h:baC P F d)(hy:1≤bbi F)
  (hx:(1≤bbh F∧18≤bbg F)∨(2≤bbh F∧14≤bbg F) ∨
   (3≤bbh F∧10≤bbg F)∨(4≤bbh F∧6≤bbg F)):
  igA .front P:=by
 refine Or.inr ⟨F,d,h,?_⟩
 change hXd≤kEw.rate F
 rw[bjr,h.hXe,hXd,B,Dual.V]
 have hy':(1:ℚ)≤bbi F:=by exact_mod_cast hy
 rcases hx with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
  have u:=Nat.cast_le (α:=ℚ) |>.mpr h₁ <;>
  have v:=Nat.cast_le (α:=ℚ) |>.mpr h₂<;>norm_num<;>push_cast at u v<;>linarith only[u,v,hy']
theorem baC.back(h:baC P F d)(ha:500≤bbf F):igA .back P:=by
 refine Or.inr ⟨F,d,h,?_⟩
 change hXd≤kEI.rate F
 rw[rTu,hXd,A]
 have ha':(500:ℚ)≤bbf F:=by exact_mod_cast ha
 norm_num
 linarith only[ha',oAW F]
end
section
variable{tab:aeP (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
/- AtlasSurvey71 -/
section
structure fAB(N:Net Ω (Fin 5)) (G C:ℕ) (E:ℚ) (p:Parameters)
  (tab:aeP (val p.mass)):Prop where
 weights:bbV N G C
 scale:kCp G C E
 kEH:gd8 p E
 box:∀j,N.V j≤ba8 slots Ω 88021 28892 aEO
 five:Focus N (AlgHom.id Ω R) slots aEO (unitC C) 5 tab
 base:Focus N (dIt slots Ω) fzd (adu fy2 aEO) (unitC C) 3 tab
 left:Focus N (dIt fza Ω) fyS (adu fy3 aEO) (unitC C) 4 tab
 right:Focus N (dIt fAI Ω) fyS (adu fAD aEO) (unitC C) 4 tab
 raw:∀i<tab.n, ∃j:ℕ,(j:ℚ)/unitC C=tab.level i ∧
  tab.R i≤6*(finrank Ω (N.V j):ℚ)/(92151602049024 * ∏u,((aEO u:ℚ)+1))
open abk.a5m abk.a5m.Orbit K1
open dZX.dZY (dZ1)
open ahk.Certificate.Data
variable{g:a5j}{w₀:K}{Γ:Finset K}{h a₁ b₁:ℕ}{U₁:Submodule a6C.L dZ1}
theorem hFy(d:aCO g w₀ Γ h U₁)(l:abn h a₁ b₁)
  (h':Pattern U₁ h tab)(hc:gd8 p ((a₁:ℚ)/b₁)):
  fAB (l.net g w₀ Γ) (3*h*a₁) (3*h*b₁) (a₁/b₁) p tab:=by
 have hb:=l.pos
 have ha:0<a₁:=hb.trans l.agl
 have hh:0<h:=by have:=l.low;omega
 refine⟨l.m2I g w₀ Γ,⟨by positivity,by positivity,?_⟩,hc,l.box g w₀ Γ,
  d.ptL l h',d.ptM l h',d.ptN l h',d.ptO l h',?_⟩
 · push_cast;field_simp
 intro i hi
 rw[h'.num] at hi
 refine⟨b₁*(i+1),l.level h' i,?_⟩
 rw[h'.rank]
 exact d.kEJ l hi
end
/- AtlasStaticPlace71 -/
section
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Certificate.Data
open dZX.dZY (dZ1)
variable{g:a5j}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule a6C.L dZ1}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open dRo.dTh (bdH)
open dRo.mvx (mvJ mvL mvM)
open bd8.dTf (mwv gfj)
open MvPolynomial (aeval eval support_rename_of_injective degreeOf_le_iff)
open baw.uvr
variable{Q:bdH}{H₀:Flow.Raw}
theorem Packet.presentation(pk:Packet g w₀ Γ h):
  ∃M:rR2, ∃D:Decode M Γ,M.gfZ=h∧D.scalar=g:=by
 obtain⟨r,B,V,F,a,hC,hR,he,_⟩:=pk
 have hd:∀z∈Γ,(g z).natDegree≤131071+h:=by
  intro z hz
  have hb:=hC.degree z hz
  omega
 exact⟨⟨h,r⟩,⟨g,hC.inj,hd,hR⟩,rfl,rfl⟩
theorem Flow.Lift.kag(h:Flow.Lift F H₀):H₀.support⊆F.support:=by
 have he:=h.small
 rwa[Flow.swn] at he
theorem Flow.Lift.four(h:Flow.Lift F H₀)(ht:degreeOf 4 F=0):
  ∃Q:bdH,rename Fin.castSucc Q=H₀:=by
 apply MvPolynomial.exists_rename_eq_of_vars_subset_range _ _ (Fin.castSucc_injective 4)
 intro i hi
 have hh:=MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi
 have hc:degreeOf i H₀≤degreeOf i F:=by
  rw[MvPolynomial.degreeOf_eq_sup,MvPolynomial.degreeOf_eq_sup];exact Finset.sup_mono h.kag
 fin_cases i
 · exact⟨0,rfl⟩
 · exact⟨1,rfl⟩
 · exact⟨2,rfl⟩
 · exact⟨3,rfl⟩
 exact(hh (Nat.eq_zero_of_le_zero (hc.trans ht.le))).elim
theorem Flow.Lift.rYz(q:Flow.Lift F H₀)(h:rename Fin.castSucc Q=H₀)
  (hd:bbh F≤d)(hw:degreeOf 2 F=0)(hs:degreeOf 3 F=0):
  mwv Q ((d,d,0,d),0):=by
 intro m hm
 have ht:mvJ m∈H₀.support:=by
  rw[←h,support_rename_of_injective (Fin.castSucc_injective 4)]
  exact mem_image.mpr ⟨m,hm,rfl⟩
 have hu:=q.kag ht
 have hj:fsQ slots (mvJ m)≤d:=(Finset.le_sup hu).trans hd
 have hy:mvJ m (2:Fin 4).castSucc≤0:=degreeOf_le_iff.mp hw.le _ hu
 have hv:mvJ m (3:Fin 4).castSucc≤0:=degreeOf_le_iff.mp hs.le _ hu
 change mvJ m (0:Fin 4).castSucc+mvJ m (1:Fin 4).castSucc +
  mvJ m (2:Fin 4).castSucc≤d at hj
 simp only[mvL] at hj hy hv
 simp only[gfj,Set.mem_ofPred_eq]
 omega
theorem rYx(H:bdH)(x:Fin 5→dVZ):
  eval x (rename Fin.castSucc H)=eval (x ∘ Fin.castSucc) H:=by
 have hh:(eval x).comp (rename Fin.castSucc:bdH →ₐ[dVZ] Flow.Raw).toRingHom =
   eval (x ∘ Fin.castSucc):=by
  ext<;>simp
 exact DFunLike.congr_fun hh H
theorem uv6(M:rR2)(D:Decode M Γ)(hd:D.scalar=g)
  (w₀ z:K)(hs:∀m∈Q.support,m 3=0):
  eval (rSa M D z) Q=eval (kfg g w₀ z) (rename Fin.castSucc Q):=by
 rw[rYx,MvPolynomial.eval_eq',MvPolynomial.eval_eq',←hd]
 refine sum_congr rfl fun m hm=> ?_
 congr 1
 refine Finset.prod_congr rfl fun i _=> ?_
 fin_cases i
 · rfl
 · rfl
 · rfl
 change _^m 3=_^m 3
 rw[hs m hm,pow_zero,pow_zero]
end
end
end ahk.Geo
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- AtlasStaticPlane71 -/
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open ahk.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:aeP μ}
variable{k l:ℕ}
local notation "unitC" => baw.avW.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open ahk.Dual (Entry Family Phase dQA val)
open ahk.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:dQA}
variable{ρ:Entry}
variable{tab:aeP (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Certificate.Data
open dZX.dZY (dZ1)
variable{g:a5j}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule a6C.L dZ1}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open dRo.dTh (bdH)
open dRo.mvx (mvJ mvL mvM)
open bd8.dTf (mwv gfj)
open MvPolynomial (aeval eval support_rename_of_injective degreeOf_le_iff)
open baw.uvr
variable{Q:bdH}{H₀:Flow.Raw}
theorem uwr(pk:Packet g w₀ Γ h)(ht:ujQ c h)(hs:Γ'⊆Γ)
  (hn:F≠0)(hw:degreeOf 2 F=0)(hf:Fixed F)(hd:bbh F<bb9)
  (hz:∀z∈Γ',aeval (point g w₀ z) F=0):
  (Γ'.card:ℚ)≤546500*(bbh F:ℚ)^2:=by
 obtain⟨H,q⟩:=Flow.h5o hn
 obtain⟨Q,hQ⟩:=q.four hf.2
 have he:Q≠0:=by intro hh;rw[hh,map_zero] at hQ;exact q.akE hQ.symm
 have hc:=q.rYz hQ le_rfl hw hf.1
 obtain⟨M,D,hm,hD⟩:=pk.presentation
 apply rSf M D (hm.symm ▸ ht.low) (hm.symm ▸ ht.high) hd he hc hs
 intro z h'
 rw[uv6 M D hD w₀ z (dRo.mCk.mDa hc),hQ]
 exact q.zeros _ _ _ (hz z h')
end ahk.Geo
end
noncomputable section
namespace ahk.Geo.Flow
set_option backward.isDefEq.respectTransparency false
open baw baw.baA abk.Geometry ahk.Height ahk.Dual MvPolynomial
section
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
/- IrisGeoStaticSlice -/
section
variable{C Z₀ J:Ideal R}{P:Phase}{s:K}
variable{G:a5j}{Γ t:Finset K}{h:ℕ}{m n:ℚ}
local notation "v" => MvPolynomial.X
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem uwh(c:Ω):v 3-MvPolynomial.C c∈S:=by
 rw[rOM]
 apply sub_mem (m7W _)
 rw[show MvPolynomial.C c=algebraMap Ω R c from rfl,Algebra.algebraMap_eq_smul_one]
 exact Submodule.smul_mem _ _ (m6V _).1
theorem sxo(hb:sr0 C m n)(h:Parent Z₀ false)(hf:gc9 Z₀)
  (hl:Z₀≤C)(hi:¬ gc9 C)(hz:On G s C Γ)(hr:Clear C G s Γ)
  (hn:Γ.Nonempty):
  ∃f:rQ7,st3 f≠0∧st3 f∈C ∧
   (bbh (st3 f):ℚ)≤mixed C [B₁,S]:=by
 obtain⟨z,hz'⟩:=hn
 let u:R:=v 3-MvPolynomial.C (point G s z 3)
 have hu:u∉C:=hb.seed _
 obtain⟨L,hL⟩:=gds hb.prime hu (show dim C=1+1 from hb.size)
 let e:=aeval (R:=Ω) (point G s z)
 obtain⟨J,hJ,hj⟩:=stg hL hb.prime hb.size hu (RingHom.ker_isPrime e)
  (fun _ hm=>hz z hz' _ hm) (by rw[RingHom.mem_ker];simp[e,u])
 obtain⟨hp,hc,he,hd⟩:=hL.has J hJ
 have hg:=hc hb.graph
 have hs:¬ gdy J 3:=fun hh=>hh _ he
 have hv:=hr J hp hd hc hs hg z hz' (fun _ hm=>hj hm)
 obtain⟨f,hn,hf',hw⟩:=svU hp hd hv
 have ha:=m7F hb.prime hb.size hu hp hd hc he
  (gdW (gdo 1 1)) rfl geD (uwh _)
 rw[geT hb.size.le geD (gdo ..)] at ha
 rw[←uvk h hf hb.prime hl hi hp hd hc hg hs] at hf'
 exact⟨f,hn,hf',hw.trans ha⟩
theorem uwq{h₀:ℕ}(hb:sr0 C m n)(h:Parent Z₀ false)(hf:gc9 Z₀)
  (hl:Z₀≤C)(hi:¬ gc9 C)(hz:On G s C Γ)(hr:Clear C G s Γ)
  (pk:Packet G s t h₀)(ht:ujQ P h₀)(hΓ:Γ⊆t)(hm:m≤20000):
  (Γ.card:ℚ)≤amx m*mixed C [B₂,S]:=by
 have hs:=gdr hb.size.le (gdo 2 2) geD
 have hm₀:=(hb.lower.trans hb.value).trans hb.order
 rcases Γ.eq_empty_or_nonempty with he|he
 · rw[he,Finset.card_empty,Nat.cast_zero,amx];positivity
 obtain⟨f,hn,he',hw⟩:=sxo hb h hf hl hi hz hr he
 have h₁:=hw.trans hb.jet
 have h₂:2*(bbh (st3 f):ℚ)≤mixed C [B₂,S]:=
  (mul_le_mul_of_nonneg_left hw (by norm_num:(0:ℚ)≤2)).trans
   (geM (gdW geD) hb.size.le)
 have hd:bbh (st3 f)<bb9:=by
  exact_mod_cast ((h₁.trans hm).trans_lt (show(20000:ℚ)<bb9 by norm_num[bb9]))
 apply(uwr pk ht hΓ hn (svV f 2 le_rfl)
  ⟨svV f 3 (by decide),svV f 4 (by decide)⟩ hd
  (fun z h'=>hz z h' _ he')).trans
 unfold amx
 linarith only[mul_le_mul h₁ h₂ (by positivity) hm₀]
end
/- IrisGeoDirectPayment -/
section
variable{C Z₀ J:Ideal R}{P:Phase}{s:K}{F:R}
variable{G:a5j}{Γ t:Finset K}{h d:ℕ}{k u l g η:ℚ}
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem ggC(h:Parent Z₀ false)(hf:gc9 Z₀)
  (hp:C.IsPrime)(hd:dim C=2)(hl:Z₀≤C)(he:geN∈C)
  (hs:¬ gdy C 3)(hz:On G s C Γ):
  (Γ.card:ℚ)≤mixed C [B₂,B₁]:=by
 have hi:gc9 C:=by
  by_contra hi
  have hh:=uvj h hf hp hl hi
  rw[stQ hp he hs,hd] at hh
  norm_num at hh
 obtain⟨c,hc⟩:=not_forall_not.mp hs
 have hv (z:K) (hx:z∈Γ):point G s z 3=c:=by
  have hh:=hz z hx _ hc
  simpa only[map_sub,aeval_X,aeval_C,sub_eq_zero,Algebra.algebraMap_self_apply] using hh
 have ht:Γ.card≤1:=Finset.card_le_one.mpr (fun x hx y hy=>
  npV G s ((hv x hx).trans (hv y hy).symm))
 have ht':(Γ.card:ℚ)≤1:=by exact_mod_cast ht
 linarith only[ht',hi.width hp hd,geM (gdW (gdo 1 1)) hd.le]
def ggn(Z₀:Ideal R)(F:R):=
 0<bbi F→ ∃Q N D,pud Z₀ F Q N D∧Q∉Z₀
theorem uwi(q:baC Z₀ F d)(hp:Parent Z₀ false)(hv:dim (ggH Z₀)=3)
  (hx:1≤bbh F)(ha:bbf F<bb9)(hb:1≤bbg F)
  (hg:a7k Z₀=g)(h₁:g≤3400)(hj:ggq Z₀≤300000)
  (h₂:(bbh F:ℚ)*ggq Z₀≤570000000)(hp':ggn Z₀ F)
  (pk:Packet G s t h)(ht:ujQ P h)(hc:Frame P η)(hΓ:Γ⊆t)
  (hz:On G s Z₀ Γ)(hr:Clear Z₀ G s Γ)
  (hf:dFG P (geE Z₀) (geF Z₀) g (bbh F) (bbi F) k u l):
  a5d k*Γ.card ≤
   row (bbh F) (bbi F) (m7Q F) k u l (amx (geE Z₀)) (geH Z₀):=by
 obtain⟨L,hL⟩:=gds hp.prime (ggA hp.dGM) (show dim Z₀=2+1 from hp.size)
 have hfee:=((ggy hp.size).trans hg).le
 have hd:=ggu hp.size
 have h₀:=(Nat.cast_nonneg _).trans (ggs q)
 have hpos:=hf.dSc hd (h₀.trans ((Dual.slope.gdq hd).trans hfee))
 have hpos':=(m7R k).trans hpos.2.2
 have hpos'':=(m7S k).trans hpos'
 have hw:0≤amx (geE Z₀):=mul_nonneg (by norm_num) (h₀.trans hd)
 have hm:=(ggr q hp.size (hg.le.trans h₁)).trans (show(3400:ℚ)/θ≤20000 by norm_num[θ])
 have hx':(1:ℚ)≤bbh F:=by exact_mod_cast hx
 have ha':0≤ m7Q F:=by unfold m7Q;positivity
 apply m7K hL hp.prime hp.size hp.dGM hz hx' (Nat.cast_nonneg _) ha'
  hpos.2.1 hpos'' hw
 intro C hC Γ' hsub h'
 obtain⟨hc',hl,he,hs⟩:=hL.has C hC
 have hvac:=m7U (k:=k) (y:=bbi F) hs.le hx' (Nat.cast_nonneg _) ha'
  hpos.2.1 hpos'' hw
 by_cases hs':gdy C 3
 · have hb':=ggB hL hp.prime hp.size hp.dGM hC hs'
    (le_refl _) (show mixed Z₀ [B₂,S,T]≤2*geE Z₀ by unfold geE;linarith) hd
   have hr':=hr.weaken hl hsub
   by_cases hi:gc9 C
   · have hu:=ggI q hp hv hj h₂ hc' hs hs' hl hi he hp'
     obtain⟨H,Q,b,hX,hY,hA⟩:=ggE q hp hl hb' (hg.le.trans h₁) ha hi hu
     exact b.charge h' pk ht (hsub.trans hΓ) hr' hc hfee hX hY hf hA hw
   have hu:=uwq hb' hp (ggF q hb) hl hi h' hr' pk ht (hsub.trans hΓ) hm
   exact((mul_le_mul_of_nonneg_left hu (m7S k)).trans
    (le_add_of_nonneg_left (mul_nonneg hpos'' (gdr hs.le (gdo ..) (gdo ..))))).trans hvac
 have hu:=ggC hp (ggF q hb) hc' hs hl he hs' h'
 exact((mul_le_mul hpos' hu (Nat.cast_nonneg _) hpos'').trans
  (le_add_of_nonneg_right (mul_nonneg (m7S k)
   (mul_nonneg hw (gdr hs.le (gdo ..) geD))))).trans hvac
end
/- IrisGeoRidge -/
section
variable{Z₀ J:Ideal R}{f:lI2}{a b:ℕ}
local notation "v" => MvPolynomial.X
structure mFh(Z₀ J:Ideal R):Prop where
 prime:J.IsPrime
 lHR:dim J=1
 parent:Z₀≤J
 graph:geN∈J
 seed:¬ gdy J 3
 value:¬ gdy J 0
 slope:¬ gdy J 1
def uwl(a b:Ω):lI2 →ₐ[Ω] Polynomial Ω:=
 aeval ![Polynomial.C a,Polynomial.C b,Polynomial.X]
theorem uwn(a b:Ω)(f:lI2):
  uwl a b (pderiv 2 f)=(uwl a b f).derivative:=by
 induction f using MvPolynomial.induction_on with
 | C c=>
  rw[pderiv_C,map_zero,uwl,aeval_C]
  exact(Polynomial.derivative_C).symm
 | add f g hf hg=>rw[map_add,map_add,hf,hg,map_add,map_add]
 | mul_X f i hf=>
  rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hf,
   map_mul,Polynomial.derivative_mul]
  have hh:uwl a b (pderiv 2 (v i))=(uwl a b (v i)).derivative:=by
   fin_cases i<;>simp[pderiv_X,uwl]
  rw[hh];ring
theorem mFh.arP(q:mFh Z₀ J):gdy J 2:=by
 obtain⟨i,hi⟩:=umG q.prime (by rw[q.lHR];decide)
 fin_cases i
 · exact(q.value hi).elim
 · exact(q.slope hi).elim
 · exact hi
 · exact(q.seed hi).elim
 exact(umo q.graph q.seed hi).elim
theorem mFh.cut(q:mFh Z₀ J)(hf:m7k Z₀ f b a):
  pderiv 2 f∈psN J:=by
 let:J.IsPrime:=q.prime
 let φ:=bb3 J
 have hφ (x:R):x∈J↔φ x=0:=by
  rw[←RingHom.mem_ker]
  exact Iff.of_eq (congrArg (fun I=>x∈I) (bb6 J).symm)
 obtain⟨u,hu⟩:=not_forall_not.mp q.value
 obtain⟨w,hw⟩:=not_forall_not.mp q.slope
 rw[hφ,map_sub,sub_eq_zero] at hu hw
 let ψ:=Polynomial.aeval (R:=Ω) (φ (v 2))
 have hh:φ.comp pxe=ψ.comp (uwl u w):=by
  ext i
  unfold ψ
  rw[AlgHom.comp_apply,pxe,rename_X,AlgHom.comp_apply,uwl,aeval_X]
  fin_cases i
  · change φ (v 0)=Polynomial.aeval _ (Polynomial.C u)
    rw[Polynomial.aeval_C]
    exact hu.trans (φ.commutes u)
  · change φ (v 1)=Polynomial.aeval _ (Polynomial.C w)
    rw[Polynomial.aeval_C]
    exact hw.trans (φ.commutes w)
  change φ (v 2)=Polynomial.aeval _ Polynomial.X
  rw[Polynomial.aeval_X]
 have he (g:lI2):g∈psN J↔uwl u w g=0:=by
  change pxe g∈J↔_
  rw[hφ,show φ (pxe g)=ψ (uwl u w g) from DFunLike.congr_fun hh g]
  exact⟨transcendental_iff.mp (gdC hφ q.arP) _,fun h=>by rw[h,map_zero]⟩
 rw[he,uwn,(he _).mp (q.parent hf.mem),map_zero]
end
end
/- IrisGeoRidgeArea -/
section
variable{Z₀ J:Ideal R}{f:lI2}{a b d:ℕ}{F:R}{W:Ideal lI2}
local notation "std" => standard (Fin 3) Ω
theorem nkz(f:lI2):bbh (pxe f)=f.totalDegree:=by
 rw[bbh,ggV,wt,totalDegree]
 apply Finset.sup_congr rfl
 intro m hm
 change m 0+m 1+m 2=m.degree
 rw[Finsupp.degree_eq_sum,Fin.sum_univ_succ,Fin.sum_univ_two]
 exact add_assoc _ _ _
theorem pxF(f:lI2):
  gc6.c θ*f.totalDegree≤owe slots (pxe f):=by
 rw[owe,pvw,←nkz,bbh]
 apply le_add_of_le_of_nonneg
 · exact le_of_eq (by norm_num[gc6.c,θ])
 positivity
theorem m7t(hf:m7k Z₀ f b a)(hi:0<hDJ Z₀):
  (f.totalDegree:ℚ)≤hDJ Z₀/gc6.c θ:=by
 have hp:0<b:=by
  by_contra! hb
  rw[hf.uu3,Nat.eq_zero_of_le_zero hb,Nat.cast_zero,zero_mul] at hi
  exact lt_irrefl _ hi
 apply(le_div_iff₀ (gc6.hGw Dual.slope)).mpr
 rw[mul_comm,hf.uu3]
 exact(pxF f).trans (le_mul_of_one_le_left (pvx ..) (by exact_mod_cast hp))
theorem m7u(hf:m7k Z₀ f b a)(q:baC Z₀ F d)(hb:1≤bbg F):
  0<degreeOf 2 f:=by
 by_contra! h₀
 have hw:degreeOf 2 (pxe f)=0:=by
  change degreeOf (rqG slots 2) (rename (rqG slots) f)=0
  rw[degreeOf_rename_of_injective nsx]
  exact Nat.eq_zero_of_le_zero h₀
 have hh:=syc 4 ((q.test _ hw).mp hf.mem) hf.prime.ne_zero
 rw[(nkx f).2] at hh
 exact(not_le_of_gt hb) hh
theorem sxl(hf:m7k Z₀ f b a)(hw:0<degreeOf 2 f)
  (hd:f.totalDegree<bb9):pderiv 2 f∉psN Z₀∧(pderiv 2 f).totalDegree≤f.totalDegree:=by
 have hn:pderiv 2 f≠0:=
  pderiv_ne_zero_of_natCast_ne_zero _ _ (nmx hw ((degreeOf_le_totalDegree _ _).trans_lt hd))
 have ht:=kfc hn
 rw[hf.equation,Ideal.mem_span_singleton]
 exact⟨fun h=>ht.not_ge (totalDegree_le_of_dvd_of_isDomain h hn),ht.le⟩
theorem rTH(hp:W.IsPrime)(hd:dim W=1):1≤mixed W [std]:=by
 have hh:=pta hp.ne_top (ptD (Fin 3) Ω) (ptC _ _)
 rw[deg,hd,List.replicate_succ,List.replicate_zero,mixed] at hh
 have ht:0<symbol W [std]:=by exact_mod_cast hh
 unfold mixed
 exact_mod_cast (show 1≤ symbol W [std] by omega)
theorem uwp(h:Parent Z₀ false)(hf:m7k Z₀ f b a):
  mixed (psN Z₀) [std,std]=f.totalDegree:=by
 have ht:=ifC (psN Z₀)
 have hd:dim (psN Z₀)=2:=h.jets
 have hn:f≠0:=fun e=>hf.prime.ne_zero (by rw[e,map_zero])
 rw[deg,hd,List.replicate_succ,List.replicate_succ,List.replicate_zero,hf.equation,
  affineDegree_span_singleton hn] at ht
 rw[hf.equation];exact ht
theorem sxj{L:List (Ideal lI2)}(h:Parent Z₀ false)(hf:m7k Z₀ f b a)
  (hL:Divisor (psN Z₀) (pderiv 2 f) 1 L)(ht:(pderiv 2 f).totalDegree≤f.totalDegree):
  (L.map (fun W=>mixed W [std])).sum≤(f.totalDegree:ℚ)^2:=by
 have hd:dim (psN Z₀)=2:=h.jets
 have hv:=ptD (Fin 3) Ω
 have hl:hEW [std]:=by simpa[hEW] using hv
 have hm:pderiv 2 f∈std^f.totalDegree:=by
  rw[rPD,mem_restrictTotalDegree];exact ht
 have hh:=hL.ptj [std] _ hl rfl (hv.pow _) hm
 rw[hJv hl hd.le hv,uwp h hf,←sq] at hh
 exact hh
end
/- IrisGeoRidgeCost -/
section
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{Z₀ J J':Ideal R}{f:lI2}{a b:ℕ}
variable{G:a5j}{s x y:K}{Γ t:Finset K}{h:ℕ}{P:Phase}
local notation "std" => standard (Fin 3) Ω
local notation "v" => MvPolynomial.X
def m7B(Z₀:Ideal R)(G:a5j)(s:K)(Γ:Finset K):Finset K:=
 Γ.filter (fun z=> ∃J,mFh Z₀ J∧sr8 G s J z)
def swz(Z₀:Ideal R)(G:a5j)(s:K)(Γ:Finset K)(W:Ideal lI2):Finset K:=
 Γ.filter (fun z=> ∃J,mFh Z₀ J∧sr8 G s J z∧psN J=W)
theorem m7l(Z₀:Ideal R)(G:a5j)(s:K)(Γ:Finset K):
  Clear Z₀ G s (Γ \ m7B Z₀ G s Γ):=by
 intro J hj hd hl hs he z hz ha
 by_contra! hn
 exact(Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1,J,
  ⟨hj,hd,hl,he,hs,hn.1,hn.2⟩,ha⟩)
theorem mFh.common(q:mFh Z₀ J)(hx:sr8 G s J x)(hy:sr8 G s J' y)
  (he:psN J=psN J'):point G s x 0=point G s y 0:=by
 obtain⟨c,hc⟩:=not_forall_not.mp q.value
 have hh:v 0-MvPolynomial.C c∈psN J:=by
  rw[psN,Ideal.mem_comap,map_sub,rename_X,rename_C];exact hc
 rw[he,psN,Ideal.mem_comap,map_sub,rename_X,rename_C] at hh
 have hv:=hx _ hc
 have hw:=hy _ hh
 simp only[map_sub,aeval_X,aeval_C,sub_eq_zero] at hv hw
 exact hv.trans hw.symm
theorem uwo(pk:Packet G s t h)(ht:ujQ P h)(hΓ:Γ⊆t)
  (Z₀:Ideal R)(W:Ideal lI2):(swz Z₀ G s Γ W).card≤1:=by
 obtain⟨r,B,V,F,a,hp,_⟩:=pk.input ht.low ht.high
 apply Finset.card_le_one.mpr
 intro x hx y hy
 obtain⟨hx₀,J,q,hx₁,hx₂⟩:=Finset.mem_filter.mp hx
 obtain⟨hy₀,J',_,hy₁,hy₂⟩:=Finset.mem_filter.mp hy
 have hh:=q.common hx₁ hy₁ (hx₂.trans hy₂.symm)
 exact ghP.Curve.qqQ hp ghP.Curve.value (hΓ hx₀) (hΓ hy₀)
  ((algebraMap dVZ Ω).injective hh)
theorem uwm(hp:Parent Z₀ false)(hf:m7k Z₀ f b a)
  (hw:0<degreeOf 2 f)(hd:f.totalDegree<bb9)
  (pk:Packet G s t h)(ht:ujQ P h)(hΓ:Γ⊆t):
  ((m7B Z₀ G s Γ).card:ℚ)≤(f.totalDegree:ℚ)^2:=by
 obtain⟨hn,hm⟩:=sxl hf hw hd
 have hd₀:dim (psN Z₀)=1+1:=hp.jets
 obtain⟨L,hL⟩:=gds (hp.prime.comap pxe) hn hd₀
 apply le_trans _ (sxj hp hf hL hm)
 rw[←one_mul ((m7B Z₀ G s Γ).card:ℚ)]
 apply su5 (f:=swz Z₀ G s Γ) _ zero_le_one
 · intro W hW
   obtain⟨hw,_,_,hd'⟩:=hL.has W hW
   rw[one_mul]
   exact le_trans (by exact_mod_cast uwo pk ht hΓ Z₀ W) (rTH hw hd')
 intro z hz
 obtain⟨hz',J,q,hj⟩:=Finset.mem_filter.mp hz
 have hi:=(stQ q.prime q.graph q.seed).trans q.lHR
 exact⟨psN J,hL.full _ (q.prime.comap pxe) (fun _ h=>q.parent h)
  (q.cut hf) hi,Finset.mem_filter.mpr ⟨hz',J,q,hj,rfl⟩⟩
theorem uwg(hp:Parent Z₀ false)(hf:m7k Z₀ f b a)
  (hw:0<degreeOf 2 f)(hi:0<hDJ Z₀)(hu:hDJ Z₀≤19000)
  (pk:Packet G s t h)(ht:ujQ P h)(hΓ:Γ⊆t):
  ∃Γ'⊆Γ,Clear Z₀ G s Γ' ∧
   (Γ.card:ℚ)≤(Γ':Finset K).card+(hDJ Z₀/gc6.c θ)^2:=by
 have hj:=m7t hf hi
 have hd:f.totalDegree<bb9:=by
  have he:=hj.trans (div_le_div_of_nonneg_right hu (gc6.hGw Dual.slope).le)
  exact_mod_cast he.trans_lt (show(19000:ℚ)/gc6.c θ<bb9 by norm_num[gc6.c,θ,bb9])
 have hh:=(uwm hp hf hw hd pk ht hΓ).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 2)
 refine⟨_,Finset.sdiff_subset,m7l Z₀ G s Γ,?_⟩
 have ha:m7B Z₀ G s Γ⊆Γ:=Finset.filter_subset _ _
 have he:=congrArg (Nat.cast (R:=ℚ)) (Finset.card_sdiff_add_card_eq_card ha)
 rw[Nat.cast_add] at he
 exact he.symm.le.trans (add_le_add (le_refl _) hh)
end
end ahk.Geo.Flow
end
/- IrisGeoDebit -/
section
namespace ahk.Geo
open ahk.Dual
def aDc(ρ:Entry):ℚ:=
 550000*(ρ.G/θ)^2+(ρ.I/gc6.c θ)^2+4*(ρ.R/gc6.c θ)^2 +
  12*(aae.p*ρ.I+ρ.R)/(2*Plane.a θ)+100000000*(ρ.G+ρ.H+ρ.J)
end ahk.Geo
end
section
noncomputable section
namespace baw.baA
open Finset abk.Geometry
open scoped Classical
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→hJd τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
variable{L:ι→Ideal (MvPolynomial τ F)}
variable[Infinite F]
variable{g:ℚ}
/- AtlasInside71 -/
section
omit [Fintype σ] [Fintype τ] [Infinite F] in
theorem uwj(hu:0<Λ)(N:Net K σ)(π:A →ₐ[K] B)(h:J≤P):
  height N π Λ P≤height N π Λ J:=
 div_le_div_of_nonneg_right (Nat.cast_le.mpr (N.anti (Ideal.comap_mono h))) hu.le
theorem hJH.inside(H:hJH N π D Λ)(hW:0<W)(hD:amg D)
  (hp:P.IsPrime)(hd:dim P=j)(hj:j≤n)(hdim:Fintype.card τ=n)
  (hn:∀i∈U, ∀k∈U,L i≤L k→i=k)
  (hh:∀i∈U,boa N π D Λ W n (L i) (z i) (q i) (k i) (low i))
  (hc:∀i∈U, ∃m:ℕ, ∃Q:pud N π (L i) n m,
   q i*W/Λ^(n-k i)*m≤deg (L i) D∧g≤Q.T.mass j P)
  (hh':∀i∈U, ∀u<n,k i≤u→z i≤low i (u+1))
  (hy:∀i∈U,low i n≤height N π Λ P)(ha:∀i∈U,z i≤a):
  (∑i∈U,arh a (z i) (low i) (q i) (k i) j)*W/Λ^(n-j)*g≤deg P D:=by
 choose m Q hm using fun i:U=>hc i i.property
 have hr:=hJW (U:=U.attach) (z:=fun i=>z i) (low:=fun i=>low i) Q H.unit hW hD H.cap
  (fun i _ k _ h=>Subtype.ext (hn i i.property k k.property h))
  (fun i _=>(hh i i.property).af6)
  (by
   intro i _ J hJ hlt hs
   rcases hs.lt_or_eq with hs|hs
   · exact(hh i i.property).depth J hJ hlt hs
   have he:=hJX (show(⊥ : Ideal B).IsPrime from inferInstance) hJ.ne_top bot_le
    (by rw[pwB,hdim,hs])
   rw[hs,←he]
   exact(hy i i.property).trans (uwj H.unit N π bot_le))
 have hu:hJG U.attach (fun i=>(Q i).T) D Λ W n
   (fun i=>z i) (fun i=>low i) (fun i=>q i) (fun i=>k i):=by
  refine⟨fun i _=>(hh i i.property).nonneg,?_,?_,fun i _=>hh' i i.property⟩
  · intro i _;rw[(Q i).center];exact(hh i i.property).size
  intro i _
  rw[(Q i).center]
  have ht:=(Q i).bound
  rw[(hh i i.property).size] at ht
  refine le_trans (mul_le_mul_of_nonneg_left ht ?_) (hm i).1
  exact div_nonneg (mul_nonneg (hh i i.property).nonneg hW.le) (pow_pos H.unit _).le
 rw[←Finset.sum_attach,Finset.sum_mul,div_eq_mul_inv,Finset.sum_mul,Finset.sum_mul]
 refine le_trans ?_ (hr.cut hp hd hj (hu.afn (fun i _=>ha i i.property)))
 apply sum_le_sum
 intro i hi
 rw[←div_eq_mul_inv]
 exact mul_le_mul_of_nonneg_left (hm i).2 (div_nonneg (mul_nonneg
  (hu.aN1 hi (ha i i.property) hj) hW.le) (pow_pos H.unit _).le)
end
/- AtlasSingle71 -/
section
theorem hJH.single(H:hJH N π D Λ)(hD:amg D)(hE:amg E)
  (hp:P.IsPrime)(hd:dim P=j+1)(hm:(0:ℚ)< m)
  (hg:0≤g)(hy:0≤x)(ha:a+x≤height N π Λ P)
  (hn:Set.InjOn L U)(hh:∀i∈U,dim (L i)=j)
  (hc:∀i∈U, ∃Q:pud N π (L i) n m,g≤Q.T.mass (j+1) P)
  (ht:∀i∈U,height N π Λ (L i)≤a)
  (he:∀i∈U,q i=deg (L i) E):
  (∑i∈U,q i)*x*Λ*g≤mixed P (D :: List.replicate j E)*m:=by
 choose Q hQ using fun i:U=>hc i i.property
 let t:=N.top (P.comap π)
 have hbound:=N.top_le (P.comap π)
 obtain⟨f,hf,h₀⟩:=N.witness hp le_rfl
 have hfi:π f∈ak5 N π t:=fyE F hf
 obtain⟨S,hS⟩:=gds hp h₀ hd
 have hsz:=fun I hI=>(hS.has I hI).2.2.2
 have htot:fee E S≤mixed P (D :: List.replicate j E):=by
  rw[ae4 hsz]
  exact hS.ptj _ D (hEW.replicate hE j) (List.length_replicate ..) hD (H.cap t hbound hfi)
 rw[←div_le_iff₀ hm,←Finset.sum_attach,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,
  div_eq_mul_inv,Finset.sum_mul]
 refine le_trans (collect (T:=fun i:U=>(Q i).T) (v:=fun i=>q i/(m:ℚ)) hE
  (fun I hI=>⟨(hS.has I hI).1,hsz I hI⟩) ?_ ?_ ?_ ?_) htot
 · intro i _
   rw[(Q i).center]
   exact hh i i.property
 · intro i _ k _ h
   dsimp only at h
   rw[(Q i).center,(Q k).center] at h
   exact Subtype.ext (hn i.property k.property h)
 · intro i _
   rw[(Q i).center]
   have hb:=(Q i).bound
   rw[hh i i.property] at hb
   rw[he i i.property]
   exact(mul_le_mul_of_nonneg_left hb (div_nonneg (rO6 hE _) hm.le)).trans
    (div_mul_cancel₀ _ hm.ne').le
 intro i _
 have hn':0≤q i:=by rw[he i i.property];exact rO6 hE _
 have hg':x*Λ≤((t-N.top ((L i).comap π):ℕ):ℚ):=by
  rw[←le_div_iff₀ H.unit]
  have hu:=hHA H.unit ha (ht i i.property)
  rw[add_sub_cancel_left] at hu
  exact hu
 have hb:=hS.kdA (Q i).T _ ((Q i).level _ hbound _ hfi)
 rw[show q i*x*Λ*g*(m:ℚ)⁻¹=q i/m*(x*Λ*g) by ring]
 exact mul_le_mul_of_nonneg_left ((mul_le_mul hg' (hQ i) hg (Nat.cast_nonneg _)).trans hb)
  (div_nonneg hn' hm.le)
end
end baw.baA
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open ahk.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:aeP μ}
variable{k l:ℕ}
local notation "unitC" => baw.avW.factor
/- AtlasFamily71 -/
section
namespace hEU
variable(p:hEU)
variable{ι:Type}{U₀:Finset ι}{M:ι→Ideal R}
variable{f:ι→Bool}{t:ι→ℚ}{d₀:ι→ℕ}
local instance:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
theorem rRT(hr:0≤r)(hk:k≤1):
  arh (z+r) (kCr z b k) (kCu (z+r) z s r) x k 2=share b k r x:=by
 interval_cases k<;>simp[arh,kCr,kCu,min_eq_right (show z≤z+r by linarith),share]
 <;>ring
theorem rRS:(0:ℚ)<p.W:=by
 rw[p.rRR]
 have:=p.β_pos
 have:=Dual.hHe
 positivity
theorem hFh(hs:kCp G C E)(axis:Bool):
  (0:ℚ)<rqh axis G C:=by
 have hc:(0:ℚ)<C:=Nat.cast_pos.mpr hs.pos
 have hg:=hs.aaS
 cases axis<;>simp only[rqh,Bool.false_eq_true,if_false,if_true,Nat.cast_mul,hs.ratio]<;>positivity
theorem inside(q:bbV N G C)(hs:kCp G C E)(hs':0≤ s)(hb:0≤b)
  (hr:0≤r)(hF:hJH N p.π p.D (unitC C))
  (hP:Parent P axis)(ha:z+r≤age N C P)
  (hn:∀i∈U₀, ∀j∈U₀,M i≤M j→i=j)
  (hp:∀i∈U₀,Child (M i) (d₀ i))
  (ht:∀i∈U₀,hHr N C (M i) (d₀ i) z s b r)
  (hh:∀i∈U₀,P≤M i):
  (∑i∈U₀,p.cfa E b r (M i) (d₀ i))≤p.a9j E axis P/(E*Dual.V):=by
 have hi:=p.ind hP.prime hP.dGM
 have hd:dim (p.image P)=2:=Nat.succ.inj ((p.dimension hP.prime hi).trans hP.size)
 have hz (i:ι):kCr z b (d₀ i)≤z:=by unfold kCr;split<;>linarith
 have he:=hF.inside (W:=p.W) (a:=z+r) (q:=fun i=>p.cost E (M i) (d₀ i)) (k:=d₀)
  (z:=fun i=>kCr z b (d₀ i)) (low:=fun _=>kCu (z+r) z s r)
  (g:=rqh axis G C) p.rRS (hFj ..) (p.prime hP.prime hi) hd
  (by decide) (Fintype.card_fin _) (p.kCw hn hp)
  (fun i h=>p.kCL q hs (hp i h) (ht i h) (z+r))
  (by
   intro i h
   obtain⟨Q,hQ⟩:=p.rRU q (hp i h)
   exact⟨_,Q,(p.rRY hs (hp i h)).le,p.rRX q hP (hp i h) (hh i h) hQ⟩)
  (by
   intro i h j hj _
   apply(hz i).trans
   interval_cases j<;>simp[kCu]<;>linarith)
  (by
   intro i h
   rw[p.rRW hP.prime hi]
   exact ha) (fun i _=>(hz i).trans (by linarith))
 have hfix:(∑i∈U₀,arh (z+r) (kCr z b (d₀ i)) (kCu (z+r) z s r)
   (p.cost E (M i) (d₀ i)) (d₀ i) 2)= ∑i∈U₀,p.cfa E b r (M i) (d₀ i):=
  sum_congr rfl (fun i h=>rRT hr (hp i h).small)
 rw[hfix,←p.rRZ hs hP] at he
 exact(le_of_mul_le_mul_right ((div_le_div_iff_of_pos_right (pow_pos hs.fac 2)).mp
  (le_of_mul_le_mul_right he (hFh hs axis))) p.rRS)
end hEU
end
section
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open ahk.Dual (Entry Family Phase dQA val)
open ahk.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:dQA}
variable{ρ:Entry}
variable{tab:aeP (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
/- AtlasStated71 -/
section
def akE(I:Finset κ)(M:κ→Ideal R):=I.filter fun i=>M i≠ ⊥
structure uwb(N:Net Ω (Fin 5)) (C:ℕ) (E s:ℚ)
  (P:Ideal R)(axis:Bool)(ρ:Entry):Prop where
 basic:ρ.Basic
 zero:P= ⊥ → ρ.family= .base∧ρ.G=0∧ρ.H=0∧ρ.J=0
 parent:P≠ ⊥ → Parent P axis
 a4b:P≠ ⊥ → lGN N C P (val 250000) s ρ.t
 degree:P≠ ⊥ → ρ.G=kEv.aav E axis P
 height:P≠ ⊥ → ρ.H=kEw.a9j E axis P
 reverse:P≠ ⊥ → ρ.J=kEI.a9j E axis P
 front:ρ.G/2≤ρ.H
 uwk:ρ.family≠ .base→uv9*ρ.H≤ρ.N∧uv8*ρ.J≤ρ.N
 kind:igA ρ.family P
structure azl(N:Net Ω (Fin 5)) (C:ℕ) (E s:ℚ)
  (U₀:Finset κ)(M:κ→Ideal R)(ax:κ→Bool)(u:κ→Entry):Prop where
 has:∀i∈U₀,uwb N C E s (M i) (ax i) (u i)
 inj:Set.InjOn M (akE U₀ M)
theorem rex{S₀:ℚ}(h:kBq rows z s S₀ B₀ w t)
  (he:∀i∈B₀,w i=count i)(hz:∀i∈U₀,i∉B₀→count i=0)
  (hn:∀i∈U₀,0≤count i):kBq rows z s S₀ U₀ count t:=by
 refine⟨hn,h.start,h.gap,?_⟩
 intro I hI hm i hi hr ht
 have hsum (g:κ→ℚ):(∑j∈I ∩ B₀,w j*g j)= ∑j∈I,count j*g j:=by
  refine Eq.trans (sum_congr rfl (g:=fun j=>count j*g j) (fun j hj=> ?_)) ?_
  · rw[he j (mem_inter.mp hj).2]
  exact sum_subset inter_subset_left (by
   intro j hj hn'
   rw[hz j (hI hj) (fun h=>hn' (mem_inter.mpr ⟨hj,h⟩)),zero_mul])
 have hw:0 < ∑j∈I ∩ B₀,w j:=by
  have he':=hsum (fun _=>1)
  simp only[mul_one] at he'
  rwa[he']
 obtain⟨P,hP⟩:=h.axa _ inter_subset_right hw i hi hr ht
 refine⟨P,?_⟩
 unfold oA8 at *
 rw[hsum] at hP
 exact hP
theorem azl.kBy(h:azl N C E (val p.gap) U₀ M ax u)
  (ss:fAB N G C E p tab)(l:hEU)
  (hF:Focus N l.π fyS (adu l.o aEO) (unitC C) 4 tab)
  (hw:∀i∈U₀,0≤w i)
  (ha:∀i∈U₀,M i≠ ⊥ → w i=l.a9j E (ax i) (M i))
  (hz:∀i∈U₀,M i= ⊥ → w i=0):
  kBq tab (val 250000) (val p.gap) (p.G.E*p.G.V) U₀ w (fun i=>(u i).t):=by
 rw[ss.kEH.G.agl,ss.kEH.G.volume]
 have hp (i) (hi:i∈akE U₀ M):=h.has i (mem_filter.mp hi).1
 have hn (i) (hi:i∈akE U₀ M):M i≠ ⊥ := (mem_filter.mp hi).2
 have hc:=l.kBy (f:=ax) (t:=fun i=>(u i).t) ss.weights ss.scale (Dual.gcn _)
  ss.kEH.gap hF h.inj (fun i hi=>(hp i hi).parent (hn i hi))
  (fun i hi=>(hp i hi).a4b (hn i hi)) (fun i hi=>(hp i hi).basic.time)
 refine rex hc (fun i hi=>(ha i (mem_filter.mp hi).1 (hn i hi)).symm) ?_ hw
 exact fun i hi h'=>hz i hi (by by_contra hn;exact h' (mem_filter.mpr ⟨hi,hn⟩))
end
/- AtlasSurfaceN71 -/
section
local instance:Infinite (Generic 2):=Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
theorem hEX.rQi(hj:hEX J):
  deg (J.map (dIt slots Ω)) c8c=hFx J:=by
 have hd:=hE9 slots hj.prime (hFg hj.dGM)
 rw[hj.size,Fintype.card_fin] at hd
 rw[deg,show dim (J.map (dIt slots Ω))=0 by omega,List.replicate_zero]
 exact(hFi hj.prime hj.dGM (l:=[]) (by simp[hEW]) hj.size.le).symm
theorem hE7(hs:kCp G C E)(h:
  x*r*unitC C*rqh axis G C≤88024*a7k P*((C*C*G:ℕ):ℚ)):
  x*r≤akY axis E*a7k P:=by
 have hc:(0:ℚ)<C:=Nat.cast_pos.mpr hs.pos
 have hm:=hEU.hFh hs axis
 apply le_of_mul_le_mul_right _ (show 0<unitC C*rqh axis G C from mul_pos hs.fac hm)
 rw[←mul_assoc]
 refine h.trans_eq ?_
 push_cast
 rw[hs.ratio,baw.avW.factor]
 linear_combination -(88024*C*a7k P)*hs.mass axis
theorem fAB.uws(ss:fAB N G C E p tab)
  (hp:Parent P axis)(hj:hEX J)(h₀:0≤r)(ht:z+r≤age N C P)
  (hu:age N C J≤z)(he:P≤J):
  hFx J*r≤akY axis E*a7k P:=by
 let π:=dIt slots Ω
 have hP:=kEv.prime hp
 have hdim:dim (P.map π)=0+1:=kEv.dim_eq hp
 have hp':=kEv.center hp
 have hJ:=hFc slots hj.prime (hFg hj.dGM)
 have hd:=hE9 slots hj.prime (hFg hj.dGM)
 rw[hj.size,Fintype.card_fin] at hd
 have hc:dim (J.map π)=0:=by unfold π;omega
 have ht':z+r≤height N π (unitC C) (P.map π):=by
  change z+r≤height N kEv.π _ (kEv.image P)
  rw[height,hp'];exact ht
 have hu':height N π (unitC C) (J.map π)≤z:=by
  rw[height,show(J.map π).comap π=J from hJ.2];exact hu
 have q:=ss.weights
 have hx:=q.two (restricted slots Ω) hJ.1 (by rw[hJ.2];exact hj.asH)
  (by rw[hJ.2,hj.size];decide) (r:=2) (n:=3) (by rw[hJ.2,hj.size];exact congrArg (·+2) hc) rfl
 rw[hJ.2,hj.size,show 3-2=1 by decide,pow_one] at hx
 obtain⟨Q,hQ⟩:=hx
 have hr:=hQ (P.map π) hP (Ideal.map_mono he)
  (by change dim ((kEv.image P).comap kEv.π)=_;rw[hp',hp.size,hdim]) (by omega)
 change ∀a,hES ((kEv.image P).comap kEv.π) N.w
  (dim (P.map π)+2) a→(a:ℚ)≤Q.T.mass (dim (P.map π)) (P.map π) at hr
 rw[hp',hdim] at hr
 have hm:=hr _ (q.floor hp)
 have hG:(0:ℚ)<G:=ss.scale.ratio.symm ▸ mul_pos ss.scale.aaS (Nat.cast_pos.mpr ss.scale.pos)
 have hC:=q.pos
 have h:=ss.base.hE4.single (U:=univ (α:=Unit)) (L:=fun _=>J.map π) (q:=fun _=>hFx J)
  (m:=C*C*G) (E:=c8c) (n:=3) (hFj ..) (hFj ..)
  hP hdim (by push_cast;positivity) (hEU.hFh ss.scale axis).le h₀ ht'
  (fun _ _ _ _ _=>Subsingleton.elim ..) (fun _ _=>hc) (fun _ _=>⟨Q,hm⟩)
  (fun _ _=>hu') (fun _ _=>hj.rQi.symm)
 have h':=rQi hp
 rw[deg,show dim (P.map (dIt slots Ω))=0+1 from hdim] at h'
 apply hE7 ss.scale
 simpa only[sum_const,card_univ,Fintype.card_unit,one_smul,List.replicate_zero] using
  h.trans_eq (congrArg (fun x:ℚ=>x*((C*C*G:ℕ):ℚ)) h')
end
end
end ahk.Geo
end
end
noncomputable section
namespace baw.baA
open Finset MvPolynomial abk.Geometry
open scoped Classical
variable{σ K L:Type} [Field K][Field L][Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "Gm" => MvPolynomial σ L
variable{w:σ→ℕ}{s t n b p q:ℕ}{x:σ→K}
variable{f g:MvPolynomial σ K}{d a:σ →₀ ℕ}
variable{I:Ideal (MvPolynomial σ K)}{δ:MvPolynomial σ K →ₐ[K] L}
variable{u v:Finset σ}{i:σ}
variable{J H:Ideal (MvPolynomial σ K)}{α β:(σ →₀ ℕ)→ℕ}{D W k m R r D' W':ℕ}
variable{τ F:Type} [Field F][Algebra K F]
local notation "B" => MvPolynomial τ F
variable{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{P Q:Ideal (MvPolynomial τ F)}
variable{ρ:MvPolynomial σ K →+* MvPolynomial σ L}
variable{y z:MvPolynomial τ F}
variable{α' β':(τ →₀ ℕ)→ℕ}
/- AtlasAmplify71 -/
section
theorem uwd(h:R*D<r*(D'+1))(hq:r*(D+m)<q):
  (q*R/r+1)*D+m<q*(D'+1):=by
 apply Nat.lt_of_mul_lt_mul_left (a:=r)
 calc
  _=(r*(q*R/r))*D+r*(D+m):=by ring
  _<(q*R)*D+q:=Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)) hq
  _=q*(R*D+1):=by ring
  _≤q*(r*(D'+1)):=Nat.mul_le_mul_left _ h
  _=_:=by ring
theorem uwc(hp:1<p)(ha:R*D<r*(D'+1))(hb:R*W<r*(W'+1))
  (m:ℕ):∃n k:ℕ,(p^n-1)*R<k*r∧k*D+m<p^n*(D'+1)∧k*W+m<p^n*(W'+1):=by
 have hr:0<r:=Nat.pos_of_ne_zero fun h=>by rw[h,zero_mul] at ha;omega
 obtain⟨n,hn⟩:=pow_unbounded_of_one_lt (max (r*(D+m)) (r*(W+m))) hp
 refine⟨n,p^n*R/r+1,?_,uwd ha ((le_max_left _ _).trans_lt hn),
  uwd hb ((le_max_right _ _).trans_lt hn)⟩
 apply lt_of_le_of_lt (Nat.mul_le_mul_right R (Nat.sub_le _ _))
 exact(Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)
theorem uwt(hz:IsUnit g)(α:(σ →₀ ℕ)→ℕ)(f:A):wt α (f*g)≤wt α f:=by
 obtain⟨c,_,rfl⟩:=MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hz
 apply Finset.sup_le
 intro a ha
 rw[mem_support_iff,mul_comm,coeff_C_mul] at ha
 exact le_sup (f:=α) (mem_support_iff.mpr (right_ne_zero_of_mul ha))
theorem Restriction.mVY(hπ:Restriction π)(hq:0<q)(x:B):
  ∃a b:A,π a=x*(π b)^q∧IsUnit (π b):=by
 obtain⟨a,b,he,hu⟩:=hπ.2 x
 refine⟨a*b^(q-1),b,?_,hu⟩
 rw[map_mul,he,map_pow,mul_assoc,←pow_succ',Nat.sub_add_cancel hq]
variable[Fintype σ][IsAlgClosed K][Fact p.Prime][CharP K p]
variable{ι:Type} [Fintype ι][Fintype τ]
variable{e:(τ ⊕ ι) ≃ σ}
local notation "π₀" => dIt e K
local notation "F₀" => Param K ι
theorem a6K.bound(hw:∀i,0<w i)(h:a6K δ w u)
  (hd:u.card=dim (RingHom.ker δ))
  (ha:∀a b,α' (a+b)=α' a+α' b)(hb:∀a b,β' (a+b)=β' a+β' b)
  {P:Ideal (MvPolynomial τ (Param K ι))}
  (hc:umJ (dIt e K).toRingHom (branch δ w) P)
  (hl:(p^n-1)*∑i∈uᶜ,w i<t)
  (hf:covered α' β' D W (unC (dIt e K).toRingHom (branch δ w) hc t) (π₀ (f^(p^n))))
  (hα:D<p^n*(D'+1))(hβ:W<p^n*(W'+1)):
  ∃z b:A,f*b-z∈RingHom.ker δ∧IsUnit (π₀ b) ∧
   wt α' (π₀ z)≤D'∧wt β' (π₀ z)≤W':=by
 obtain⟨x,hx,hu,hv⟩:=hf
 obtain⟨a,b,he,hh⟩:=(restricted e K).mVY (pow_pos (Fact.out:Nat.Prime p).pos n) x
 have ho:dZ2 w (umM δ) (original L ((f*b)^(p^n)-a)) t:=by
  apply uus (restricted e K) hw hc
  rw[map_sub,mul_pow,map_mul,map_pow (dIt e K) b,he,←sub_mul]
  exact Ideal.mul_mem_right _ _ hx
 have hd₁:=(uwt (hh.pow (p^n)) α' x).trans hu
 have hd₂:=(uwt (hh.pow (p^n)) β' x).trans hv
 rw[←he,uoY] at hd₁ hd₂
 have ke:∀d a,keep e (d+a)=keep e d+keep e a:=by intros;ext;simp
 obtain⟨z,hz,h₁,h₂⟩:=h.extract hw hd
  (α:=fun d=>α' (keep e d)) (β:=fun d=>β' (keep e d))
  (fun a b=>by rw[ke,ha]) (fun a b=>by rw[ke,hb]) ho hl
  (hd₁.trans_lt hα) (hd₂.trans_lt hβ)
 exact⟨z,b,hz,hh,by rwa[uoY],by rwa[uoY]⟩
end
/- AtlasCartier71 -/
section
variable[Fintype σ][IsAlgClosed K][Fact p.Prime][CharP K p]
variable{ι:Type} [Fintype ι][Fintype τ]
variable{e:(τ ⊕ ι) ≃ σ}
local notation "π₀" => dIt e K
local notation "F₀" => Param K ι
variable{N:Net K σ}
omit [Fintype σ] [Fintype τ] [Fintype ι] [Fact p.Prime] [IsAlgClosed K] [CharP K p] in
theorem Restriction.covered(hπ:Restriction π)
  (h:∀f:A, ∃z b:A,f*b-z∈P.comap π∧IsUnit (π b) ∧
   wt α' (π z)≤D'∧wt β' (π z)≤W') (x:B):covered α' β' D' W' P x:=by
 obtain⟨f,b,he,hb⟩:=hπ.2 x
 obtain⟨z,c,hz,hc,h₁,h₂⟩:=h f
 obtain⟨a,ha⟩:∃a:B,(π b*π c)*a=1:=isUnit_iff_exists_inv.mp (hb.mul hc)
 have hu:IsUnit a:=isUnit_iff_exists_inv.mpr ⟨_,(mul_comm _ _).trans ha⟩
 refine⟨π z*a,?_,(uwt hu _ _).trans h₁,(uwt hu _ _).trans h₂⟩
 have hh:=P.mul_mem_right a (show π (f*c-z)∈P from hz)
 rw[map_sub,map_mul,he,sub_mul,mul_assoc x,mul_assoc x,ha,mul_one] at hh
 exact hh
theorem Net.hHx(N:Net K σ)(hv:N.Valid p)(ht:t≤N.T)
  (ha:∀a b,α' (a+b)=α' a+α' b)(hb:∀a b,β' (a+b)=β' a+β' b)
  (hs:∀f∈N.V t,wt α' (π₀ f)≤D∧wt β' (π₀ f)≤W)
  {P:Ideal (MvPolynomial τ (Param K ι))}(hp:P.IsPrime)(h₀:dim P=0)
  (he:RingHom.ker δ=P.comap π₀)
  (h:a6K δ N.w u)(hd:u.card=dim (RingHom.ker δ))
  (hi:∀M:Ideal A,M.IsPrime→M<RingHom.ker δ→t≤N.top M)
  (hα:(∑i∈uᶜ,N.w i)*D<(t-N.top (RingHom.ker δ))*(D'+1))
  (hβ:(∑i∈uᶜ,N.w i)*W<(t-N.top (RingHom.ker δ))*(W'+1))
  (x:MvPolynomial τ F₀):covered α' β' D' W' P x:=by
 let:CharP L p:=charP_of_injective_algebraMap (algebraMap K L).injective p
 have hπ:=restricted e K
 have hc:=hπ.aeX N.bound hp he
 have hh:=N.uuN hπ (P:=P) (t:=t) (by rwa[←he])
 obtain⟨m,hm⟩:=uup ha hb (D:=D) (W:=W) (by rintro _ ⟨f,hf,rfl⟩;exact hs f hf) hp h₀ hh
 obtain⟨n,k,hk,hu,hw⟩:=uwc (Fact.out:Nat.Prime p).one_lt hα hβ m
 let l:=k*(t-N.top (RingHom.ker δ))
 have hl:=sup_le (uuv hc (N.uuu hc hv ht) k) (uut hc l)
 apply hπ.covered _ x
 rw[←he]
 intro f
 apply h.bound N.bound hd ha hb hc hk _ hu hw
 obtain⟨z,hz,h₁,h₂⟩:=hm k l (π₀ (f^(p^n)))
 exact⟨z,hl hz,h₁,h₂⟩
end
end baw.baA
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open MvPolynomial (aeval)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{J:Ideal R}{N:Net Ω (Fin 5)}{G C d w j:ℕ}
variable{g:a5j}{b:K}{Γ:Finset K}{h a e:ℕ}
variable{E:Type} [Field E][Algebra Ω E][Algebra (Generic 2) E][IsScalarTower Ω (Generic 2) E]
variable{f:R →ₐ[Ω] E}
/- AtlasCartFrame71 -/
section
abbrev hHq:=MvPolynomial (Fin 3) (Generic 2)
abbrev uwe(f:R →ₐ[Ω] E):=aeval (R:=Generic 2)
  ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2)]
theorem qqI.akz(hf:qqI J f)(x:R):uwe f (dIt slots Ω x)=f x:=by
 have he:((uwe f).restrictScalars Ω).comp (dIt slots Ω)=f:=by
  ext i:1
  rw[AlgHom.comp_apply,AlgHom.restrictScalars_apply]
  obtain⟨i,rfl⟩:=slots.surjective i
  cases i with
  | inl i=>
   rw[tTz,uwe,MvPolynomial.aeval_X]
   fin_cases i<;>rfl
  | inr i=>
   change uwe f (dIt slots Ω (swV slots Ω i))=f (swV slots Ω i)
   rw[tTA,AlgHom.commutes,hf.seed]
 exact DFunLike.congr_fun he x
theorem qqI.hHC(hf:qqI J f)
  (hc:∀x:hHq,covered (fsQ fzd) (fsP fzd) d w
    (J.map (dIt slots Ω)) x):
  Submodule.span (Generic 2) (f '' (frame d w:Set R))= ⊤ := by
 let U:=Submodule.span (Generic 2) (f '' (frame d w:Set R))
 have hl:fyZ (Generic 2) (dIt slots Ω) (frame d w) ≤
   U.comap (uwe f).toLinearMap:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨y,hy,rfl⟩
  change uwe f (dIt slots Ω y)∈U
  rw[hf.akz]
  exact Submodule.subset_span ⟨y,hy,rfl⟩
 rw[frame,fyw.hHY] at hl
 refine top_unique (fun y _=> ?_)
 obtain⟨x,rfl⟩:=hf.full y
 obtain⟨z,hz,h₁,h₂⟩:=hc x
 have hk:uwe f x=uwe f z:=by
  rw[Height.mbN slots hf.acv hf.akz,RingHom.mem_ker,map_sub,sub_eq_zero] at hz
  exact hz
 change uwe f x∈U
 rw[hk]
 exact hl ((ba9 fzd).mpr ⟨h₁,h₂,fun i=>Fin.elim0 i⟩)
theorem uwf{σ K L:Type} [Field K][Field L][Algebra K L]
  [Fintype σ] [dec:DecidableEq σ]{δ:MvPolynomial σ K →ₐ[K] L}{u:Finset σ}{w:σ→ℕ}
  {i:σ}{f:MvPolynomial σ K}(S:a6K δ w u)(hw:∀j,0<w j)
  (hf:f∈RingHom.ker δ)(h₁:MvPolynomial.pderiv i f∉RingHom.ker δ)
  (h₂:∀j∉u,MvPolynomial.pderiv j f=0):a6K δ w (u.erase i):=by
 have he:dec=(fun _ _=>Classical.propDecidable _):=Subsingleton.elim _ _
 rw[he];exact S.remove hw hf h₁ h₂
theorem hEX.hHG(hJ:hEX J)(q:bbV N G C):
  letI:=hJ.prime
  ∃u,a6K (bb3 J) N.w u∧u.card=dim (RingHom.ker (bb3 J)) ∧
   ∑i∈uᶜ,N.w i≤G+2*C:=by
 let:=hJ.prime
 have hc:bb5.card=3:=by simp[bb5]
 have hd:dim (RingHom.ker (bb3 J))=2:=by rw[bb6,hJ.size]
 obtain⟨f,hf,i,hi,h₁,h₂⟩:=unw bb9 (RingHom.ker_isPrime (bb3 J)) bb5
  (by rw[hd,hc];decide)
 refine⟨_,uwf (q.solves hJ.prime hJ.asH) N.bound hf h₁ h₂,?_,?_⟩
 · rw[hd,card_erase_of_mem hi,hc]
 have hs:(bb5.erase i)ᶜ=insert i ({3,4}:Finset (Fin 5)):=by
  ext k
  simp[bb5]
  grind
 rw[hs,sum_insert (by simp[bb5] at hi;simp;grind),sum_pair (by decide),q.first,q.second]
 have:=q.high i
 omega
end
/- AtlasCartReading71 -/
section
variable{D:ℚ}
theorem hHv{r B:ℕ}(hB:0<B)(hD:1≤D)
  (hc:(B:ℚ)*88024≤(r:ℚ)*D):
  ∃d w:ℕ,1≤d∧(d:ℚ)≤D∧88024*(w:ℚ)≤28896*D ∧
  B*88021<r*(d+1)∧B*28892<r*(w+1):=by
 have hr:0<(r:ℚ):=by
  by_contra! hn
  have:0<(B:ℚ):=by exact_mod_cast hB
  linarith only[hc,this,mul_nonpos_of_nonpos_of_nonneg hn (by linarith:0≤D)]
 refine⟨⌊D⌋₊,⌊28896*D/88024⌋₊,Nat.le_floor (by simpa using hD),
  Nat.floor_le (by linarith),?_,?_,?_⟩
 · have h:=Nat.floor_le (show 0≤28896*D/88024 by linarith)
   linarith only[h]
 · have h:=mul_lt_mul_of_pos_left (Nat.lt_floor_add_one D) hr
   have hu:(B:ℚ)*88021<(r:ℚ)*(⌊D⌋₊+1:ℚ):=by linarith only[h,hc,Nat.cast_nonneg (α:=ℚ) B]
   exact_mod_cast hu
 · have h:=mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (28896*D/88024)) hr
   have hu:(B:ℚ)*28892<(r:ℚ)*(⌊28896*D/88024⌋₊+1:ℚ):=by
    linarith only[h,hc,Nat.cast_nonneg (α:=ℚ) B]
   exact_mod_cast hu
theorem hEX.h5B(hJ:hEX J)(q:bbV N G C)(ht:j≤N.T)
  (hs:N.V j≤ba8 slots Ω 88021 28892 aEO)
  (hi:∀M:Ideal R,M.IsPrime→M<J→j≤N.top M)
  (hα:(G+2*C)*88021<(j-N.top J)*(d+1))
  (hβ:(G+2*C)*28892<(j-N.top J)*(w+1)):
  ∀x:hHq,covered (fsQ fzd) (fsP fzd) d w (J.map (dIt slots Ω)) x:=by
 let:=hJ.prime
 obtain⟨u,hu,hd,hc⟩:=hJ.hHG q
 have de:(instDecidableEqFin 5)=(fun _ _=>Classical.propDecidable _):=Subsingleton.elim _ _
 rw[de] at hc
 obtain⟨hp,he⟩:=hFc slots hJ.prime (hFg hJ.dGM)
 have h₀:=Height.hHE slots hJ.prime (hFg hJ.dGM) (by simp[hJ.size])
 have hδ:RingHom.ker (bb3 J)=(J.map (dIt slots Ω)).comap (dIt slots Ω):=by
  rw[bb6,he]
 refine N.hHx q.valid ht (bcs fzd) (bcr fzd) (D:=88021) (W:=28892)
  ?_ hp h₀ hδ hu hd ?_ ?_ ?_
 · intro f hf
   have hz:=(ba9 fzd).mp (fyw.fto hs (fyF (Generic 2) (dIt slots Ω) hf))
   exact⟨hz.1,hz.2.1⟩
 · rwa[bb6]
 · rw[bb6]
   exact(Nat.mul_le_mul_right _ hc).trans_lt hα
 · rw[bb6]
   exact(Nat.mul_le_mul_right _ hc).trans_lt hβ
theorem hEX.uk9(hJ:hEX J)(q:bbV N G C)(ht:j≤N.T)
  (hs:N.V j≤ba8 slots Ω 88021 28892 aEO)
  (hi:∀M:Ideal R,M.IsPrime→M<J→j≤N.top M)
  (hD:1≤D)(hc:((G+2*C:ℕ):ℚ)*88024≤((j-N.top J:ℕ):ℚ)*D):
  hHs J D:=by
 have hB:0<G+2*C:=by have:=q.pos;omega
 obtain⟨d,w,h₁,hd,hw,hα,hβ⟩:=hHv hB hD hc
 exact⟨fun _ _ _ _ _ _ _ hf=>
  ⟨d,w,h₁,hd,hw,hf.hHC (hJ.h5B q ht hs hi hα hβ)⟩⟩
end
end ahk.Geo
end
end
end
section
noncomputable section
namespace abk.rGM
open MvPolynomial Finset Matrix Geometry aj0
open scoped Classical
variable{K σ ι:Type*} [Field K]{e d k n m:ℕ}{T:Finset ι}{v c:ι→K}
variable{a:σ→K}{p:ι→MvPolynomial σ K}
variable{B:MvPolynomial σ K}{G:ℕ→MvPolynomial σ K}{w:σ→ℕ}
section
def twist(k:ℕ)(v:ι→K)(p:ι→MvPolynomial σ K):=fun x=>C (v x^k)*p x
theorem aef(i j:Fin e):
  raw e T v (twist k v p) i j =
  raw (e+k) T v p ⟨i.val,by omega⟩ ⟨j.val+k,by omega⟩:=by
 simp only[raw,of_apply,twist,pow_add,map_mul,mul_assoc]
def lo(e k i:ℕ):=row (e-k) (i-k)
def hi(e k j:ℕ):=col (e-k) j
def mat(d e k:ℕ)(T:Finset ι)(v c:ι→K)(B:MvPolynomial σ K)
  (G:ℕ→MvPolynomial σ K):=
 Matrix.of fun i j:Fin e=>entry d T v c B G i.val (j.val+k) (lo e k i.val+hi e k j.val)
theorem span(hk:k≤e):
  (∑i:Fin e,lo e k i.val) + ∑j:Fin e,hi e k j.val=j4M (e-k):=by
 unfold j4M
 rw[Fin.sum_univ_eq_sum_range (lo e k),Fin.sum_univ_eq_sum_range (hi e k),
  Fin.sum_univ_eq_sum_range (row (e-k)),Fin.sum_univ_eq_sum_range (col (e-k))]
 congr 1
 · conv_lhs=>arg 1;rw[show e=k+(e-k) by omega]
   rw[sum_range_add,sum_eq_zero (fun i hi=>by have:=mem_range.mp hi;unfold lo aj0.row;omega),zero_add]
   exact sum_congr rfl fun i _=>by simp[lo]
 conv_lhs=>arg 1;rw[show e=e-k+k by omega]
 rw[sum_range_add,sum_eq_zero (s:=range k) (fun j _=>by unfold hi aj0.col;omega),add_zero]
 rfl
theorem scale(hv:Function.Injective v)(hn:∀x∈T,v x≠0)
  (hk:k≤e)(ht:e+k+d≤T.card):
  (B^d)^e*(mat d e k T v c B G).det =
   B^(j4M (e-k))*(raw e T v (twist k v (lAZ d v c B G))).det:=by
 let L:=raw e T v (twist k v (lAZ d v c B G))
 let M:=Matrix.of fun i j:Fin e=>B^(lo e k i.val)*L i j
 have hy:(B^d)•mat d e k T v c B G =
   Matrix.of fun i j:Fin e=>B^(hi e k j.val)*M i j:=by
  ext i j
  simp only[mat,M,L,Matrix.smul_apply,smul_eq_mul,of_apply,aef]
  rw[lzv (e:=e+k) hv hn ht ⟨i.val,by omega⟩ ⟨j.val+k,by omega⟩ _
   (by dsimp[lo,hi,aj0.row,aj0.col];omega),pow_add]
  ring
 apply_fun Matrix.det at hy
 rw[←span hk,pow_add]
 simp only[M,L,prod_pow_eq_pow_sum,Matrix.det_smul,Fintype.card_fin,
  Matrix.det_mul_row,Matrix.det_mul_column, ←mul_assoc] at hy
 rw[mul_comm (B ^ ∑i:Fin e,lo e k i.val)]
 exact hy
theorem aM0(hv:Function.Injective v)(hn:∀x∈T,v x≠0)
  (hk:k≤e)(ht:e+k+d≤T.card)(hb:eval a B≠0)
  (he:(T.filter (fun x=>eval a (lAZ d v c B G x)≠0)).card+m≤e):
  (mat d e k T v c B G).det∈afE a m:=by
 have hh:eval a ((B^d)^e)≠0:=by
  rw[map_pow,map_pow]
  exact pow_ne_zero _ (pow_ne_zero _ hb)
 apply aj0.cancel hh
 rw[scale hv hn hk ht]
 apply Ideal.mul_mem_left
 apply lAn
 refine le_trans (Nat.add_le_add_right (card_le_card ?_) _) he
 intro x hx
 obtain⟨h,hx⟩:=mem_filter.mp hx
 exact mem_filter.mpr ⟨h,fun hz=>hx (by rw[twist,map_mul,hz,mul_zero])⟩
end
/- InletPrice71 -/
section
theorem agx(hk:k≤e)(hB:abo w n B)
  (hG:∀l≤d,abo w (m+l*n) (G l)):
  abo w (e*m+j4M (e-k)*n) (mat d e k T v c B G).det:=by
 rw[det_apply']
 refine abo.sum fun π _↦ ?_
 rw[←map_intCast (MvPolynomial.C (σ:=σ) (R:=K))]
 refine abo.alo ?_ _
 let r:Fin e→ℕ:=fun j↦lo e k (π j).val
 let u:Fin e→ℕ:=fun j↦hi e k j.val
 have he: ∑j:Fin e,(m+(r j+u j)*n)=e*m+j4M (e-k)*n:=by
  rw[←span hk];unfold r u
  rw[sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,←sum_mul,
   sum_add_distrib,Equiv.sum_comp π (fun j:Fin e↦lo e k j.val)]
 rw[←he]
 exact abo.prod fun i _↦lzu hB hG _ _ _
end
end abk.rGM
end
end
section
noncomputable section
namespace abk.Geometry.rGN
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
  {w:σ→ℕ}{b:ℚ}{L:ℕ}
open aj0 rGM
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {A : «Z» → Finset ι}
  {v r:ι→k}{B:MvPolynomial σ k}{G:ℕ→MvPolynomial σ k}
  {m n a d:ℕ}
theorem rG7{T:Finset ι}{x:σ→k}{e:ℕ}
  (hv:Function.Injective v)(hn:∀i∈T,v i≠0)
  (ht:e+450+d≤T.card)(hb:eval x B≠0)
  (H:Finset ι)(he:∀i∈T,eval x (lAZ d v r B G i)=0↔i∈H):
  (mat d e (min e 450) T v r B G).det∈afE x (e-(T \ H).card) ∧
  ((T \ H).card=e→eval x (mat d e (min e 450) T v r B G).det≠0):=by
 have he':T.filter (fun i=>eval x (lAZ d v r B G i)≠0)=T \ H:=by
  ext i
  rw[mem_filter,Finset.mem_sdiff]
  exact and_congr_right fun hi=>not_congr (he i hi)
 constructor
 · by_cases heq:(T \ H).card≤e
   · apply aM0 hv hn (min_le_left ..) (by omega) hb
     rw[he']
     omega
   · rw[Nat.sub_eq_zero_of_le (by omega)]
     exact aku.mpr fun _ h=>by omega
 · intro heq
   have hs:=congrArg (eval x)
    (rGM.scale (e:=e) (k:=min e 450) (d:=d) (c:=r) (B:=B) (G:=G) hv hn (min_le_left ..) (by omega))
   rw[map_mul,map_mul,map_pow (eval x) B (j4M _)] at hs
   intro h
   rw[h,mul_zero] at hs
   refine mul_ne_zero (pow_ne_zero _ hb) (lAm hv hn ?_) hs.symm
   rw[←heq,←he']
   congr 1
   exact filter_congr fun i hi=>by simp[twist,pow_ne_zero _ (hn i hi)]
theorem rHn(v r:ι→k)(hv:Function.Injective v)
  (hn:∀i∈S,v i≠0)(hb:∀z∈c,eval (j z) B≠0)
  (hon:∀g∈P, ∀z∈c,eval (j z) g=0)
  (he:∀z∈c, ∀i∈S,eval (j z) (lAZ d v r B G i)=0↔i∈A z)
  (hc:abo w n B)(hg:∀l≤d,abo w (m+l*n) (G l))
  {T:Finset ι}(ht:T⊆S)
  {e : ℕ} (hsize : e+450+d ≤ T.card) {z : «Z»} (hz : z ∈ c) (hmiss : (T \ A z).card = e) :
  ∃g:R,g∉P∧abo w (e*m+j4M (e-min e 450)*n) g ∧
   ∀y∈c,g∈afE (j y) (e-(T \ A y).card):=by
 have hi (y : «Z») (hy : y ∈ c) :=
  rG7 hv (fun i h=>hn i (ht h)) hsize (hb y hy)
   (A y) (v:=v) (r:=r) (G:=G) (fun i h=>he y hy i (ht h))
 exact⟨_,fun hh=>(hi z hz).2 hmiss (hon _ hh z hz),rGM.agx (min_le_left ..) hc hg,fun y hy=>(hi y hy).1⟩
end abk.Geometry.rGN
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- AtlasClock71 -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open ahk.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:aeP μ}
variable{k l:ℕ}
local notation "unitC" => baw.avW.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open ahk.Dual (Entry Family Phase dQA val)
open ahk.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:dQA}
variable{ρ:Entry}
variable{tab:aeP (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Certificate.Data
open dZX.dZY (dZ1)
variable{g:a5j}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule a6C.L dZ1}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
def start:ℚ:=val 250000
def middle:ℚ:=val 820000
def d3c:ℚ:=val 5310000
structure kDB(p:Parameters) (c:Phase) (E:ℚ):Prop where
 minimum:val 12238600≤val p.mass
 first:val 5698460≤val p.gap
 high:E≤Dual.E₁
 agx:c.L≤72936
 frame:Dual.Frame c E
 cap:∀{x:ℚ} {rows:aeP (val p.mass)},a6H rows start (val p.gap) Dual.gap x→x≤(8477/200)
theorem fAB.aLs (ss : fAB N G C E p tab) : val p.mass ≤ age N C ⊥ := by
  have hh : tab.hHt (aha 1 0) (age N C ⊥) := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) ss.scale.fac.le
    intro i hi hr
    rw [aha,Nat.cast_zero,zero_div] at hr
    obtain ⟨t,d,ht,he,q⟩ := ss.five.axa i hi hr
    rw [← he,age]
    apply div_le_div_of_nonneg_right _ ss.scale.fac.le
    apply Nat.cast_le.mpr
    by_contra! hn
    have hzero : N.V t = ⊥ :=
      bot_unique fun _ hf => by have hv := N.acv ht hn hf; rw [Submodule.mem_bot] at hv ⊢;exact hv
    apply q.pos
    rw [hzero,show fyZ Ω (AlgHom.id Ω R) ⊥ = ⊥ by simp [fyZ]]
    exact bot_unique (fyN (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  simpa using tab.integrate (N:=1) (by decide) (x:=fun _ => age N C ⊥)
    (fun j hj => by have : j=0 := by omega
                    subst j;exact hh)
theorem hHF(hp:P.IsPrime)(hn:P≠ ⊥):dim P≤4:=by
 have ht:=hHz (inferInstance:(⊥ : Ideal R).IsPrime) (bot_lt_iff_ne_bot.mpr hn) hp.ne_top
 rw[pwB,Fintype.card_fin] at ht
 omega
theorem under_top(hp:P.IsPrime)(hd:dim P≤4):
  ∃j,j≤N.T∧(∀J:Ideal R,J.IsPrime→J<P→j≤N.top J) ∧
  ∃J:Ideal R,J.IsPrime∧J<P∧j=N.top J:=by
 have hb: ⊥ < P:=bot_lt_iff_ne_bot.mpr (by
  intro he;rw[he,pwB,Fintype.card_fin] at hd;omega)
 have hs:∃j, ∃J:Ideal R,J.IsPrime∧J<P∧j=N.top J:=
  ⟨_,⊥,inferInstance,hb,rfl⟩
 obtain⟨J,hj,hj',he⟩:=Nat.find_spec hs
 exact⟨Nat.find hs,he.trans_le (N.top_le _),fun M hm hl=>Nat.find_min' hs ⟨M,hm,hl,rfl⟩,
  J,hj,hj',he⟩
theorem fAB.deep(ss:fAB N G C E p tab)(sd:kDB p c E)
  (hp:hEX J)(hl:hHr N C J 1 start (val p.gap) Dual.gap (τ-start))
  (hm:τ≤d3c)(hu:P.IsPrime)(hj:P<J):τ≤age N C P:=by
 by_cases hb:P= ⊥
 · rw[hb]
   exact hm.trans ((Dual.val_le.mpr (by decide:5310000≤12238600)).trans (sd.minimum.trans ss.aLs))
 have h₀:=hHF hu hb
 have h₁:=hHz hu hj hp.prime.ne_top
 rw[hp.size] at h₁
 rcases (show dim P=3∨dim P=4 by omega) with he|he
 · exact le_trans (by linarith:τ≤ start+(τ-start)) (hl.2.2.1 P hu hj he)
 apply le_trans _ (hl.2.1 P hu hj he)
 exact hm.trans (le_trans (show d3c≤ start+val 5698460 by
  norm_num[d3c,start,Dual.val,Dual.unit,Certificate.rat]) (add_le_add_right sd.first _))
theorem fAB.uk9(ss:fAB N G C E p tab)(sd:kDB p c E)
  (hp:hEX J)(hl:hHr N C J 1 start (val p.gap) Dual.gap (τ-start))
  (hm:τ≤d3c)(hn:middle<τ):hHs J (uo5 E τ):=by
 obtain⟨j,hj,hi,M,hM,hlt,he⟩:=under_top (N:=N) hp.prime (by rw[hp.size];decide)
 have ha:τ≤(j:ℚ)/unitC C:=he.symm ▸ ss.deep sd hp hl hm hM hlt
 have hb:τ-start≤((j-N.top J:ℕ):ℚ)/unitC C:=
  hHA ss.scale.fac ha (show age N C J≤ start from hl.1)
 have hu:0<τ-start:=sub_pos.mpr (lt_trans (show start< middle by norm_num[start,middle,Dual.val,Dual.unit,Certificate.rat]) hn)
 have hd:1≤uo5 E τ:=by
  apply(le_div_iff₀ hu).mpr
  have hh:d3c<1:=by norm_num[d3c,Dual.val,Dual.unit,Certificate.rat]
  have hz:0≤ start:=Dual.gcn _
  linarith only[hm,hh,hz,ss.scale.aaS]
 apply hp.uk9 ss.weights hj (ss.box _) hi hd
 have heq:((G+2*C:ℕ):ℚ)*88024=(E+2)*unitC C:=by
  push_cast
  rw[ss.scale.ratio,baw.avW.factor]
  ring
 rw[heq,uo5,←mul_div_assoc]
 apply(le_div_iff₀ hu).mpr
 have hx:=(le_div_iff₀ ss.scale.fac).mp hb
 have he:=ss.scale.aaS
 change (E+2)*unitC C*(τ-start)≤_
 convert mul_le_mul_of_nonneg_right hx (show 0≤E+2 by linarith) using 1
 ring
end ahk.Geo
end
/- IrisCurveGrid -/
section
namespace ahk.lMK
open Module Submodule Polynomial
open scoped Polynomial.Bivariate
variable{D E:Type} [Field D][Field E][Algebra D E]
variable{d w:ℕ}{F:D[X][Y]}
def aFJ(α β:E)(d w:ℕ)(i: ↥(shape d w)):E:=α^i.val.2*β^i.val.1
theorem uwy(α β:E)(c: ↥(shape d w)→D):
  qrl D α β d w c= ∑j,c j•aFJ α β d w j:=by
 change aevalAeval α β (∑j,monomial j.val.1 (monomial j.val.2 (c j)))=_
 rw[map_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw[←C_mul_X_pow_eq_monomial,←C_mul_X_pow_eq_monomial]
 simp[aFJ,Algebra.smul_def,mul_assoc]
theorem uwG(D:Type)[Field D][Algebra D E](α β:E)(d w:ℕ):
  span D (Set.range (aFJ α β d w))=(qrl D α β d w).range:=by
 classical
 apply le_antisymm
 · apply span_le.mpr
   rintro _ ⟨i,rfl⟩
   exact⟨Pi.single i 1,by rw[uwy];simp[Pi.single_apply]⟩
 · rintro _ ⟨c,rfl⟩
   rw[uwy]
   exact Submodule.sum_mem _ (fun i _=>smul_mem _ _ (subset_span (Set.mem_range_self _)))
theorem aAv.uwA(h:ahk.lMK.aAv F d w)(hF:F≠0):
  ∃i,sample d w 0 0 F i≠0:=by
 by_contra! ht
 exact hF (h.aK2 (funext ht))
theorem aAv.relation(h:ahk.lMK.aAv F d w)(α β:E):
  ∑j,sample d w 0 0 F j•aFJ α β d w j=aevalAeval α β F:=by
 rw[←uwy]
 exact congrArg (aevalAeval α β) h.rebuild
end ahk.lMK
end
namespace ahk.Height
/- IrisCurveRows -/
section
open Module Submodule Polynomial
variable{D E L ι:Type} [Field D][Field E][Field L][Fintype ι]
variable[Algebra D E][Algebra D L][Module.Finite D E][Algebra.IsSeparable D E]
variable{v:ι→E}
theorem uwH(L:Type)[Field L][Algebra D L][Module.Finite D L]
  [IsNormalClosure D E L](hv:LinearIndependent D v):
  span L (Set.range (fun f:E →ₐ[D] L=>fun i=>f (v i)))= ⊤ := by
 classical
 have ht:span L (Set.range (AlgHom.toLinearMap:(E →ₐ[D] L)→E →ₗ[D] L))= ⊤ := by
  apply(linearIndependent_algHom_toLinearMap D E L).span_eq_top_of_card_eq_finrank'
  rw[Module.finrank_linearMap_self,AlgHom.card_of_splits D E L (fun x=>IsNormalClosure.splits x)]
 let p:(E →ₗ[D] L) →ₗ[L] (ι→ L):=
  { toFun:=fun f i=>f (v i)
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl }
 have hs:Function.Surjective p:=by
  intro w
  let b:=Basis.span hv
  obtain⟨g,hg⟩:=(b.constr D w).exists_extend
  refine⟨g,?_⟩
  funext i
  have hh:=DFunLike.congr_fun hg (b i)
  rw[Basis.constr_basis,LinearMap.comp_apply] at hh
  change g (v i)=w i
  simpa only[Submodule.subtype_apply,b,Basis.coe_span_apply] using hh
 have hmap:=congrArg (Submodule.map p) ht
 rw[Submodule.map_span,←Set.range_comp,Submodule.map_top,LinearMap.range_eq_top.mpr hs] at hmap
 exact hmap
theorem uwv(L:Type)[Field L][Algebra D L][Module.Finite D L]
  [IsNormalClosure D E L][DecidableEq ι](hv:LinearIndependent D v):
  ∃f:ι→E →ₐ[D] L,(Matrix.of fun i j=>f i (v j)).det≠0:=by
 classical
 let U:=Set.range (fun f:E →ₐ[D] L=>fun i=>f (v i))
 have hU:finrank L (span L U)=Fintype.card ι:=by
  rw[show span L U= ⊤ from uwH L hv,finrank_top,Module.finrank_pi]
 obtain⟨u,hu,_,hi⟩:=exists_fun_fin_finrank_span_eq L U
 choose f hf using hu
 let e:=Fintype.equivFinOfCardEq hU.symm
 refine⟨f ∘ e,?_⟩
 apply IsUnit.ne_zero
 rw[←Matrix.isUnit_iff_isUnit_det,←Matrix.linearIndependent_row_iff_isUnit]
 have he:(Matrix.of fun i j=>(f ∘ e) i (v j)).row=u ∘ e:=
  funext fun i=>hf (e i)
 rw[he]
 exact hi.comp e e.injective
theorem uwJ(D E:Type)[Field D][Field E][Algebra D E][Module.Finite D E]
  {Q:Prop}(h:∀(L:Type)[Field L][Algebra D L][Module.Finite D L]
    [IsNormalClosure D E L],Q):Q:=by
 let L:=AlgebraicClosure D
 let:Nonempty (E →ₐ[D] L):=⟨IsAlgClosed.lift⟩
 exact h (IntermediateField.normalClosure D E L)
end
/- IrisCurveMinors -/
section
open Module Submodule Matrix
variable{k D E L ι:Type} [Field k][Field D][Field E][Field L]
variable[Fintype ι][DecidableEq ι][Algebra k E][Algebra k L]
variable[Algebra D E][Algebra D L]
variable{v:ι→E}{c:ι→D}{i:ι}
theorem uwx(hi:c i≠0)(hz: ∑j,c j•v j=0)
  (hr:finrank D (span D (Set.range v))=Fintype.card ι-1):
  LinearIndependent D (fun j:{j // j≠i}=>v j.val):=by
 rw[Fintype.sum_eq_add_sum_subtype_ne _ i,add_eq_zero_iff_eq_neg] at hz
 let W:=span D (Set.range (fun j:{j // j≠i}=>v j.val))
 have hm:∀j,v j∈W:=by
  intro j
  by_cases hj:j=i
  · subst j
    rw[←inv_smul_smul₀ hi (v i),hz]
    exact W.smul_mem _ (W.neg_mem (W.sum_mem fun l _=>W.smul_mem _
     (subset_span (Set.mem_range_self l))))
  exact subset_span ⟨⟨j,hj⟩,rfl⟩
 have he:W=span D (Set.range v):=by
  refine le_antisymm (span_mono ?_) (span_le.mpr fun _ ⟨j,h⟩=>h ▸ hm j)
  rintro _ ⟨j,rfl⟩
  exact⟨j.val,rfl⟩
 apply linearIndependent_iff_card_eq_finrank_span.mpr
 change Fintype.card {j // j≠i}=finrank D W
 rw[he,hr]
 exact(Fintype.card_subtype_compl (fun j=>j=i)).trans
  (congrArg _ (Fintype.card_subtype_eq i))
theorem uww{W:ι→ Submodule k L}{M:Matrix ι ι L}{u y:ι→ L}
  (hm:∀i j,M i j∈W i)(hy:∀i,y i∈W i)(hu:M *ᵥ u=y)(j:ι):
  M.det*u j∈ ∏i,W i:=by
 have hh:M.cramer y=M.det•u:=by
  rw[←hu,cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
 change (M.det•u) j∈_
 rw[←hh,cramer_apply]
 apply uja
 intro i l
 by_cases hl:l=j
 · rw[hl,updateCol_self];exact hy i
 · rw[updateCol_ne hl];exact hm i l
variable[Algebra k D][IsScalarTower k D E][IsScalarTower k D L]
variable[Module.Finite D E][Module.Finite D L][Algebra.IsSeparable D E][IsNormalClosure D E L]
variable{A:Submodule k E}{d:ℕ}
theorem Growth.minors(L:Type)[Field L][Algebra k L][Algebra D L][IsScalarTower k D L]
  [Module.Finite D L][IsNormalClosure D E L]
  (g:Growth A d)(hi:c i≠0)(hz: ∑j,c j•v j=0)
  (hr:finrank D (span D (Set.range v))=Fintype.card ι-1)(hv:∀j,v j∈A):
  ∃(B:Submodule k L) (t:L),t≠0 ∧
   Growth B ((Fintype.card ι-1)*(d*(finrank D L/finrank D E))) ∧
   ∀j,t*algebraMap D L (c j)∈B:=by
 obtain⟨f,hf⟩:=uwv L (uwx hi hz hr)
 let M:=Matrix.of (fun u (j:{j // j≠i})=>f u (v j.val))
 let W:=fun u=>A.map ((f u).restrictScalars k).toLinearMap
 let y:=fun u=> -f u (v i)
 let e:=algebraMap D L (c i)
 have he:e≠0:=(map_ne_zero _).mpr hi
 have hw (u:{j // j≠i}) (j:ι):f u (v j)∈W u:=⟨_,hv j,rfl⟩
 have hm (u j:{j // j≠i}):M u j∈W u:=hw u _
 have hu:Fintype.card {j // j≠i}=Fintype.card ι-1:=
  (Fintype.card_subtype_compl (fun j=>j=i)).trans
   (congrArg _ (Fintype.card_subtype_eq i))
 refine⟨∏u,W u,M.det*e⁻¹,mul_ne_zero hf (inv_ne_zero he),?_,?_⟩
 · rw[←hu];exact g.ui8 f
 intro j
 by_cases hj:j=i
 · rw[hj,mul_assoc,show algebraMap D L (c i)=e from rfl,inv_mul_cancel₀ he,mul_one]
   exact uja hm
 let z:=fun j:{j // j≠i}=>e⁻¹*algebraMap D L (c j.val)
 have hz':M *ᵥ z=y:=by
  rw[Fintype.sum_eq_add_sum_subtype_ne _ i,add_comm,add_eq_zero_iff_eq_neg] at hz
  funext u
  have hh:=DFunLike.congr_arg (f u) hz
  rw[map_sum,map_neg,map_smul,Algebra.smul_def] at hh
  simp only[Algebra.smul_def,map_mul,AlgHom.commutes] at hh
  rw[mulVec,dotProduct]
  calc
   _=e⁻¹*∑l:{j // j≠i},algebraMap D L (c l.val)*f u (v l.val):=by
    rw[Finset.mul_sum];exact Finset.sum_congr rfl fun l _=>
     show f u (v l.val)*(e⁻¹*algebraMap D L (c l.val))=_ by ring
   _=y u:=by unfold e;rw[hh,mul_neg,inv_mul_cancel_left₀ he]
 rw[mul_assoc]
 exact uww hm (fun u=>(W u).neg_mem (hw _ _)) hz' ⟨j,hj⟩
end
section
open Module Submodule Polynomial ahk.Descent
/- IrisCurveEstimate -/
section
variable{k D L ι:Type} [Field k][Field D][Field L][Fintype ι]
variable[Algebra k D][Algebra k L][Algebra D L][IsScalarTower k D L]
variable[Module.Finite D L]{x:D}{a:L}{A:Submodule k L}{d e:ℕ}{P:ι→k[X]}
theorem oto(C n m:ℕ)(h:∀u:ℕ,(u+1)*n≤u*m+C):n≤ m:=by
 by_contra! hn
 have hh:=h (C+1)
 rw[Nat.succ_mul (C+1)] at hh
 have hm:=Nat.mul_le_mul_left (C+1) hn
 rw[Nat.mul_succ] at hm
 omega
theorem Growth.lower(g:Growth A e)(hx:Transcendental k x)
  (h:Ideal.span (Set.range P)= ⊤)(i:ι)(hd:d=(P i).natDegree)
  (hb:∀j,(P j).natDegree≤d)(ha:a≠0)
  (hm:∀j,a*aeval (algebraMap D L x) (P j)∈A):
  d*finrank D L≤e:=by
 by_cases hp:d=0
 · simp[hp]
 let s:=algebraMap D L x
 let b:=Module.finBasis D L
 let V:=span k (Set.range b)
 have hv:V.FG:=fg_span (Set.finite_range b)
 have hh:Free k s V (finrank D L):=t7A hx b.linearIndependent
  (fun i=>subset_span (Set.mem_range_self _))
 have hw:=(uij k s d).mul hv
 obtain⟨C,hC⟩:=g.bound _ hw
 apply oto C
 intro m
 let q:=(m+1)*d
 obtain⟨v,hv',hv₀⟩:=hh q
 have hl:span k (Set.range v)≤V*seg k s q:=span_le.mpr fun _ ⟨i,hi⟩=>hi ▸ hv₀ i
 have hm':span k {a^m}*(V*seg k s q)≤A^m*(seg k s d*V):=by
  rw[mul_comm V,←mul_assoc,←mul_assoc]
  exact mul_le.mpr fun _ hy _ hz=>
   mul_mem_mul (ujP h i hd (Nat.pos_of_ne_zero hp) hb hm m hy) hz
 let:=Module.Finite.iff_fg.mpr (hv.mul (uij k s q))
 let:=Module.Finite.iff_fg.mpr ((g.finite.pow m).mul hw)
 have hu:=(finrank_mono hm').trans (hC m)
 rw[ujN (pow_ne_zero m ha)] at hu
 have hs:=(finrank_mono hl).trans hu
 rw[finrank_span_eq_card hv',Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hs
 rw[←Nat.mul_assoc,Nat.mul_comm _ (finrank D L)]
 exact hs
end
/- IrisCurveDelta -/
section
variable{k D E ι:Type} [Field k][Field D][Field E][Fintype ι]
variable[Algebra k D][Algebra k E][Algebra D E][IsScalarTower k D E]
variable[Module.Finite D E][Algebra.IsSeparable D E]
variable{x:D}{d:ℕ}{A:Submodule k E}{c:ι→D}{v:ι→E}{i:ι}
theorem uwu{δ m n d r:ℕ}(hp:0< m)(h:δ*m≤r*(d*(m/n))):
  δ*n≤r*d:=by
 apply Nat.le_of_mul_le_mul_right _ hp
 calc
  _=δ*m*n:=by ring
  _≤r*(d*(m/n))*n:=Nat.mul_le_mul_right _ h
  _=r*d*(m/n*n):=by ring
  _≤r*d*m:=Nat.mul_le_mul_left _ (Nat.div_mul_le_self m n)
theorem Growth.delta(g:Growth A d)(hx:Transcendental k x)(hf:Fractions k D x)
  (hi:c i≠0)(hz: ∑j,c j•v j=0)
  (hr:finrank D (span D (Set.range v))=Fintype.card ι-1)(hv:∀j,v j∈A):
  ∃(a:D) (Q:ι→k[X]) (δ:ℕ),a≠0 ∧
   (∀j,aeval x (Q j)=a*c j)∧(∀j,(Q j).natDegree≤δ) ∧
   δ*finrank D E≤(Fintype.card ι-1)*d:=by
 classical
 obtain⟨a,Q,ha,hp,hQ⟩:=ujw hx hf hi
 obtain⟨j,_,hj⟩:=Finset.exists_max_image Finset.univ (fun j=>(Q j).natDegree)
  ⟨i,Finset.mem_univ _⟩
 have hb (l:ι):(Q l).natDegree≤(Q j).natDegree:=hj l (Finset.mem_univ _)
 refine⟨a,Q,_,ha,hQ,hb,?_⟩
 apply uwJ D E
 intro L _ _ _ _
 let:Algebra k L:=((algebraMap D L).comp (algebraMap k D)).toAlgebra
 let:IsScalarTower k D L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 obtain⟨B,t,ht,g',hB⟩:=g.minors L hi hz hr hv
 apply uwu (m:=finrank D L) finrank_pos
 apply g'.lower hx hp j rfl hb (a:=t*(algebraMap D L a)⁻¹)
  (mul_ne_zero ht (inv_ne_zero ((map_ne_zero (algebraMap D L)).mpr ha)))
 intro l
 let e:=IsScalarTower.toAlgHom k D L
 change t*(e a)⁻¹*aeval (e x) (Q l)∈B
 rw[aeval_algHom_apply,hQ,map_mul,mul_assoc,inv_mul_cancel_left₀ ((map_ne_zero e).mpr ha)]
 exact hB l
end
end
/- IrisCurveSupport -/
section
open Module Submodule Polynomial ahk.Descent ahk.lMK
open scoped Polynomial.Bivariate
variable{k D E:Type} [Field k][Field D][Field E][Algebra D E][Module.Finite D E]
theorem qrn{p:ℕ} [CharP D p](hp:finrank D E<p):Algebra.IsSeparable D E:=by
 constructor
 intro y
 have hi:=IsIntegral.of_finite D y
 apply(separable_iff_derivative_ne_zero (minpoly.irreducible hi)).mpr
 intro hz
 let f:=minpoly D y
 have hn:0<f.natDegree:=minpoly.natDegree_pos hi
 have h₀:=congrArg (fun g:D[X]=>g.coeff (f.natDegree-1)) hz
 change (derivative f).coeff _=(0:D[X]).coeff _ at h₀
 rw[coeff_derivative,←Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hn,←leadingCoeff,
  (show f.Monic from minpoly.monic hi),one_mul,coeff_zero] at h₀
 exact((minpoly.natDegree_le y).trans_lt hp).not_ge
  (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff D p _).mp h₀))
variable[Algebra k D][Algebra k E][IsScalarTower k D E]
variable{x:D}{d w m:ℕ}{A:Submodule k E}{α β:E}{F:D[X][Y]}
theorem Growth.equation[Algebra.IsSeparable D E]
  (g:Growth A m)(hx:Transcendental k x)(hf:Fractions k D x)
  (hF:F≠0)(hg:ahk.lMK.aAv F d w)(hz:aevalAeval α β F=0)
  (hr:finrank D (qrl D α β d w).range=d*w+d+w)
  (hv:∀j,aFJ α β d w j∈A):
  ∃(a:D) (Q: ↥(shape d w)→k[X]) (δ:ℕ),a≠0 ∧
   (∀j,aeval x (Q j)=a*sample d w 0 0 F j)∧(∀j,(Q j).natDegree≤δ) ∧
   δ*finrank D E≤(d*w+d+w)*m:=by
 obtain⟨i,hi⟩:=hg.uwA hF
 have h₁:Fintype.card ↥(shape d w)-1=d*w+d+w:=by
  rw[Fintype.card_coe,ulm,show(w+1)*(d+1)=d*w+d+w+1 by ring,Nat.add_sub_cancel]
 rw[←uwG,←h₁] at hr
 rw[←h₁]
 exact g.delta hx hf hi ((hg.relation α β).trans hz) hr hv
end
end ahk.Height
/- IrisPair -/
section
namespace ahk.Pair
open Module Submodule Polynomial
open scoped Polynomial.Bivariate
variable{k E F:Type} [Field k][Field E][Field F][Algebra k E][Algebra k F]
variable{α β:E}{x y:F}{e:F →ₐ[k] E}
theorem via(k:Type)[Field k][Algebra k E][Module.Finite k E](α β:E){Q:Prop}
  (h:∀(F:Type)[Field F][Algebra k F][Module.Finite k F](e:F →ₐ[k] E)(x y:F),
   e x=α→e y=β→ Algebra.adjoin k ({x,y}:Set F)= ⊤ → Q):Q:=by
 let F:=IntermediateField.adjoin k ({α,β}:Set E)
 let x:F:=⟨α,IntermediateField.subset_adjoin k _ (by simp)⟩
 let y:F:=⟨β,IntermediateField.subset_adjoin k _ (by simp)⟩
 let e:=F.val
 apply h F e x y rfl rfl
 apply top_unique
 intro z _
 have hz:e z∈Algebra.adjoin k ({α,β}:Set E):=by
  rw[←IntermediateField.adjoin_toSubalgebra]
  exact z.property
 have hmap:(Algebra.adjoin k ({x,y}:Set F)).map e=Algebra.adjoin k ({α,β}:Set E):=by
  rw[AlgHom.map_adjoin,Set.image_insert_eq,Set.image_singleton]
  rfl
 rw[←hmap] at hz
 obtain⟨z',hz',he⟩:=hz
 exact(e.injective he) ▸ hz'
theorem qrm(e:F →ₐ[k] E)(x y:F)(p:k[X][Y]):
  e (aevalAeval x y p)=aevalAeval (e x) (e y) p:=by
 have hh:e.comp (aevalAeval x y)=aevalAeval (e x) (e y):=by
  ext<;>simp
 exact DFunLike.congr_fun hh p
theorem uwE(e:F →ₐ[k] E){a j:ℕ}(h:lMK.support k x y a j= ⊤):
  ∀z∈Algebra.adjoin k ({e x,e y}:Set E),z∈lMK.support k (e x) (e y) a j:=by
 have hle:lMK.support k x y a j≤(lMK.support k (e x) (e y) a j).comap e.toLinearMap:=by
  apply span_le.mpr
  rintro _ ⟨i,r,hi,hr,rfl⟩
  exact subset_span ⟨i,r,hi,hr,by simp⟩
 have ht:Algebra.adjoin k ({e x,e y}:Set E)≤e.range:=
  Algebra.adjoin_le (by simp[Set.insert_subset_iff,Set.singleton_subset_iff])
 intro z hz
 obtain⟨w,rfl⟩:=ht hz
 exact hle (show w∈lMK.support k x y a j by rw[h];trivial)
theorem uwD(e:F →ₐ[k] E){a j:ℕ}(h:Plane.support k x y a j= ⊤):
  ∀z∈Algebra.adjoin k ({e x,e y}:Set E),z∈Plane.support k (e x) (e y) a j:=by
 have hle:Plane.support k x y a j≤(Plane.support k (e x) (e y) a j).comap e.toLinearMap:=by
  apply span_le.mpr
  rintro _ ⟨i,r,hi,hr,rfl⟩
  exact subset_span ⟨i,r,hi,hr,by simp⟩
 have ht:Algebra.adjoin k ({e x,e y}:Set E)≤e.range:=
  Algebra.adjoin_le (by simp[Set.insert_subset_iff,Set.singleton_subset_iff])
 intro z hz
 obtain⟨w,rfl⟩:=ht hz
 exact hle (show w∈Plane.support k x y a j by rw[h];trivial)
theorem qrv{P:k[X][Y]}(hp:P≠0)(h:aevalAeval x y P=0)
  (hz:P.natDegree=0):
  (minpoly k x).natDegree≤lMK.horizontal P:=by
 have he:=eq_C_of_natDegree_eq_zero hz
 have hn:P.coeff 0≠0:=by
  intro ha
  exact hp (he.trans (by rw[ha,map_zero]))
 have ht:aeval x (P.coeff 0)=0:=by
  rw[he] at h
  simpa using h
 exact(natDegree_le_of_dvd (minpoly.dvd _ _ ht) hn).trans (lMK.m6m _ _)
theorem dOj{P:k[X][Y]}(hp:P≠0)(h:aevalAeval x y P=0)
  (hz:lMK.horizontal P=0):
  (minpoly k y).natDegree≤P.natDegree:=by
 have h':aevalAeval y x (Bivariate.swap P)=0:=by
  rw[Bivariate.aevalAeval_swap,h]
 simpa[lMK.horizontal,Bivariate.swap_swap_apply] using qrv (by simpa using hp) h' hz
end ahk.Pair
end
end
end
/- IrisGeoTest -/
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
open Module Submodule baw.baA abk.Geometry ahk.avW
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ghP.aae (Rectangle)
open MvPolynomial (aeval)
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:a5j}{Γ t:Finset K}{h:ℕ}
structure aAx(J:Ideal R) (G:a5j) (w:K) (Γ:Finset K):Prop where
 prime:J.IsPrime
 size:dim J=1
 seed:gdy J 3
 value:gdy J 0
 reverse:gdy J 4
 small:gdJ J<bb9
 afs:On G w J Γ
 input:∃t h,Packet G w t h∧980≤h∧h≤5433∧Γ⊆t
theorem aAx.nonnegative(h:aAx J G w Γ):
  0≤hGH J∧0≤hGL J:=by
 constructor
 · exact div_nonneg (gdM (l:=[«Y»])
    (by simpa [hEW] using (show amg «Y» from fyC ..)) h.size.le) (by norm_num)
 · exact gdM (l:=[T]) (by simpa[hEW] using (show amg T from fyC ..)) h.size.le
section Pair
variable{D F:Type} [Field D][Field F][Algebra D E][Algebra D F]{x y:F}{b:ℕ}
theorem uwF(e:F →ₐ[D] E)(h:lMK.support D x y b 1000= ⊤):
  ∀p,aeval (R:=D) ![e y,e x,0] p∈space D ![e y,e x,0] (Rectangle 1000 b):=by
 have hl:lMK.support D (e x) (e y) b 1000≤ space D ![e y,e x,0] (Rectangle 1000 b):=by
  apply span_le.mpr
  rintro z ⟨i,j,hi,hj,rfl⟩
  apply subset_span
  exact⟨Finsupp.single 0 j+Finsupp.single 1 i,by simp[Rectangle,hj,hi],
   by simp[avW.value,mul_comm]⟩
 intro p
 apply hl
 apply Pair.uwE e h
 have hn:aeval ![e y,e x,0] p∈Algebra.adjoin D (Set.range ![e y,e x,0]):=by
  rw[Algebra.adjoin_range_eq_range_aeval]
  exact⟨p,rfl⟩
 refine Algebra.adjoin_le (s:=Set.range ![e y,e x,0]) ?_ hn
 rintro _ ⟨i,rfl⟩
 fin_cases i
 · exact Algebra.subset_adjoin (by simp)
 · exact Algebra.subset_adjoin (by simp)
 · exact zero_mem _
theorem qrs(e:F →ₐ[D] E)(h:lMK.support D x y b 1158= ⊤):
  ∀p,aeval (R:=D) ![e y,e x,0] p∈space D ![e y,e x,0] (Rectangle 1158 b):=by
 have hl:lMK.support D (e x) (e y) b 1158≤ space D ![e y,e x,0] (Rectangle 1158 b):=by
  apply span_le.mpr
  rintro z ⟨i,j,hi,hj,rfl⟩
  apply subset_span
  exact⟨Finsupp.single 0 j+Finsupp.single 1 i,by simp[Rectangle,hj,hi],
   by simp[avW.value,mul_comm]⟩
 intro p
 apply hl
 apply Pair.uwE e h
 have hn:aeval ![e y,e x,0] p∈Algebra.adjoin D (Set.range ![e y,e x,0]):=by
  rw[Algebra.adjoin_range_eq_range_aeval]
  exact⟨p,rfl⟩
 refine Algebra.adjoin_le (s:=Set.range ![e y,e x,0]) ?_ hn
 rintro _ ⟨i,rfl⟩
 fin_cases i
 · exact Algebra.subset_adjoin (by simp)
 · exact Algebra.subset_adjoin (by simp)
 · exact zero_mem _
end Pair
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
theorem aAx.nkG(h:aAx J G w Γ)(hf:Fibre J f)
  (hs:(minpoly (Generic 1) (f (MvPolynomial.X 0))).natDegree≤1001):
  (Γ.card:ℚ)≤8900*hGH J:=by
 obtain⟨_,_,p,hl,hh,hΓ⟩:=h.input
 exact hf.nkG h.size.le h.value h.afs p hl hh hΓ h.small hs
variable{F:Type} [Field F][Algebra (Generic 1) F][Module.Finite (Generic 1) F]
variable{x y:F}{e:F →ₐ[Generic 1] E}
theorem aAx.d5m(h:aAx J G w Γ)(hf:Fibre J f)
  (hy:e y=f (MvPolynomial.X 0))(hs:finrank (Generic 1) F≤1000):
  (Γ.card:ℚ)≤8900*hGH J:=by
 apply h.nkG hf
 rw[←hy,minpoly.algHom_eq _ e.injective]
 exact(minpoly.natDegree_le y).trans (hs.trans (by decide))
theorem aAx.qrr(h:aAx J G w Γ)(hf:Fibre J f)
  (hx:e x=conjugate f w)(hy:e y=f (MvPolynomial.X 0))
  (hs:lMK.support (Generic 1) x y (lMK.dQP 9 (finrank (Generic 1) F) 1000) 1000= ⊤):
  let b:=lMK.dQP 9 (finrank (Generic 1) F) 1000
  (Γ.card:ℚ)≤8900/1000*(b*hGL J+1000*hGH J):=by
 intro b
 obtain⟨h₀,h₁⟩:=h.nonnegative
 have hb:0≤(b:ℚ)*hGL J:=mul_nonneg (Nat.cast_nonneg _) h₁
 by_cases he:b=0
 · have hn:=aae.test.cap (J:=1000) (by decide) (finrank (Generic 1) F)
   change _≤((b:ℚ)+2)*_ at hn
   rw[he] at hn
   have hh:(finrank (Generic 1) F:ℚ)≤1000:=by norm_num at hn;linarith only[hn]
   linarith only[h.d5m hf hy (by exact_mod_cast hh),hb]
 obtain⟨_,_,p,hl,hh,hΓ⟩:=h.input
 have hh':=uwF e hs
 rw[hx,hy] at hh'
 have hh'':=hf.ukg h.size.le h.value h.reverse h.afs p hl hh hΓ h.small
  (Nat.pos_of_ne_zero he) hh'
 linarith only[hh'',qrz h.size.le,hb,h₀]
end ahk.Geo
end
/- IrisGeoDelta -/
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
open Module Submodule baw.baA abk.Geometry ahk.Height ahk.Parameter
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open lMK
open scoped Polynomial.Bivariate
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:a5j}{Γ:Finset K}
theorem qro(n:ℕ):CharP (Generic n) bb9:=by
 let g:=(algebraMap Ω (Generic n)).comp (algebraMap dVZ Ω)
 constructor
 intro m
 rw[←CharP.cast_eq_zero_iff dVZ bb9 m,←map_eq_zero_iff g g.injective,map_natCast]
theorem qrt(f:R →ₐ[Ω] E)(w:K)(a j:ℕ)(i: ↥(shape a j)):
  aFJ (conjugate f w) (f (MvPolynomial.X 0)) a j i ∈
   (T^a*U^j).map f.toLinearMap:=by
 obtain⟨ha,hj⟩:=ukS.mp i.property
 rw[Submodule.map_mul,Submodule.map_pow,Submodule.map_pow]
 apply mul_mem_mul
 · have ht:(1:E)∈T.map f.toLinearMap:=⟨_,(fyC ..).1,map_one f⟩
   exact baw.sv7 ht ha ((T.map f.toLinearMap).pow_mem_pow (m6d f w) _)
 · have hu:(1:E)∈U.map f.toLinearMap:=⟨_,(m6V _).1,map_one f⟩
   exact baw.sv7 hu hj ((U.map f.toLinearMap).pow_mem_pow (gd3 f) _)
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
theorem Fibre.qrq(hf:Fibre J f)(hd:dim J≤1)(a j:ℕ):
  ∃m:ℕ,Growth ((T^a*U^j).map f.toLinearMap) m ∧
   (m:ℚ)≤a*hGL J+j*hGH J:=by
 let W:=T^a*U^j
 have ht:amg T:=fyC ..
 have hu:amg U:=m6V _
 have hw:amg W:=(ht.pow a).mul (hu.pow j)
 have hh:mixed J [W]=((symbol J [W]).toNat:ℚ):=by
  have hh:=sxw (l:=[W]) (I:=J) (by simpa[hEW] using hw) hd
  unfold mixed
  rw[←Int.cast_natCast,Int.toNat_of_nonneg hh]
 refine⟨_,ui9 hf.acv hd hf.cover hw hh,?_⟩
 have hl:hEW ([]:List System):=by simp[hEW]
 rw[←hh,ptm hl hd (ht.pow _) (hu.pow _),hJv hl hd ht,hJv hl hd hu]
 exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (qrz hd) (Nat.cast_nonneg _))
theorem aAx.delta(h:aAx J G w Γ)(hf:Fibre J f)
  {P:Polynomial (Polynomial (Generic 1))}{a j:ℕ}(hP:P≠0)
  (hg:ahk.lMK.aAv P a j)(hz:Polynomial.aevalAeval (conjugate f w) (f (MvPolynomial.X 0)) P=0)
  (hr:finrank (Generic 1) (qrl (Generic 1) (conjugate f w) (f (MvPolynomial.X 0)) a j).range =
   a*j+a+j):
  ∃(t:Generic 1) (Q: ↥(shape a j)→ Polynomial Ω) (δ:ℕ),t≠0 ∧
   (∀i,Polynomial.aeval (parameter (label w)) (Q i)=t*sample a j 0 0 P i) ∧
   (∀i,(Q i).natDegree≤δ) ∧
   (δ:ℚ)*finrank (Generic 1) E≤((a:ℚ)*j+a+j)*((a:ℚ)*hGL J+j*hGH J):=by
 let:CharP (Generic 1) bb9:=qro 1
 have hn:=h.small
 rw[hf.degree] at hn
 let:Algebra.IsSeparable (Generic 1) E:=qrn (p:=bb9) (by exact_mod_cast hn)
 have dIw:Descent.Fractions Ω (Generic 1) (parameter (label w)):=by
  exact kuE (E:=Generic 1) (label w)
 obtain⟨m,hm,hm'⟩:=hf.qrq h.size.le a j
 obtain⟨t,Q,δ,ht,hQ,hb,hh⟩:=hm.equation (trans (label w)) dIw hP hg hz hr
  (qrt f w a j)
 refine⟨t,Q,δ,ht,hQ,hb,?_⟩
 exact le_trans (by exact_mod_cast hh)
  (mul_le_mul_of_nonneg_left hm' (show 0≤(a:ℚ)*j+a+j by positivity))
end ahk.Geo
end
/- IrisCurveGraph -/
noncomputable section
namespace ahk.lMK
set_option backward.isDefEq.respectTransparency false
open Module Submodule Polynomial
open scoped Polynomial.Bivariate
variable{k D E:Type} [Field k][Field D][Field E][Algebra k D][Algebra k E]
variable{d w δ:ℕ}{F:D[X][Y]}{Q: ↥(shape d w)→k[X]}
theorem uwI(h:Prime F)(hw:0<F.natDegree)(a:D):
  F.map (evalRingHom a)≠0:=by
 intro h₀
 have h₁:C (Polynomial.X-C a)∣F:=by
  apply(C_dvd_iff_dvd_coeff _ _).mpr
  intro j
  apply dvd_iff_isRoot.mpr
  have hh:=congrArg (fun P:D[X]=>P.coeff j) h₀
  simpa only[IsRoot.def,coeff_map,coe_evalRingHom,coeff_zero] using hh
 have hn:=h.irreducible.dvd_iff.mp h₁
 rcases hn with hu|ha
 · exact not_isUnit_X_sub_C a (isUnit_C.mp hu)
 have hh:=natDegree_le_of_dvd ha.dvd (show C (Polynomial.X-C a)≠0 by exact fun h=>X_sub_C_ne_zero a (C_eq_zero.mp h))
 rw[natDegree_C] at hh
 exact hw.not_ge hh
def specialize(p:ℕ)(Q: ↥(shape d w)→k[X]):k[X][Y]:=
 ∑i,monomial i.val.1 (Q i*(Polynomial.X^p)^i.val.2)
theorem qrx(p:ℕ)(hb:∀i,(Q i).natDegree≤δ):
  aAv (specialize p Q) (p*d+δ) w:=by
 apply aAv.of_coeff
 intro i j hij
 unfold specialize
 rw[finsetSum_coeff,finsetSum_coeff]
 apply Finset.sum_eq_zero
 rintro ⟨⟨b,a⟩,h⟩ _
 obtain⟨ha,hb'⟩:=ukS.mp h
 by_cases hj:j=b
 · subst b
   rw[coeff_monomial_same]
   apply coeff_eq_zero_of_natDegree_lt
   apply natDegree_mul_le.trans_lt
   rw[←pow_mul,natDegree_X_pow]
   have h₀:=hb ⟨⟨j,a⟩,h⟩
   have h₁:=Nat.mul_le_mul_left p ha
   change (Q ⟨⟨j,a⟩,h⟩).natDegree+p*a< i
   omega
 rw[coeff_monomial_of_ne _ hj,coeff_zero]
theorem qry(p:ℕ){a x:D}(hg:ahk.lMK.aAv F d w)(hF:Prime F)
  (hw:0<F.natDegree)(ha:a≠0)(hQ:∀j,aeval x (Q j)=a*sample d w 0 0 F j):
  specialize p Q≠0:=by
 have he:(specialize p Q).map (aeval x).toRingHom =
   C a*F.map (evalRingHom (x^p)):=by
  conv_rhs=>rw[←hg.rebuild]
  unfold specialize
  change _=C a*(∑j: ↥(shape d w),
   monomial j.val.1 (monomial j.val.2 (sample d w 0 0 F j))).map _
  rw[Polynomial.map_sum,Polynomial.map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw[map_monomial,map_monomial,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
   map_mul,hQ,map_pow,map_pow,aeval_X,coe_evalRingHom,eval_monomial,C_mul_monomial,mul_assoc]
 intro hz
 rw[hz,Polynomial.map_zero] at he
 exact mul_ne_zero (by simpa using ha) (uwI hF hw _) he.symm
theorem sCf(p:ℕ)(Q: ↥(shape d w)→k[X])(s y:E):
  aevalAeval s y (specialize p Q) =
   ∑i,aeval s (Q i)*((s^p)^i.val.2*y^i.val.1):=by
 unfold specialize
 rw[map_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw[←C_mul_X_pow_eq_monomial]
 simp[mul_assoc]
end ahk.lMK
end
/- IrisGeoGraph -/
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
open Module baw.baA abk.Geometry ahk.Parameter
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6J.a6M (σ)
open lMK MvPolynomial
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:a5j}{Γ:Finset K}
variable{d u:ℕ}
def uwz(w:K)(Q: ↥(shape d u)→ Polynomial Ω):R:=
 ∑i,Polynomial.aeval (MvPolynomial.X 3+C (label w)) (Q i) *
  ((MvPolynomial.X 4+C (label (σ w)))^i.val.2*MvPolynomial.X 0^i.val.1)
theorem uwC(f:R →ₐ[Ω] E)(w:K)(Q: ↥(shape d u)→ Polynomial Ω):
  f (uwz w Q) =
   ∑i,Polynomial.aeval (f (MvPolynomial.X 3)+algebraMap Ω E (label w)) (Q i) *
    aFJ (conjugate f w) (f (MvPolynomial.X 0)) d u i:=by
 rw[uwz,map_sum]
 apply Finset.sum_congr rfl
 intro i _
 rw[map_mul,map_mul,map_pow,map_pow,map_add,←Polynomial.aeval_algHom_apply,map_add]
 simp only[aFJ,conjugate,show ∀c,f (C c)=algebraMap Ω E c from fun _=>f.commutes _]
theorem qru(w z:K)(Q: ↥(shape d u)→ Polynomial Ω)(G:a5j):
  aeval (point G w z) (uwz w Q) =
   Polynomial.aevalAeval (label z) (point G w z 0) (specialize bb9 Q):=by
 rw[uwC,sCf]
 have hh:label (σ z)=label z^bb9:=map_pow label z bb9
 simp only[aeval_X,aFJ,conjugate,arP,aum,Algebra.algebraMap_self_apply,
  sub_add_cancel,hh]
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E]
theorem Fibre.bk3(hf:Fibre J f)(P:Polynomial (Polynomial (Generic 1)))
  (hg:ahk.lMK.aAv P d u)(hz:Polynomial.aevalAeval (conjugate f w) (f (MvPolynomial.X 0)) P=0)
  {t:Generic 1}{Q: ↥(shape d u)→ Polynomial Ω}
  (hQ:∀i,Polynomial.aeval (parameter (label w)) (Q i)=t*sample d u 0 0 P i):
  uwz w Q∈J:=by
 let e:=IsScalarTower.toAlgHom Ω (Generic 1) E
 have hx:f (MvPolynomial.X 3)+algebraMap Ω E (label w)=e (parameter (label w)):=by
  rw[hf.seed]
  exact(src_eq (label w)).symm
 rw[hf.acv,uwC,hx]
 have hh:=hg.relation (conjugate f w) (f (MvPolynomial.X 0))
 rw[hz] at hh
 conv_rhs=>rw[←smul_zero t,←hh,Finset.smul_sum]
 apply Finset.sum_congr rfl
 intro i _
 rw[Polynomial.aeval_algHom_apply,hQ,←mul_smul,Algebra.smul_def]
 rfl
end ahk.Geo
end
noncomputable section
namespace ahk.lMK
set_option backward.isDefEq.respectTransparency false
/- IrisCurveTransfer -/
section
open Module Submodule Polynomial
open scoped Polynomial.Bivariate
variable{k L E:Type} [Field k][Field L][Field E][Algebra k E]
variable{d w:ℕ}{F:E[X][Y]}
theorem aAv.transfer(e:k ≃+* L)(h:ahk.lMK.aAv F d w)(hF:F≠0):
  ∃c: ↥(shape d w)→ L,(∃i,c i≠0) ∧
   ∀s y:k,aevalAeval (algebraMap k E s) (algebraMap k E y) F=0 →
    ∑j,c j*((e s)^j.val.2*(e y)^j.val.1)=0:=by
 obtain⟨i,hi⟩:=h.uwA hF
 obtain⟨f,hf⟩:=Module.Projective.exists_dual_ne_zero k hi
 refine⟨fun j=>e (f (sample d w 0 0 F j)),⟨i,(_root_.map_ne_zero _).mpr hf⟩,?_⟩
 intro s y hz
 have he: ∑j,(s^j.val.2*y^j.val.1)•sample d w 0 0 F j=0:=by
  rw[←hz,←h.relation]
  apply Finset.sum_congr rfl
  intro j _
  rw[Algebra.smul_def,map_mul,map_pow,map_pow,aFJ,smul_eq_mul,mul_comm]
 have hh:=DFunLike.congr_arg e (DFunLike.congr_arg f he)
 simp only[map_sum,map_smul,smul_eq_mul,map_mul,map_pow,map_zero] at hh
 rw[←hh]
 exact Finset.sum_congr rfl fun _ _=>mul_comm _ _
theorem m6s{c: ↥(shape d 1)→ L}(s y:L):
  y*((build d 1 c).coeff 1).eval s+((build d 1 c).coeff 0).eval s =
   ∑j,c j*(s^j.val.2*y^j.val.1):=by
 change y*((∑j: ↥(shape d 1),monomial j.val.1 (monomial j.val.2 (c j))).coeff 1).eval s +
  ((∑j: ↥(shape d 1),monomial j.val.1 (monomial j.val.2 (c j))).coeff 0).eval s=_
 rw[finsetSum_coeff,finsetSum_coeff,eval_finsetSum,eval_finsetSum,
  Finset.mul_sum,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 rintro ⟨⟨j,i⟩,hi⟩ _
 have h:=(ukS.mp hi).2
 rcases show j=0∨j=1 by omega with rfl | rfl <;>
  simp[coeff_monomial,eval_monomial]
 ring
theorem m6t{c: ↥(shape d 1)→ L}(hc:∃i,c i≠0):
  (build d 1 c).coeff 1≠0∨(build d 1 c).coeff 0≠0:=by
 obtain⟨⟨⟨j,i⟩,hi⟩,hn⟩:=hc
 rw[←ukt c hi] at hn
 have h:=(ukS.mp hi).2
 rcases show j=1∨j=0 by omega with rfl | rfl
 · exact .inl (fun hz=>hn (by rw[hz,coeff_zero]))
 · exact .inr (fun hz=>hn (by rw[hz,coeff_zero]))
end
/- IrisCurvePack -/
section
open MvPolynomial
variable{L:Type} [Field L]{d w:ℕ}
def indices(i: ↥(shape d w)):Fin 4 →₀ ℕ:=Finsupp.single 3 i.val.2+Finsupp.single 0 i.val.1
theorem uwB(d w:ℕ):Function.Injective (indices (d:=d) (w:=w)):=by
 rintro ⟨⟨u,v⟩,_⟩ ⟨⟨u',v'⟩,_⟩ he
 have hu:=DFunLike.congr_fun he 0
 have hv:=DFunLike.congr_fun he 3
 simp[indices] at hu hv
 subst u'
 subst v'
 rfl
def pack(c: ↥(shape d w)→ L):MvPolynomial (Fin 4) L:=
 ∑i,monomial (indices i) (c i)
variable{c: ↥(shape d w)→ L}
theorem a8w(hc:∃i,c i≠0):pack c≠0:=by
 obtain⟨i,hi⟩:=hc
 intro hz
 have hh:=congrArg (fun P:MvPolynomial (Fin 4) L=>P.coeff (indices i)) hz
 simp only[pack,coeff_sum,coeff_monomial,(uwB d w).eq_iff,Finset.sum_ite_eq',
  Finset.mem_univ,ite_true] at hh
 exact hi hh
theorem t7M{m:Fin 4 →₀ ℕ}(h:m∈(pack c).support):
  ∃i: ↥(shape d w),indices i=m:=by
 by_contra! hn
 apply mem_support_iff.mp h
 simp only[pack,coeff_sum,coeff_monomial,hn,ite_false,Finset.sum_const_zero]
theorem m6w(c: ↥(shape d w)→ L):
  (pack c).degreeOf 0≤w∧(pack c).degreeOf 1=0 ∧
  (pack c).degreeOf 2=0∧(pack c).degreeOf 3≤d:=by
 rw[←Nat.le_zero,←Nat.le_zero]
 refine⟨degreeOf_le_iff.mpr ?_,degreeOf_le_iff.mpr ?_,degreeOf_le_iff.mpr ?_,degreeOf_le_iff.mpr ?_⟩
 all_goals
  intro m hm
  obtain⟨⟨⟨j,i⟩,hi⟩,rfl⟩:=t7M hm
  obtain⟨h₀,h₁⟩:=ukS.mp hi
  simp[indices,h₀,h₁]
theorem a8u(c: ↥(shape d w)→ L)(v:Fin 4→ L):
  eval v (pack c)= ∑j,c j*((v 3)^j.val.2*(v 0)^j.val.1):=by
 rw[pack,map_sum]
 apply Finset.sum_congr rfl
 intro i _
 rw[indices,monomial_add_single,←C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,
  map_pow,eval_C,eval_X,eval_X,mul_assoc]
end
end ahk.lMK
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- IrisGeoValue -/
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open lMK
open ghP (awu seed a6N)
open ghP.Curve (toBase_point m6G ggX value)
open geU (gft)
open scoped Polynomial.Bivariate
variable{w:K}{G:a5j}{Γ t:Finset K}{h d u:ℕ}
theorem m6Q{P:Polynomial (Polynomial Ω)}(hP:P≠0)(hg:ahk.lMK.aAv P d u)
  (hv:∀z∈Γ,Polynomial.aevalAeval (label z) (point G w z 0) P=0):
  ∃c: ↥(shape d u)→a6N,(∃i,c i≠0)∧ ∀z∈Γ,
   ∑j,c j*((seed z)^j.val.2*(awu (G z))^j.val.1)=0:=by
 obtain⟨c,hc,h⟩:=hg.transfer gft.toRingEquiv hP
 refine⟨c,hc,?_⟩
 intro z hz
 have hh:=h (ggX value G z 3) (ggX value G z 0) (hv z hz)
 have ht (i:Fin 4):gft.toRingEquiv (ggX value G z i) =
   m6G G z i:=by
  rw[←toBase_point];exact gft.apply_symm_apply _
 simp only[ht] at hh
 exact hh
theorem m6r{n u d:ℕ}(hu:2≤u)
  (hn:10000*n≤10000*u+10000*d+89000*(u-1)*d):
  (n:ℚ)≤89/10*u*d+u:=by
 have hh:(10000:ℚ)*n≤10000*u+10000*d+89000*((u:ℚ)-1)*d:=by
  have hh:(10000:ℚ)*n≤10000*u+10000*d+89000*((u-1:ℕ):ℚ)*d:=by exact_mod_cast hn
  rwa[Nat.cast_sub (show 1≤u by omega),Nat.cast_one] at hh
 linarith only[hh,show(0:ℚ)≤d from Nat.cast_nonneg _]
theorem Packet.m6U(p:Packet G w t h)(hl:980≤h)(hh:h≤5433)
  (hΓ:Γ⊆t){P:Polynomial (Polynomial Ω)}(hP:P≠0)(hg:ahk.lMK.aAv P d u)
  (hd:1≤d)(hu:1≤u)(ht:u≤448)
  (hv:∀z∈Γ,Polynomial.aevalAeval (label z) (point G w z 0) P=0):
  (Γ.card:ℚ)≤89/10*u*d+u:=by
 obtain⟨r,B,V,F,a,hI,_⟩:=p.input hl hh
 obtain⟨c,hc,h⟩:=m6Q hP hg hv
 rcases eq_or_lt_of_le hu with he|he
 · subst u
   have hd':=(m6c c).1
   have hn:=hI.m6u hΓ hd ((m6m _ 1).trans hd')
    ((m6m _ 0).trans hd') (m6t hc)
    (fun z hz=>(m6s (c:=c) _ _).trans (h z hz))
   have h₁:(Γ.card:ℚ)<7*d:=by exact_mod_cast hn
   rw[Nat.cast_one]
   linarith only[h₁,show(0:ℚ)≤d from Nat.cast_nonneg _]
 · obtain⟨h₀,h₁,h₂,h₃⟩:=m6w c
   apply m6r he
   apply hI.m6J hΓ (a8w hc) h₁ h₂ h₀ h₃ he ht
   intro z hz
   rw[a8u]
   exact h z hz
end ahk.Geo
end
/- IrisPairRank -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Pair
open Module Submodule Polynomial
variable{k E F:Type} [Field k][Field E][Field F][Algebra k E][Algebra k F]
theorem qrp(e:F →ₐ[k] E)(x y:F)(a b:ℕ):
  finrank k (lMK.qrl k (e x) (e y) a b).range=finrank k (lMK.qrl k x y a b).range:=by
 have he:lMK.qrl k (e x) (e y) a b=e.toLinearMap.comp (lMK.qrl k x y a b):=by
  apply LinearMap.ext
  intro p
  exact(qrm e x y _).symm
 rw[he,LinearMap.range_comp]
 exact(Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq.symm
theorem uwU[Module.Finite k E](x:E)(c:k):
  (minpoly k (x+algebraMap k E c)).natDegree=(minpoly k x).natDegree:=by
 have h:IntermediateField.adjoin k ({x+algebraMap k E c}:Set E) =
   IntermediateField.adjoin k ({x}:Set E):=by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    apply Set.singleton_subset_iff.mpr
    exact add_mem (IntermediateField.subset_adjoin k _ (by simp)) (IntermediateField.algebraMap_mem _ _)
  · apply IntermediateField.adjoin_le_iff.mpr
    apply Set.singleton_subset_iff.mpr
    let A:=IntermediateField.adjoin k ({x+algebraMap k E c}:Set E)
    have hx:x+algebraMap k E c∈A:=IntermediateField.subset_adjoin k _ (by simp)
    change x∈A
    simpa using A.sub_mem hx (A.algebraMap_mem c)
 rw[←IntermediateField.adjoin.finrank (IsIntegral.of_finite k (x+algebraMap k E c)),
  ←IntermediateField.adjoin.finrank (IsIntegral.of_finite k x),h]
end ahk.Pair
namespace ahk.aae
variable{n m u n' H:ℚ}
theorem nrZ(h:m≤n):aav u m n' H≤aav u n n' H:=by
 have hm:0≤μ u:=(μ_pos _).le
 unfold aav error
 linarith only[h,mul_le_mul_of_nonneg_left h (mul_nonneg hm p_pos.le)]
end ahk.aae
end
end
section
/- IrisGeoBilling -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open Module baw.baA abk.Geometry Polynomial
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open lMK
open scoped Polynomial.Bivariate
open a6J.a6M (σ)
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:a5j}{Γ:Finset K}
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
def qrj(k:Type)[Field k][Algebra k E](x y:E)(n' H N:ℚ):Prop:=
 ∀P:(Polynomial (Polynomial k)),Prime P→aevalAeval x y P=0 →
  0<P.natDegree→ P.natDegree≤111→0<horizontal P →
  finrank k (qrl k x y (horizontal P) P.natDegree).range =
   horizontal P*P.natDegree+horizontal P+P.natDegree →
  ∃δ:ℚ,0≤δ∧δ*finrank k E ≤
   ((horizontal P:ℚ)*P.natDegree+horizontal P+P.natDegree)*
    ((horizontal P:ℚ)*n'+(P.natDegree:ℚ)*H) ∧
   N≤89/10*P.natDegree*(aae.p*horizontal P+δ)+P.natDegree
theorem qrk(f:R →ₐ[Ω] E)(w:K):
  (minpoly (Generic 1) (conjugate f w)).natDegree =
   (minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree:=by
 rw[conjugate,IsScalarTower.algebraMap_apply Ω (Generic 1) E]
 exact Pair.uwU ..
variable{F:Type} [Field F][Algebra (Generic 1) F][Module.Finite (Generic 1) F]
variable{x y:F}{e:F →ₐ[Generic 1] E}
variable{u:ℚ}
theorem aAx.dHd(h:aAx J G w Γ)(hf:Fibre J f)
  (hx:e x=conjugate f w)(hy:e y=f (MvPolynomial.X 0))
  (hg:Algebra.adjoin (Generic 1) ({x,y}:Set F)= ⊤)
  (hd:hGL J<(bb9:ℚ)*gdJ J)
  (hr:qrj (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
   (hGL J) (hGH J) Γ.card):
  aae.dQH (Generic 1) x y (hGL J) (hGH J) Γ.card:=by
 refine⟨hg,h.d5m hf hy,?_,h.qrr hf hx hy,?_,?_⟩
 · intro P hp he hz _ hle
   apply h.nkG hf
   rw[←hy,minpoly.algHom_eq _ e.injective]
   exact(Pair.dOj hp.ne_zero he hz).trans (hle.trans (by decide))
 · intro P hp he hz
   left
   have hl:=(hf.qrw h.size.le h.afs).resolve_right (not_le.mpr hd)
   have ha:(minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree≤horizontal P:=by
    rw[←qrk f w,←hx,minpoly.algHom_eq _ e.injective]
    exact Pair.qrv hp.ne_zero he hz
   have ha':((minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree:ℚ)≤horizontal P:=
    Nat.cast_le.mpr ha
   change (Γ.card:ℚ)≤hGL J+aae.p*_ at hl
   linarith only[hl,mul_le_mul_of_nonneg_left ha' aae.p_pos.le]
 · intro P hp he hj ha hn hg
   have hj':P.natDegree≤111:=by
    have ht:=hn.vertical
    have hu:(P.natDegree:ℚ)<112:=by linarith only[ht]
    exact Nat.le_of_lt_succ (by exact_mod_cast hu)
   rw[←hx,←hy] at hr
   obtain⟨δ,hδ,h₁,h₂⟩:=hr P hp (by rw[←Pair.qrm e,he,map_zero]) hj hj' ha
    (by rw[Pair.qrp e];exact hg)
   have hm:finrank (Generic 1) F≤finrank (Generic 1) E:=
    LinearMap.finrank_le_finrank_of_injective (f:=e.toLinearMap) e.injective
   exact⟨δ,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hδ).trans h₁,h₂⟩
theorem aAx.bound(h:aAx J G w Γ)(hf:Fibre J f)
  (hc:aae.hGu u (gdJ J) (hGL J) (hGH J))
  (hr:qrj (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
   (hGL J) (hGH J) Γ.card):
  (Γ.card:ℚ)≤aae.aav u (gdJ J) (hGL J) (hGH J):=by
 rcases lt_or_ge (hGL J) ((bb9:ℚ)*gdJ J) with hd|hd
 · apply Pair.via (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
   intro F _ _ _ e x y hx hy hg
   have hm:(finrank (Generic 1) F:ℚ)≤gdJ J:=by
    rw[hf.degree]
    exact Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective
     (f:=e.toLinearMap) e.injective)
   apply le_trans _ (aae.nrZ hm)
   apply(h.dHd hf hx hy hg hd hr).bound
   exact⟨hc.time,Nat.cast_pos.mpr finrank_pos,hc.reverse,hc.height,hc.cap⟩
 · have hn:(finrank (Generic 1) E:ℚ)≤1000:=by
    have hh:=(mul_le_mul_of_nonneg_right hc.time hc.reverse).trans hc.cap
    rw[hf.degree] at hd
    unfold aae.p at hh
    norm_num[bb9] at hd
    linarith only[hd,hh]
   exact(h.d5m hf (e:=AlgHom.id (Generic 1) E) (y:=f (MvPolynomial.X 0)) rfl
    (by exact_mod_cast hn)).trans hc.value
end ahk.Geo
end
end
/- IrisGeoCensus -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open Module baw.baA abk.Geometry
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open lMK
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:a5j}{Γ:Finset K}
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
theorem aAx.relation(h:aAx J G w Γ)(hf:Fibre J f):
  qrj (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
   (hGL J) (hGH J) Γ.card:=by
 intro P hP hz hj hj' ha hr
 have hg:ahk.lMK.aAv P (horizontal P) P.natDegree:=⟨le_rfl,le_rfl⟩
 obtain⟨t,Q,δ,ht,hQ,hb,hh⟩:=h.delta hf hP.ne_zero hg hz hr
 refine⟨δ,Nat.cast_nonneg _,hh,?_⟩
 have hn:=qry bb9 hg hP hj ht hQ
 have hm:=hf.bk3 P hg hz hQ
 obtain⟨_,_,p,hl,hh,hΓ⟩:=h.input
 have he:1≤bb9*horizontal P+δ:=
  le_trans (Nat.mul_pos (by decide) ha) (Nat.le_add_right _ _)
 have hv:=p.m6U hl hh hΓ hn (qrx _ hb) he hj (hj'.trans (by decide))
  (fun z hz=>(qru w z Q G).symm.trans (h.afs z hz _ hm))
 rw[Nat.cast_add,Nat.cast_mul,show(bb9:ℚ)=aae.p by norm_num[bb9,aae.p]] at hv
 exact hv
theorem aAx.hGE(h:aAx J G w Γ){u:ℚ}
  (hc:aae.hGu u (gdJ J) (hGL J) (hGH J)):
  (Γ.card:ℚ)≤aae.aav u (gdJ J) (hGL J) (hGH J):=by
 apply gd4 h.prime h.size h.seed
 intro E _ _ _ _ _ f hf
 exact h.bound hf hc (h.relation hf)
end ahk.Geo
end
end
end
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open ahk.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:aeP μ}
variable{k l:ℕ}
local notation "unitC" => baw.avW.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open ahk.Dual (Entry Family Phase dQA val)
open ahk.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:dQA}
variable{ρ:Entry}
variable{tab:aeP (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Certificate.Data
open dZX.dZY (dZ1)
variable{g:a5j}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule a6C.L dZ1}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
/- AtlasPanel71 -/
section
theorem uwW(hn:middle≤τ):57/10000≤τ-start:=by
 unfold middle start at *
 norm_num[Dual.val,Dual.unit,Certificate.rat] at hn ⊢
 linarith
theorem kDB.upper(sd:kDB p c E)(hm:τ≤d3c):τ-start≤kCt (val p.gap):=by
 refine le_min ?_ ((sub_le_sub hm (le_refl start)).trans (by norm_num[start,d3c,Dual.val,Dual.unit,Certificate.rat]))
 refine(sub_le_sub hm (le_refl start)).trans (le_trans ?_ sd.first)
 norm_num[start,d3c,Dual.val,Dual.unit,Certificate.rat]
theorem fAB.ul1(ss:fAB N G C E p tab)(sd:kDB p c E)
  (l:hEU)(hf:Focus N l.π fyS (adu l.o aEO) (unitC C) 4 tab)
  (hp:Child J k)(hl:hHr N C J k start (val p.gap) Dual.gap (τ-start))
  (hm:τ≤d3c)(hn:middle≤τ):
  l.cfa E Dual.gap (τ-start) J k≤(8477/200):=by
 have hh:=l.kCH (U₀:=univ (α:=Unit)) (M:=fun _=>J) (d₀:=fun _=>k)
  (t:=fun _=>τ-start) ss.weights ss.scale ss.kEH.gap Dual.ulZ.le hf
  (fun _ _ _ _ _=>Subsingleton.elim ..) (fun _ _=>hp) (fun _ _=>hl)
  (fun _ _=>le_trans (by norm_num) (uwW hn)) (fun _ _=>sd.upper hm)
 apply sd.cap (rows:=tab)
 simpa only[sum_const,card_univ,Fintype.card_unit,one_smul] using hh
theorem fAB.sizes(ss:fAB N G C E p tab)(sd:kDB p c E)
  (hp:hEX J)(hl:hHr N C J 1 start (val p.gap) Dual.gap (τ-start))
  (hm:τ≤d3c)(hn:middle≤τ):
  hF3 J≤3490000∧hFx J<bb9:=by
 have h:=ss.ul1 sd kEI ss.right (.inr ⟨rfl,hp⟩) hl hm hn
 change (τ-start)*((hF3 J+Dual.A*hFx J)/(4*Dual.A*Dual.V*E))≤(8477/200) at h
 rw[←mul_div_assoc,div_le_iff₀ (show 0<4*Dual.A*Dual.V*E by
  have:=Dual.ulD;have:=Dual.hHe;have:=ss.scale.aaS;positivity)] at h
 have hj:0≤hF3 J:=kEI.hFW hp
 have hz:0≤hFx J:=gdM swZ hp.size.le
 have h':=(mul_le_mul_of_nonneg_right (uwW hn)
  (add_nonneg hj (mul_nonneg Dual.ulD.le hz))).trans h
 have he:=sd.high
 norm_num[Dual.A,Dual.V,Dual.E₁,bb9] at h' he ⊢
 constructor<;>linarith only[hj,hz,h',he]
theorem fAB.ak5(ss:fAB N G C E p tab)(sd:kDB p c E)
  (hp:hEX J)(hl:hHr N C J 1 start (val p.gap) Dual.gap (τ-start))
  (hm:τ≤d3c)(hn:middle<τ)
  (hg:On g w₀ J Γ')(pk:Packet g w₀ Γ h)(ht:ujQ c h)(hΓ:Γ'⊆Γ):
  Panel J c g w₀ Γ':=by
 obtain⟨hj,hz⟩:=ss.sizes sd hp hl hm hn.le
 exact hp.ak5 (ss.uk9 sd hp hl hm hn) hj hz hg pk ht hΓ sd.agx sd.high hn
end
/- AtlasLine71 -/
section
def hGU:ℚ:=9/20000
def hG2(τ:ℚ):=τ-hGU
theorem uwX(τ:ℚ):hG2 τ=τ-start+Dual.gap:=by
 norm_num[hG2,hGU,start,Dual.val,Dual.unit,Certificate.rat,Dual.gap]
 ring
theorem uwY(hn:middle≤τ):155/20000≤hG2 τ:=by
 rw[uwX,Dual.gap]
 linarith only[uwW hn]
theorem uwN(l:hEU)(he:0<E)
  (hc:l.cfa E Dual.gap (τ-start) P 0≤(8477/200)):
  hG2 τ*l.count P*Dual.gap≤(8477/200)*(4*l.β*Dual.V*E)*E:=by
 have hh:=l.β_pos
 have hv:=Dual.hHe
 change (τ-start+Dual.gap)*Dual.gap*(l.count P/(4*l.β*Dual.V*E^2))≤(8477/200) at hc
 rw[←mul_div_assoc,div_le_iff₀ (by positivity)] at hc
 rw[uwX]
 linarith only[hc]
theorem fAB.uwO(ss:fAB N G C E p tab)(sd:kDB p c E)
  (hp:Line J)(hl:hHr N C J 0 start (val p.gap) Dual.gap (τ-start))
  (hm:τ≤d3c)(hn:middle≤τ):
  gdJ J<bb9∧aae.hGu (hG2 τ) (gdJ J) (hGL J) (hGH J):=by
 have q:Child J 0:= .inl ⟨rfl,hp⟩
 have h₁:=uwN kEw ss.scale.aaS (ss.ul1 sd kEw ss.left q hl hm hn)
 have h₂:=uwN kEI ss.scale.aaS (ss.ul1 sd kEI ss.right q hl hm hn)
 have hleft:hG2 τ*gdJ J≤15/2000*aae.p:=
  le_of_mul_le_mul_right (h₁.trans sd.frame.forward) Dual.ulZ
 have hright:hG2 τ*hGL J≤551/10000*aae.p:=
  le_of_mul_le_mul_right (h₂.trans sd.frame.cap) Dual.ulZ
 have he:0<gdJ J:=lt_of_lt_of_le (by norm_num) (hGK hp.prime hp.size hp.seed)
 have hr:0≤hGL J:=gdM (l:=[T]) (by simpa[hEW] using hGD) hp.size.le
 refine⟨?_,uwY hn,he,hr,hGJ hp.size.le,hright⟩
 have hh:=(mul_le_mul_of_nonneg_right (uwY hn) he.le).trans hleft
 norm_num[aae.p,bb9] at hh ⊢
 linarith only[hh]
def uwL(J:Ideal R)(hd:dim J≤1)(τ N:ℚ):Dual.Curve:=
 ⟨Dual.main (hG2 τ) (gdJ J) (hGL J) (hGH J) N,gdJ J,le_max_left _ _,ggN hd⟩
def urP(J:Ideal R)(τ:ℚ):=
 aae.error (hG2 τ) (gdJ J) (hGL J) (hGH J)
theorem npu(J:Ideal R)(hd:dim J≤1)(τ N:ℚ):
  N≤(uwL J hd τ N).N*aae.scale+urP J τ:=by
 rw[←sub_le_iff_le_add]
 exact(div_le_iff₀ aae.gj8).mp (le_max_right (0:ℚ) ((N-urP J τ)/aae.scale))
theorem fAB.curve(ss:fAB N G C E p tab)(sd:kDB p c E)
  (hp:Line J)(hl:hHr N C J 0 start (val p.gap) Dual.gap (τ-start))
  (hm:τ≤d3c)(hn:middle≤τ)
  (hg:On g w₀ J Γ')(pk:Packet g w₀ Γ h)(ht:ujQ c h)(hΓ:Γ'⊆Γ):
  (uwL J hp.size.le τ Γ'.card).Main τ:=by
 obtain⟨hj,hz⟩:=ss.uwO sd hp hl hm hn
 have ht':aAx J g w₀ Γ':=⟨hp.prime,hp.size,hp.seed,hp.value,hp.other,hj,hg,
  Γ,h,pk,ht.low,ht.high,hΓ⟩
 apply max_le
 · exact div_nonneg (mul_nonneg (mul_nonneg (aae.μ_pos _).le aae.p_pos.le) hz.degree.le)
    aae.gj8.le
 apply div_le_div_of_nonneg_right _ aae.gj8.le
 exact sub_le_iff_le_add.mpr (ht'.hGE hz)
end
end ahk.Geo
end
end
/- AtlasSpace71 -/
section
noncomputable section
namespace baw.baA
open Finset abk.Geometry
open scoped Classical
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→hJd τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
variable{L:ι→Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable{lim:κ→ℕ}{ℓ:ι→ℚ}
variable[Infinite F]
variable{μ:ℚ}{rows:ahk.aeP μ}
theorem Focus.aLs (h : Focus N π e lim Λ n rows) :
    μ ≤ height N π Λ ⊥ := by
  have hh : rows.hHt (ahk.aha 1 0) (height N π Λ ⊥) := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) h.hE4.unit.le,?_⟩
    intro i hi hr
    rw [ahk.aha,Nat.cast_zero,zero_div] at hr
    obtain ⟨t,d,ht,he,hq⟩ := h.axa _ hi hr
    rw [←he]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (aCN.high hq.d3a ht)) h.hE4.unit.le
  simpa using rows.integrate (N:=1) (by decide) (x:=fun _ => height N π Λ ⊥)
    (fun j hj => by have : j=0 := by omega
                    subst j;exact hh)
theorem Focus.full(h:Focus N π e lim Λ n rows)(hm:0<μ):
  (0:ℚ)<fzb n lim∧Fintype.card τ=n ∧
  deg ⊥ (fy4 e F lim)=(fzb n lim:ℚ):=by
 have hr:=(mul_pos hm rows.pos).trans_le rows.total
 have he:∃i∈range rows.n,0<rows.R i:=by
  by_contra! hn
  exact hr.not_ge (sum_nonpos hn)
 obtain⟨i,hi,hp⟩:=he
 obtain⟨t,d,ht,he,hq⟩:=h.axa _ (mem_range.mp hi) hp
 have hs:d 0=fzb n lim:=hq.volume
 rw[←hs]
 exact⟨Nat.cast_pos.mpr (hq.d3a.positive 0 (Nat.zero_le _)),hq.size,hq.d3a.fyK.2⟩
theorem Focus.total(h:Focus N π e lim Λ n rows)(hm:0<μ)
  (hn:∀i∈U, ∀j∈U,L i≤L j→i=j)
  (hh:∀i∈U,boa N π (fy4 e F lim) Λ (fzb n lim) n (L i) (z i) (q i) (k i) (low i))
  (hd:∀i∈U, ∀j<n,k i≤j→z i≤low i (j+1))
  (hy:∀i∈U,low i n≤μ)
  (ha:∀i∈U,z i≤a):
  ∑i∈U,arh a (z i) (low i) (q i) (k i) n≤1:=by
 obtain⟨hW,hcard,hdeg⟩:=h.full hm
 have ht:=h.hE4.inside (g:=1) hW (hFj ..) (show(⊥ : Ideal B).IsPrime from inferInstance)
  (by rw[pwB,hcard]) (le_refl n) hcard hn hh
  (by
   intro i hi
   obtain⟨m,⟨Q⟩,hb⟩:=(hh i hi).fAl
   exact⟨m,Q,hb,Q.initial.ge⟩)
  hd (fun i hi=>(hy i hi).trans h.aLs) ha
 rw[tsub_self,pow_zero,div_one,mul_one,hdeg] at ht
 exact le_of_mul_le_mul_right (ht.trans_eq (one_mul _).symm) hW
end baw.baA
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open ahk.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:aeP μ}
variable{k l:ℕ}
local notation "unitC" => baw.avW.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open ahk.Dual (Entry Family Phase dQA val)
open ahk.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:dQA}
variable{ρ:Entry}
variable{tab:aeP (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
/- AtlasCeiling71 -/
section
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Certificate.Data
open dZX.dZY (dZ1)
variable{g:a5j}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule a6C.L dZ1}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
def uwQ:ℚ:=start+val 5698460
def uwS:ℚ:=val 12238600
theorem uwR:uwQ≤uwS:=by
 norm_num[uwQ,uwS,start,Dual.val,Dual.unit,Certificate.rat]
theorem aiN:d3c<uwQ:=by
 norm_num[uwQ,d3c,start,Dual.val,Dual.unit,Certificate.rat]
theorem uwT:0<uwS:=Dual.val_pos (by decide)
theorem uwP:middle<d3c:=by
 norm_num[middle,d3c,Dual.val,Dual.unit,Certificate.rat]
theorem uwV:start< middle:=by
 norm_num[middle,start,Dual.val,Dual.unit,Certificate.rat]
theorem lGN.uwQ(ht:lGN N C P start (val p.gap) τ)(sd:kDB p c E):
  lGN N C P start (val 5698460) τ:=
 ⟨ht.1,fun J hj hl hd=>(add_le_add_right sd.first _).trans (ht.2 J hj hl hd)⟩
local instance:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
theorem fAB.parents(ss:fAB N G C E p tab)(sd:kDB p c E)
  (l:hEU)(hf:Focus N l.π fyS (adu l.o aEO) (unitC C) 4 tab)
  (hn:Set.InjOn M U₀)(hp:∀i∈U₀,Parent (M i) (ax i))
  (ht:∀i∈U₀,lGN N C (M i) start (val p.gap) τ)(hm:τ≤d3c):
  (∑i∈U₀,l.a9j E (ax i) (M i))*((uwS-τ)*(uwQ-τ))≤E*Dual.V:=by
 have hs:τ≤uwQ:=hm.trans aiN.le
 have ha:=hs.trans uwR
 have he:=hf.total (L:=fun i=>l.image (M i)) (z:=fun _=>τ) (k:=fun _=>2)
  (q:=fun i=>l.a9j E (ax i) (M i)/(E*Dual.V)) (a:=uwS)
  (low:=fun _=>usZ uwS start (val 5698460))
  (uwT.trans_le sd.minimum)
  (U:=U₀)
  (by
   intro i hi j hj h
   have h₁:=hp i hi
   have h₂:=hp j hj
   have h₃:=l.compare h₁.prime (l.ind h₁.prime h₁.dGM) h₂.prime (l.ind h₂.prime h₂.dGM) h
   exact hn hi hj (hJX h₁.prime h₂.prime.ne_top h₃ (by rw[h₁.size,h₂.size])))
  (fun i hi=>l.uvi ss.weights ss.scale (hp i hi) ((ht i hi).uwQ sd) _)
  (fun _ _ j hj hk=>by interval_cases j;exact hs;exact ha)
  (fun _ _=>sd.minimum) (fun _ _=>ha)
 simp only[us0,show min uwS (start+val 5698460)=uwQ from min_eq_right uwR,
  ←sum_mul,←sum_div,div_mul_eq_mul_div] at he
 exact(div_le_one (mul_pos ss.scale.aaS Dual.hHe)).mp he
theorem fAB.af6(ss:fAB N G C E p tab)(sd:kDB p c E)
  (l:hEU)(hf:Focus N l.π fyS (adu l.o aEO) (unitC C) 4 tab)
  (hp:Parent P axis)(ht:lGN N C P start (val p.gap) τ)(hm:τ≤d3c):
  l.a9j E axis P≤6150:=by
 have hh:=ss.parents sd l hf (U₀:=univ (α:=Unit)) (M:=fun _=>P) (ax:=fun _=>axis)
  (fun _ _ _ _ _=>Subsingleton.elim ..) (fun _ _=>hp)
  (fun _ _=>⟨ht.1.trans hm,ht.2⟩) (le_refl d3c)
 have he:=sd.high
 norm_num[uwS,uwQ,d3c,start,Dual.val,Dual.unit,Certificate.rat,Dual.V,Dual.E₁] at hh he
 linarith only[hh,he]
end
/- AtlasBoardSource71 -/
section
theorem kEz{Q Q':aeH}(h:Lens.ido Q U₀ M count)
  (hL:Q'.L=Q.L)(hA:Q'.A=Q.A):Lens.ido Q' U₀ M count:=by
 intro F hf hx hb
 rw[hL,hA]
 exact h _ hf hx hb
theorem uwb.kEE{f:ℚ}(h:uwb N C E s P axis ρ)
  (hf:2*f≤uv9)(he:ρ.family≠ .base):f*ρ.G≤ρ.N:=by
 have hv:=mul_le_mul_of_nonneg_right hf h.basic.degree
 have ha:=mul_le_mul_of_nonneg_left h.front (show 0≤uv9 from Dual.gcn _)
 linarith only[hv,ha,(h.uwk he).1]
theorem uwb.kEF{f:ℚ}(h:uwb N C E s P axis ρ)
  (hf:f≤uv8)(he:ρ.family≠ .base):f*ρ.H≤ρ.N:=
 (mul_le_mul_of_nonneg_right (hf.trans (by norm_num[uv8,uv9,Dual.val,
  Dual.unit,Certificate.rat])) h.basic.height).trans (h.uwk he).1
theorem uwb.kEG{f:ℚ}(h:uwb N C E s P axis ρ)
  (hf:f≤uv8)(he:ρ.family≠ .base):f*ρ.J≤ρ.N:=
 (mul_le_mul_of_nonneg_right hf h.basic.reverse).trans (h.uwk he).2
theorem azl.moment{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
  (h:azl N C E (val p.gap) U₀ M ax u)(ss:fAB N G C E p tab)(l₀:Lens τ ι ν)
  {Q:aeH}(hc:l₀.Compatible Q E)
  (hF:Focus N l₀.π l₀.u l₀.lim (unitC C) (l₀.n+2) tab)
  (hz:Lens.ido Q U₀ M (fun i=>(u i).N))
  (filter:Family→Bool)(f:Entry→ℚ)(hb:filter .base=false)
  (hn:∀i∈U₀,0≤f (u i))
  (ha:∀i∈U₀,M i≠ ⊥ → f (u i)=l₀.aav E (ax i) (M i))
  (hp:∀i∈U₀,(u i).family≠ .base→Q.f*f (u i)≤(u i).N)
  (hg:∀i∈U₀,filter (u i).family→l₀.h4A Q (M i)):
  Q.Source ℕ tab U₀ (fun i=>if filter (u i).family then f (u i) else 0)
   (fun i=>(u i).t) (fun i=>(u i).N):=by
 have hne (i:κ) (hi:i∈U₀) (he:filter (u i).family):M i≠ ⊥ := by
  intro h₀
  rw[((h.has i hi).zero h₀).1,hb] at he
  contradiction
 apply l₀.source (M:=M) (ax:=ax) ss.weights ss.scale hc hF ss.box _ _ _ _ _ hz
 · intro i hi;split;exact hn i hi;exact le_rfl
 · exact fun i hi=>(Dual.gcn _).trans (h.has i hi).basic.time
 · intro i hi
   split
   next he=>exact hp i hi (by intro he';rw[he',hb] at he;contradiction)
   rw[mul_zero]
   exact(h.has i hi).basic.afs
 · intro i hi hn' j hj hm
   split at hn'<;>[skip;contradiction]
   split at hm<;>[skip;contradiction]
   exact h.inj (mem_filter.mpr ⟨hi,hne i hi (by assumption)⟩)
    (mem_filter.mpr ⟨hj,hne j hj (by assumption)⟩)
 intro i hi hn'
 split at hn'<;>[skip;contradiction]
 have he:filter (u i).family:=by assumption
 have hm:=hne i hi he
 rw[ite_eq_left he]
 exact⟨(h.has i hi).parent hm,ha i hi hm,hg i hi he,((h.has i hi).a4b hm).1⟩
end
/- AtlasBoard71 -/
section
theorem azl.sources(h:azl N C E (val p.gap) U₀ M ax u)
  (ss:fAB N G C E p tab)
  (hs:Lens.ido p.G U₀ M (fun i=>(u i).N))
  (hL:∀i∈U₀,Dual.Local c D₁ (u i))
  (htot:(∑i∈U₀,(u i).Q)≤x)
  (hr:a6H tab (val 250000) (val p.gap) (val 205000) x):
  Dual.Sources ℕ p c D₁ U₀ u tab x:=by
 have r:=ss.kEH
 have hH:=kEz (Q':=p.H) hs (r.L.2.1.trans r.L.1.symm) r.A.1
 have hg:=kEz (Q':=p.g) hs (r.L.2.2.1.trans r.L.1.symm) r.A.2.1
 have hh:=kEz (Q':=p.h) hs (r.L.2.2.2.trans r.L.1.symm) r.A.2.2
 refine⟨fun i hi=>(h.has i hi).basic,hL,htot,hr,?_,?_,?_,?_,?_,?_,?_⟩
 · exact h.moment ss kEv r.G ss.base hs Family.gcc Entry.G rfl
    (fun i hi=>(h.has i hi).basic.degree) (fun i hi=>(h.has i hi).degree)
    (fun i hi=>(h.has i hi).kEE r.fg) (fun i hi=>(h.has i hi).kind.sG r)
 · exact h.moment ss kEw.lens (r.H kEw) ss.left hH Family.gce Entry.H rfl
    (fun i hi=>(h.has i hi).basic.height) (fun i hi=>(h.has i hi).height)
    (fun i hi=>(h.has i hi).kEF r.fh) (fun i hi=>(h.has i hi).kind.sH r)
 · exact h.moment ss kEI.lens (r.H kEI) ss.right hH Family.gcf Entry.J rfl
    (fun i hi=>(h.has i hi).basic.reverse) (fun i hi=>(h.has i hi).reverse)
    (fun i hi=>(h.has i hi).kEG r.fh) (fun i hi=>(h.has i hi).kind.sJ r)
 · exact h.moment ss kEv r.g ss.base hg Family.gcl Entry.G rfl
    (fun i hi=>(h.has i hi).basic.degree) (fun i hi=>(h.has i hi).degree)
    (fun i hi=>(h.has i hi).kEE r.fg') (fun i hi=>(h.has i hi).kind.g r)
 · exact h.moment ss kEw.lens r.h ss.left hh Family.gcm Entry.H rfl
    (fun i hi=>(h.has i hi).basic.height) (fun i hi=>(h.has i hi).height)
    (fun i hi=>(h.has i hi).kEF r.fh') (fun i hi=>(h.has i hi).kind.h r)
 · exact h.kBy ss kEw ss.left (fun i hi=>(h.has i hi).basic.height)
    (fun i hi=>(h.has i hi).height) (fun i hi he=>((h.has i hi).zero he).2.2.1)
 exact h.kBy ss kEI ss.right (fun i hi=>(h.has i hi).basic.reverse)
  (fun i hi=>(h.has i hi).reverse) (fun i hi he=>((h.has i hi).zero he).2.2.2)
end
/- AtlasDesk71 -/
section
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Certificate.Data
open dZX.dZY (dZ1)
variable{g:a5j}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule a6C.L dZ1}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open Certificate (Bin Table hJ7 kBw)
variable{b₀:Bin}
def uwK(p:Parameters):= ∃b₀:Bin,
 Bin.Valid.{0,0,0,0,0,0,0,0,0} b₀ p∧b₀.table.H (b₀.table.size-1)≤525*100000000∧b₀.table.B (b₀.table.size-1)≤1496*100000000∧ ∀L:aeP (val p.mass),hJ7 L 1024 100000000 b₀.X
theorem uwM{T:Certificate.Table}{f:ℕ→ℕ}(hT:T.Valid)
  (hw:kBw U₀ w t 100000000 T.size T.right f)
  (ht:∀i∈U₀,t i≤d3c)(hf:∀i<T.size,f i≤n*100000000):
  (∑i∈U₀,w i)≤(n:ℚ):=by
 have hn:=Nat.sub_lt hT.pos (show 0<1 by decide)
 have hh:=hw _ hn
 change (∑j∈U₀ with t j≤val (T.right (T.size-1)),w j)≤val (f (T.size-1)) at hh
 rw[filter_true_of_mem (fun i hi=>(ht i hi).trans (Dual.val_le.mpr hT.last))] at hh
 exact hh.trans ((Dual.val_le.mpr (hf _ hn)).trans_eq (Dual.gcq n))
theorem uwK.kBy(h:uwK p)(hm:kBv U₀ w t start d3c)
  (hh:kBq tab start (val p.gap) (p.G.E*p.G.V) U₀ w t):
  (∑i∈U₀,w i)≤1496:=by
 obtain⟨b,hv,_,hb,hx⟩:=h
 have q:=hv.kBy (hx tab) hh hm
 have hn:=Nat.sub_lt hv.aSW.pos (show 0<1 by decide)
 have hs:=q.kBG _ hn
 change (∑j∈U₀ with t j≤val (b.table.right (b.table.size-1)),w j) ≤
  val (b.table.B (b.table.size-1)) at hs
 rw[filter_true_of_mem (fun i hi=>(hm.hi i hi).trans (Dual.val_le.mpr hv.aSW.last))] at hs
 exact_mod_cast hs.trans ((Dual.val_le.mpr hb).trans_eq (Dual.gcq 1496))
theorem uwK.gcc(h:uwK p)(hh:p.G.Source ℕ tab U₀ w t count)
  (ht:∀i∈U₀,t i≤d3c):
  (∑i∈U₀,w i)≤413:=by
 obtain⟨b,hv,_,_,hx⟩:=h
 have q:=hv.gcc (hx tab) hh
 exact_mod_cast uwM (n:=413) hv.aSW q ht (fun i hi=>(hv.aSW.row i hi).2.2.2.2.1)
theorem uwK.gce(h:uwK p)(hh:p.H.Source ℕ tab U₀ w t count)
  (ht:∀i∈U₀,t i≤d3c):
  (∑i∈U₀,w i)≤525:=by
 obtain⟨b,hv,hc,_,hx⟩:=h
 have q:=hv.gce (hx tab) hh
 have hn:=Nat.sub_lt hv.aSW.pos (show 0<1 by decide)
 have hm:=q _ hn
 change (∑j∈U₀ with t j≤val (b.table.right (b.table.size-1)),w j) ≤
  val (b.table.H (b.table.size-1)) at hm
 rw[filter_true_of_mem (fun i hi=>(ht i hi).trans (Dual.val_le.mpr hv.aSW.last))] at hm
 exact_mod_cast hm.trans ((Dual.val_le.mpr hc).trans_eq (Dual.gcq 525))
theorem uwK.kBJ(h:uwK p)(hh:p.g.Source ℕ tab U₀ w t count)
  (ht:∀i∈U₀,t i≤d3c)(hl:∀i∈U₀,start≤t i):
  (∑i∈U₀,w i)≤831:=by
 obtain⟨b,hv,_,_,hx⟩:=h
 have q:=hv.kBJ (hx tab) hh ⟨hh.nonneg,hl,ht⟩
 exact_mod_cast uwM (n:=831) hv.aSW q.kBG ht (fun i hi=>(hv.aSW.row i hi).2.2.2.2.2.2.1)
theorem fAB.fRe(ss:fAB N G C E p tab)(hd:uwK p)
  (l:hEU)(hf:Focus N l.π fyS (adu l.o aEO) (unitC C) 4 tab)
  (hn:Set.InjOn M U₀)(hp:∀i∈U₀,Parent (M i) (ax i))
  (ht:∀i∈U₀,lGN N C (M i) start (val p.gap) (t i))
  (hz:∀i∈U₀,start≤t i)(hm:∀i∈U₀,t i≤d3c):
  (∑i∈U₀,l.a9j E (ax i) (M i))≤1496:=by
 apply hd.kBy (tab:=tab) ⟨fun i hi=>l.hF7 ss.scale.aaS (hp i hi),hz,hm⟩
 rw[ss.kEH.G.agl,ss.kEH.G.volume]
 exact l.kBy ss.weights ss.scale (Dual.gcn _) ss.kEH.gap hf hn hp ht hz
theorem fAB.bm1(ss:fAB N G C E p tab)(hd:uwK p)
  (l:hEU)(hf:Focus N l.π fyS (adu l.o aEO) (unitC C) 4 tab)
  (hp:Parent P axis)(ht:lGN N C P start (val p.gap) τ)(hz:start≤τ)
  (hm:τ≤d3c):l.a9j E axis P≤1500:=by
 apply le_trans (b:=(1496:ℚ)) _ (by norm_num)
 simpa using ss.fRe hd l hf (U₀:=univ (α:=Unit)) (M:=fun _=>P) (ax:=fun _=>axis)
  (t:=fun _=>τ) (fun _ _ _ _ _=>Subsingleton.elim ..) (fun _ _=>hp)
  (fun _ _=>ht) (fun _ _=>hz) (fun _ _=>hm)
end
end ahk.Geo
end
end
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
open ahk.Dual (val)
open ahk.Certificate (Parameters)
variable{G C:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}
variable{p:Parameters}{tab:aeP (val p.mass)}
local notation "unitC" => baw.avW.factor
theorem fAB.cross(ss:fAB N G C E p tab){i t j:ℕ}{d f:ℕ→ℕ}
  (hi:i<tab.n)(ht:(t:ℚ)/unitC C=tab.level i)
  (hj:(j:ℚ)/unitC C=tab.level i)
  (q:fyv fzd (adu fy2 aEO)
   (fyZ (Generic 2) (dIt slots Ω) (N.V t)) 3 (tab.R i) d)
  (u:fyv fyS (adu fy3 aEO)
   (fyZ (Generic 1) (dIt fza Ω) (N.V j)) 4 (tab.R i) f):
  tab.R i≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃:=by
 obtain⟨k,hk,hr⟩:=ss.raw i hi
 have hu (a b:ℕ) (he:(a:ℚ)/unitC C=b/unitC C):a=b:=by
  have h:=congrArg (fun x:ℚ=>x*unitC C) he
  simp only[div_mul_cancel₀ _ ss.scale.fac.ne'] at h
  exact_mod_cast h
 have h₁:=hu j t (hj.trans ht.symm)
 have h₂:=hu k t (hk.trans ht.symm)
 subst j k
 exact fzf (ss.box t) hr q u
theorem fAB.fAJ(ss:fAB N G C E p tab){i:ℕ}
  (hi:i<tab.n)(hr:0<tab.R i):
  ∃(t:ℕ) (d f:ℕ→ℕ),t≤N.T∧(t:ℚ)/unitC C=tab.level i ∧
   ∃(q:fyv fzd (adu fy2 aEO)
    (fyZ (Generic 2) (dIt slots Ω) (N.V t)) 3 (tab.R i) d)
    (u:fyv fyS (adu fy3 aEO)
    (fyZ (Generic 1) (dIt fza Ω) (N.V t)) 4 (tab.R i) f),
    tab.R i≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃:=by
 obtain⟨t,d,ht,he,q⟩:=ss.base.axa i hi hr
 obtain⟨j,f,_,hj,u⟩:=ss.left.axa i hi hr
 have hh:j=t:=by
  have h:=congrArg (fun x:ℚ=>x*unitC C) (hj.trans he.symm)
  simp only[div_mul_cancel₀ _ ss.scale.fac.ne'] at h
  exact_mod_cast h
 subst j
 exact⟨t,d,f,ht,he,q,u,ss.cross hi he he q u⟩
end ahk.Geo
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
section
local instance fAE:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable{U V:System}{c f:R}{r:ℚ}{d e:ℕ→ℕ}
theorem fAH(hc:c≠0)(hpr:Primitive V)
  (hf:f∈V)(ht:fyu slots V f)
  (hv:V≤ba8 slots Ω 88021 28892 aEO)
  (q:fyv fyS (adu fAD aEO)
   (fyZ (Generic 1) (dIt fAI Ω) (auB c V)) 4 r d)
  (p:fyv fyS (adu fy3 aEO)
   (fyZ (Generic 1) (dIt fza Ω) (auB c V)) 4 r e):
  ((wt (fsT slots 1) f:ℚ)+1)/277200≤ min 1 (1+4*ratio e 1-4*ratio d 1):=by
 obtain⟨a,ha,ha',haj,hai,has⟩:=fyv.fyR (n:=2) fAC hc hpr hf ht q
 obtain⟨b,hb,hb',hbj,hbi,hbs⟩:=fyv.fyR (n:=2) fyx hc hpr hf ht p
 have ht₃:=fzi (E:=fyS) (adu fAD aEO) ha
 have ht₄:=fzi (E:=fyS) (adu fy3 aEO) hb
 have hd:d 0=fzb 4 (adu fAD aEO):=q.volume
 have he:e 0=fzb 4 (adu fy3 aEO):=p.volume
 have hi:fy3 (.inl 0)=1:=rfl
 have hl:adu fy3 aEO 0=277199:=rfl
 have hi':fAD (.inl 0)=0:=rfl
 have hl':adu fAD aEO 0=3611999:=rfl
 rw[ha',haj,hai,has 0,hi',hl',←hd] at ht₃
 rw[hb',hbj,hbi,hbs 0,hi,hl,←he] at ht₄
 unfold baw.baA.normalized at ht₃ ht₄
 unfold ratio
 push_cast at ht₃ ht₄
 rw[mul_div_right_comm] at ht₃ ht₄
 have h₀:(wt (fsT slots 0) f:ℚ)≤3611999:=by
  exact_mod_cast (show wt (fsT slots 0) f≤3611999 from ((ba9 slots).mp (hv hf)).2.2 0)
 have h₁:(wt (fsT slots 1) f:ℚ)≤277199:=by
  exact_mod_cast (show wt (fsT slots 1) f≤277199 from ((ba9 slots).mp (hv hf)).2.2 1)
 exact le_min (by linarith only[h₁]) (by linarith only[ht₃,ht₄,h₀])
theorem fAG
  (hv:U≤ba8 slots Ω 88021 28892 aEO)
  (hr:r≤6*(finrank Ω U:ℚ)/(92151602049024 * ∏u,((aEO u:ℚ)+1)))
  (q:fyv fyS (adu fAD aEO)
   (fyZ (Generic 1) (dIt fAI Ω) U) 4 r d)
  (p:fyv fyS (adu fy3 aEO)
   (fyZ (Generic 1) (dIt fza Ω) U) 4 r e):
  r≤ min 1 (1+4*p.four.r₁-4*q.four.r₁)*q.four.r₄:=by
 have hn:U≠ ⊥ := by
  intro hz
  have hh:fyZ (Generic 1) (dIt fAI Ω) U= ⊥ := by simp[fyZ,hz]
  apply q.pos
  rw[hh]
  exact bot_unique (fyN (by intro f hf _ _;rw[Submodule.mem_bot] at hf;simp[hf]))
 obtain⟨c,hc,hdiv,hpr⟩:=fzc hn
 let V:=aqm U c
 have hV:V≤ba8 slots Ω 88021 28892 aEO:=
  fun _ h=>fyM slots hc (hv h)
 have:=(fyC slots Ω 88021 28892 aEO).2
 have:Module.Finite Ω V:=Submodule.finiteDimensional_of_le hV
 obtain⟨⟨f,hf⟩,ht⟩:=(fyT slots (show V≠ ⊥ from fyL hn hdiv)).choose
 have he:auB c V=U:=fy1 U hdiv
 have hw:=fAH (d:=d) (e:=e) (r:=r) hc hpr hf ht hV
  (by rw[he];exact q) (by rw[he];exact p)
 have hc':finrank Ω (auB c V)≤(wt (fsT slots 1) f+1) *
   finrank (Generic 1) (fyZ (Generic 1) (dIt fAI Ω) (auB c V)):=by
  rw[fy6 hc,fy0,
   fy6 ((map_ne_zero_iff _ (fyV fAI Ω)).mpr hc)]
  have hh:=fAC.rank MonomialOrder.lex ht.2
  rw[Fin.prod_univ_one] at hh
  exact hh
 rw[he] at hc'
 have hm:=q.aEI MonomialOrder.lex (fAC.fto hv)
 change r≤ min 1 (1+4*ratio e 1-4*ratio d 1)*ratio d 4
 refine hr.trans (le_trans ?_ (mul_le_mul hw hm (by positivity) (le_trans (by positivity) hw)))
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr hc'
 have hl':adu fAD aEO 0=3611999:=rfl
 rw[Fin.prod_univ_one,hl']
 norm_num[Fin.prod_univ_two,aEO] at hh ⊢
 linarith only[hh]
end
section
open ahk.Dual (val)
open ahk.Certificate (Parameters)
variable{G C:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}
variable{p:Parameters}{tab:aeP (val p.mass)}
local notation "unitC" => baw.avW.factor
theorem fAB.fAF(ss:fAB N G C E p tab){i:ℕ}
  (hi:i<tab.n)(hr:0<tab.R i):
  ∃(t:ℕ) (d f:ℕ→ℕ),t≤N.T∧(t:ℚ)/unitC C=tab.level i ∧
   ∃(q:fyv fyS (adu fAD aEO)
    (fyZ (Generic 1) (dIt fAI Ω) (N.V t)) 4 (tab.R i) d)
    (u:fyv fyS (adu fy3 aEO)
    (fyZ (Generic 1) (dIt fza Ω) (N.V t)) 4 (tab.R i) f),
    tab.R i≤ min 1 (1+4*u.four.r₁-4*q.four.r₁)*q.four.r₄:=by
 obtain⟨t,d,ht,he,q⟩:=ss.right.axa i hi hr
 obtain⟨j,f,_,hj,u⟩:=ss.left.axa i hi hr
 obtain⟨k,hk,hm⟩:=ss.raw i hi
 have hu (a:ℕ) (he':(a:ℚ)/unitC C=tab.level i):a=t:=by
  have h:=congrArg (fun x:ℚ=>x*unitC C) (he'.trans he.symm)
  simp only[div_mul_cancel₀ _ ss.scale.fac.ne'] at h
  exact_mod_cast h
 have h₁:=hu j hj
 have h₂:=hu k hk
 subst j k
 exact⟨t,d,f,ht,he,q,u,fAG (ss.box t) hm q u⟩
end
end ahk.Geo
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
local instance t4y:Infinite (Generic 1):=
 Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable{U V:System}{c f F:R}{r:ℚ}{d:ℕ→ℕ}
/-- The loss in first mixed degree for a factor that survives restriction of
the first seed. The normalization is chosen so the whole box has cost 88024. -/
def t4r(f:R):ℚ:=
 3/4*(owe slots f/pwN)+(wt (fsT slots 1) f:ℚ)*88024/(4*277200)
theorem t4u(f:R):0≤t4r f:=
 add_nonneg (mul_nonneg (by norm_num) (div_nonneg (pvx _ _) (by norm_num[pwN])))
  (by positivity)
theorem t4t(hc:c≠0)(hf:f≠0):
  t4r (c*f)=t4r c+t4r f:=by
 simp only[t4r,owe,pvw,wt,
  bcA _ (bcs slots) hc hf,
  bcA _ (bcr slots) hc hf,
  bcA _ (fy8 slots 1) hc hf,Nat.cast_add]
 ring
theorem t4v(hc:c≠0)(n:ℕ):t4r (c^n)=n*t4r c:=by
 unfold t4r owe
 rw[pvw,pvw,f2E (bcs slots) hc,f2E (bcr slots) hc,
  f2E (fy8 slots 1) hc]
 push_cast
 ring
theorem t4s(hf:f∈ba8 slots Ω 88021 28892 aEO):
  t4r f≤88024-(3/4*(ou2 3 3/pwN)+88024/(4*277200)):=by
 obtain⟨h₁,h₂,h₃⟩:=(ba9 slots).mp hf
 have h₁':(wt (fsQ slots) f:ℚ)≤88021:=by exact_mod_cast h₁
 have h₂':(wt (fsP slots) f:ℚ)≤28892:=by exact_mod_cast h₂
 have h₃':(wt (fsT slots 1) f:ℚ)≤277199:=
  by exact_mod_cast (show wt (fsT slots 1) f≤277199 from h₃ 1)
 norm_num[t4r,owe,pvw,pwN]
 linarith only[h₁',h₂',h₃']
theorem t4w(hc:c≠0)(hpr:Primitive V)
  (hf:f∈V)(ht:fyu slots V f)
  (p:fyv fyS (adu fy3 aEO)
   (fyZ (Generic 1) (dIt fza Ω) (auB c V)) 4 r d):
  ratio d 1*88024=t4r f +
   (3/4*(ou2 3 3/pwN)+88024/(4*277200)):=by
 obtain⟨b,hb,hb',hbj,hbi,hbs⟩:=fyv.fyR (n:=2) fyx hc hpr hf ht p
 have ht₄:=fzi (E:=fyS) (adu fy3 aEO) hb
 have he:d 0=fzb 4 (adu fy3 aEO):=p.volume
 have hi:fy3 (.inl 0)=1:=rfl
 have hl:adu fy3 aEO 0=277199:=rfl
 rw[hb',hbj,hbi,hbs 0,hi,hl,←he] at ht₄
 unfold baw.baA.normalized at ht₄
 rw[mul_div_right_comm] at ht₄
 unfold ratio
 rw[ht₄]
 simp only[t4r,owe,pvw,Nat.cast_add]
 push_cast
 ring
theorem t4x(hv:U≤ba8 slots Ω 88021 28892 aEO)(hF:F≠0)
  (hd:∀f∈U,F∣f)
  (p:fyv fyS (adu fy3 aEO)
   (fyZ (Generic 1) (dIt fza Ω) U) 4 r d):
  p.four.r₁*88024+t4r F≤88024:=by
 have hn:U≠ ⊥ := by
  intro hz
  have hh:fyZ (Generic 1) (dIt fza Ω) U= ⊥ := by simp[fyZ,hz]
  apply p.pos
  rw[hh]
  exact bot_unique (fyN (by intro f hf _ _;rw[Submodule.mem_bot] at hf;simp[hf]))
 have hV:=fyL hn hd
 obtain⟨c,hc,hdiv,hpr⟩:=fzc hV
 let V:=aqm (aqm U F) c
 have hm:auB (F*c) V=U:=by
  rw[show auB (F*c) V=auB F (auB c V) from by
   apply le_antisymm
   · rintro _ ⟨g,hg,rfl⟩
     exact⟨c*g,⟨g,hg,rfl⟩,(mul_assoc F c g).symm⟩
   rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
   exact⟨g,hg,mul_assoc F c g⟩]
  rw[show auB c V=aqm U F from fy1 _ hdiv,
   fy1 _ hd]
 have hsub:V≤ba8 slots Ω 88021 28892 aEO:=
  fun _ h=>fyM slots hc (fyM slots hF (hv h))
 have:=(fyC slots Ω 88021 28892 aEO).2
 have:Module.Finite Ω V:=Submodule.finiteDimensional_of_le hsub
 obtain⟨⟨f,hf⟩,ht⟩:=(fyT slots (show V≠ ⊥ from fyL hV hdiv)).choose
 have hh:=t4w (d:=d) (r:=r) (mul_ne_zero hF hc) hpr hf ht
  (by rw[hm];exact p)
 have hcf:F*(c*f)∈U:=hf
 have hk:=t4s (hv hcf)
 rw[t4t hF (mul_ne_zero hc ht.1),t4t hc ht.1] at hk
 change ratio d 1*88024+t4r F≤88024
 linarith only[hk,hh,t4u c]
variable{N:Net Ω (Fin 5)}{C D:ℕ}{z k:ℚ}
local notation "unitC" => baw.avW.factor
/-- A common factor accumulating after time z forces an affine upper
bound on the first residual of each section. -/
def Shadow(N:Net Ω (Fin 5))(C:ℕ)(z k:ℚ):Prop:=
 ∀{t:ℕ} {r:ℚ} {d:ℕ→ℕ},t≤N.T →
 ∀p:fyv fyS (adu fy3 aEO)
  (fyZ (Generic 1) (dIt fza Ω) (N.V t)) 4 r d,
  p.four.r₁≤1-k*((t:ℚ)/unitC C-z)
theorem t4z(hc:0<C)(hd:0<D)(hk:0≤k)
  (ad3:k*D≤t4r F*C)
  (hb:∀t,N.V t≤ba8 slots Ω 88021 28892 aEO)
  (hn:F≠0)(hf:∀i≤N.T, ∀j:ℕ,
   z*unitC C+(j:ℚ)*D< i→ ∀f∈N.V i,F^(j+1)∣f):
  Shadow N C z k:=by
 intro t r d ht p
 have hC:0<(C:ℚ):=by exact_mod_cast hc
 have hD:0<(D:ℚ):=by exact_mod_cast hd
 have hcu:0<unitC C:=by unfold baw.avW.factor;positivity
 rcases le_or_gt ((t:ℚ)/unitC C) z with h|h
 · linarith only[p.four.bound,mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr h)]
 let y:=((t:ℚ)-z*unitC C)/D
 have hy:0<y:=div_pos (sub_pos.mpr ((lt_div_iff₀ hcu).mp h)) hD
 obtain⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hy).ne'
 have hj₁:(j:ℚ)<y:=Nat.lt_ceil.mp (by rw[hj];omega)
 have hj₂:=Nat.le_ceil y
 rw[hj,Nat.cast_succ] at hj₂
 have hlt:z*unitC C+(j:ℚ)*D<t:=by
  linarith only[(lt_div_iff₀ hD).mp hj₁]
 have hh:=t4x (hb t) (pow_ne_zero (j+1) hn) (hf t ht j hlt) p
 rw[t4v hn,Nat.cast_succ] at hh
 have hs:=mul_le_mul_of_nonneg_left ((div_le_iff₀ hD).mp hj₂) hk
 have hs':=mul_le_mul_of_nonneg_left ad3 (show 0≤(j:ℚ)+1 by positivity)
 have he:((t:ℚ)/unitC C)*unitC C=t:=div_mul_cancel₀ _ hcu.ne'
 unfold baw.avW.factor at *
 apply le_of_mul_le_mul_right _ hC
 linarith only[mul_le_mul_of_nonneg_right hh hC.le,hs,hs',congrArg (fun a:ℚ=>k*a) he]
end ahk.Geo
end
end
section
-- Adapted from the Koala 71.00 proof, with the residual coefficients retained.
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open ahk.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:aeP μ}
variable{k l:ℕ}
local notation "unitC" => baw.avW.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open ahk.Dual (Entry Family Phase dQA val)
open ahk.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:dQA}
variable{ρ:Entry}
variable{tab:aeP (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
section
theorem azl.kEy{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
  (h:azl N C E (val p.gap) U₀ M ax u)(ss:fAB N G C E p tab)(l₀:Lens τ ι ν)
  {Q:aeH}(hc:l₀.Compatible Q E)
  (hz:Lens.ido Q U₀ M (fun i=>(u i).N))
  (filter:Family→Bool)(f:Entry→ℚ)(hb:filter .base=false)
  (hn:∀i∈U₀,0≤f (u i))
  (ha:∀i∈U₀,M i≠ ⊥ → f (u i)=l₀.aav E (ax i) (M i))
  (hp:∀i∈U₀,(u i).family≠ .base→Q.f*f (u i)≤(u i).N)
  (hg:∀i∈U₀,filter (u i).family→l₀.h4A Q (M i)):
  l₀.kCl N C Q tab U₀ (fun i=>if filter (u i).family then f (u i) else 0)
   (fun i=>(u i).t) (fun i=>(u i).N):=by
 have hne (i:κ) (hi:i∈U₀) (he:filter (u i).family):M i≠ ⊥ := by
  intro h₀
  rw[((h.has i hi).zero h₀).1,hb] at he
  contradiction
 apply l₀.kCM (M:=M) (ax:=ax) ss.weights ss.scale hc ss.box _ _ _ _ _ hz
 · intro i hi;split;exact hn i hi;exact le_rfl
 · exact fun i hi=>(Dual.gcn _).trans (h.has i hi).basic.time
 · intro i hi
   split
   next he=>exact hp i hi (by intro he';rw[he',hb] at he;contradiction)
   rw[mul_zero]
   exact(h.has i hi).basic.afs
 · intro i hi hn' j hj hm
   split at hn'<;>[skip;contradiction]
   split at hm<;>[skip;contradiction]
   exact h.inj (mem_filter.mpr ⟨hi,hne i hi (by assumption)⟩)
    (mem_filter.mpr ⟨hj,hne j hj (by assumption)⟩)
 intro i hi hn'
 split at hn'<;>[skip;contradiction]
 have he:filter (u i).family:=by assumption
 have hm:=hne i hi he
 rw[ite_eq_left he]
 exact⟨(h.has i hi).parent hm,ha i hi hm,hg i hi he,((h.has i hi).a4b hm).1⟩
end
section
variable{Q:aeH}{t₀ b₀:ℚ}
theorem fAB.kEA(ss:fAB N G C E p tab)
  (hSh:Shadow N C (Certificate.kvs (val p.gap)) (Certificate.kvt (val p.gap)))
  (hp:kEw.kCk N C tab t₀ (val p.gap) b₀ x)
  (h:kEv.kCl N C Q tab U₀ w t count):
  Q.kBs ℕ 3 tab U₀ w t count t₀ (val p.gap) b₀ x:=by
 refine⟨h.nonneg,h.time,h.agx,?_⟩
 intro I hI hpos i hi hR
 obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.fAJ hi hR
 exact⟨u.four,q.three,hp i hi hR j f hj he u,
  by have hu:=hSh hj u;rwa[he] at hu,.base q.three hc,
  h.axa I hI hpos i hi hR j d hj he q⟩
theorem fAB.kEB(ss:fAB N G C E p tab)
  (hSh:Shadow N C (Certificate.kvs (val p.gap)) (Certificate.kvt (val p.gap)))
  (hp:kEw.kCk N C tab t₀ (val p.gap) b₀ x)
  (h:kEw.lens.kCl N C Q tab U₀ w t count):
  Q.kBs ℕ 4 tab U₀ w t count t₀ (val p.gap) b₀ x:=by
 refine⟨h.nonneg,h.time,h.agx,?_⟩
 intro I hI hpos i hi hR
 obtain⟨j,d,hj,he,u⟩:=ss.left.axa i hi hR
 exact⟨u.four,u.four.toResidual3,hp i hi hR j d hj he u,
  by have hu:=hSh hj u;rwa[he] at hu,.left,
  h.axa I hI hpos i hi hR j d hj he u⟩
theorem fAB.kEC(ss:fAB N G C E p tab)
  (hSh:Shadow N C (Certificate.kvs (val p.gap)) (Certificate.kvt (val p.gap)))
  (hp:kEw.kCk N C tab t₀ (val p.gap) b₀ x)
  (h:kEI.lens.kCl N C Q tab U₀ w t count):
  Q.kBs ℕ 5 tab U₀ w t count t₀ (val p.gap) b₀ x:=by
 refine⟨h.nonneg,h.time,h.agx,?_⟩
 intro I hI hpos i hi hR
 obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.fAF hi hR
 exact⟨u.four,q.four.toResidual3,hp i hi hR j f hj he u,
  by have hu:=hSh hj u;rwa[he] at hu,.right q.four hc,
  h.axa I hI hpos i hi hR j d hj he q⟩
theorem azl.kED(h:azl N C E (val p.gap) U₀ M ax u)
  (ss:fAB N G C E p tab)
  (hs:Lens.ido p.G U₀ M (fun i=>(u i).N))
  (hL:∀i∈U₀,Dual.Local c D₁ (u i))
  (htot:(∑i∈U₀,(u i).Q)≤x)
  (hSh:Shadow N C (Certificate.kvs (val p.gap)) (Certificate.kvt (val p.gap)))
  (hr:kEw.kCk N C tab (val 250000) (val p.gap) (val 205000) x):
  Dual.kBt ℕ p c D₁ U₀ u tab x:=by
 have r:=ss.kEH
 have hH:=kEz (Q':=p.H) hs (r.L.2.1.trans r.L.1.symm) r.A.1
 have hg:=kEz (Q':=p.g) hs (r.L.2.2.1.trans r.L.1.symm) r.A.2.1
 have hh:=kEz (Q':=p.h) hs (r.L.2.2.2.trans r.L.1.symm) r.A.2.2
 refine⟨h.sources ss hs hL htot (hr.kCH ss.left),?_,?_,?_,?_,?_⟩
 · apply ss.kEA hSh hr
   exact h.kEy ss kEv r.G hs Family.gcc Entry.G rfl
    (fun i hi=>(h.has i hi).basic.degree) (fun i hi=>(h.has i hi).degree)
    (fun i hi=>(h.has i hi).kEE r.fg) (fun i hi=>(h.has i hi).kind.sG r)
 · apply ss.kEB hSh hr
   exact h.kEy ss kEw.lens (r.H kEw) hH Family.gce Entry.H rfl
    (fun i hi=>(h.has i hi).basic.height) (fun i hi=>(h.has i hi).height)
    (fun i hi=>(h.has i hi).kEF r.fh) (fun i hi=>(h.has i hi).kind.sH r)
 · apply ss.kEC hSh hr
   exact h.kEy ss kEI.lens (r.H kEI) hH Family.gcf Entry.J rfl
    (fun i hi=>(h.has i hi).basic.reverse) (fun i hi=>(h.has i hi).reverse)
    (fun i hi=>(h.has i hi).kEG r.fh) (fun i hi=>(h.has i hi).kind.sJ r)
 · apply ss.kEA hSh hr
   exact h.kEy ss kEv r.g hg Family.gcl Entry.G rfl
    (fun i hi=>(h.has i hi).basic.degree) (fun i hi=>(h.has i hi).degree)
    (fun i hi=>(h.has i hi).kEE r.fg') (fun i hi=>(h.has i hi).kind.g r)
 · apply ss.kEB hSh hr
   exact h.kEy ss kEw.lens r.h hh Family.gcm Entry.H rfl
    (fun i hi=>(h.has i hi).basic.height) (fun i hi=>(h.has i hi).height)
    (fun i hi=>(h.has i hi).kEF r.fh') (fun i hi=>(h.has i hi).kind.h r)
end
end ahk.Geo
end
end

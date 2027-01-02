import ProximityPrize.SubmissionLower.SectionClockCore
import ProximityPrize.SubmissionLower.JointSegment
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option synthInstance.maxHeartbeats 100000
section
noncomputable section
namespace baw.baA
open Finset MvPolynomial Module a6D.Sections
open scoped Classical
variable{σ τ ι κ ν K:Type} [Field K]
variable{E:(Fin 3 ⊕ ι) ≃ σ}{F:(Fin 3 ⊕ κ) ≃ τ}{e:(τ ⊕ ν) ≃ σ}
variable{j:(κ ⊕ ν) ≃ ι}{A:ι→ℕ}{D w:ℕ}
variable{V:Submodule K (MvPolynomial σ K)}
theorem tTw(π:MvPolynomial σ K →ₐ[K] MvPolynomial σ K)
  (f:MvPolynomial σ K)(U:Submodule K (MvPolynomial σ K)):
  (auB f U).map π.toLinearMap=auB (π f) (U.map π.toLinearMap):=by
 ext p
 constructor
 · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
   exact⟨π u,⟨u,hu,rfl⟩,(map_mul π f u).symm⟩
 · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
   exact⟨f*u,⟨u,hu,rfl⟩,map_mul π f u⟩
variable[Fintype σ][Fintype τ][Fintype κ][Fintype ν][Fintype ι]
theorem Aligned.tTe(h:Aligned E F e j)(ord:MonomialOrder τ)
  [Module.Finite K V](hv:V≤ba8 E K D w A)(x:τ)(c:K)
  (f:MvPolynomial σ K):
  finrank K ((auB f V).map (axis (e (.inl x)) c).toLinearMap) ≤
   (∏i,(gone j A i+1))*finrank (Param K ν)
    ((fyZ (Param K ν) (dIt e K) (auB f V)).map
     (axis x (algebraMap K (Param K ν) c)).toLinearMap):=by
 rw[tTw]
 by_cases he:axis (e (.inl x)) c f=0
 · rw[he]
   have hz:auB (0:MvPolynomial σ K)
     (V.map (axis (e (.inl x)) c).toLinearMap)= ⊥ := by
    apply le_antisymm _ bot_le
    rintro _ ⟨g,_,rfl⟩
    change (0:MvPolynomial σ K)*g∈(⊥ : Submodule K _)
    rw[zero_mul]
    exact zero_mem _
   rw[hz,finrank_bot]
   exact Nat.zero_le _
 have hn:axis x (algebraMap K (Param K ν) c) (dIt e K f)≠0:=by
  rw[←tTv]
  exact(map_ne_zero_iff _ (fyV e K)).mpr he
 rw[fy6 he,fy0,tTw,fy6 hn]
 exact h.tTc ord hv x c
end baw.baA
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.tS9
open baw baw.baA baw.avW abk.Geometry Finset Module a6D.Sections
open scoped Classical
local notation "A₀" => baw.avW.baD.aEO
local notation "P₂" => fyZ (Generic 2) (dIt slots Ω)
variable{ρ:Type*}{U V:System}{p:Projection}{r:ℚ}{d:ℕ→ℕ}
/-- Jet index of a non-seed direction. -/
def jet(x:Fin 4):Fin 3:=
 Sum.elim id (fun _=>0) (fyS.symm x)
def jets(s:Finset ρ)(j:ρ→Fin 4):=
 s.filter (fun i=>j i≠rqv fyS 0)
theorem tTf(x:Fin 4)(hx:x≠rqv fyS 0):
  rqG fyS (jet x)=x:=by
 obtain⟨a,rfl⟩:=fyS.surjective x
 cases a with
 | inr i=>exact(hx (by rw[Subsingleton.elim i 0];rfl)).elim
 | inl k=>simp[jet,rqG]
theorem tTi(s:Finset ρ)(j:ρ→Fin 4)(z:Fin 3):
  multiplicity (jets s j) (fun i=>jet (j i)) (rqG fzd z) =
  multiplicity s j (rqG fyS z):=by
 unfold a6D.Sections.multiplicity
 congr 1
 ext i
 simp only[jets,Finset.mem_filter]
 have he:rqG fzd z=z:=by fin_cases z<;>rfl
 constructor
 · rintro ⟨⟨hi,hj⟩,hk⟩
   rw[he] at hk
   exact⟨hi,by simpa only[hk] using (tTf (j i) hj).symm⟩
 · rintro ⟨hi,hj⟩
   rw[hj,he]
   exact⟨⟨hi,by simp[rqG,rqv]⟩,by simp[jet,rqG]⟩
theorem mE1{a b:ℕ}
  (s:Finset ρ)(j:ρ→Fin 4)(c:ρ→Ω)
  (h₀:multiplicity s j (rqG fyS 0)=88)
  (h₁:multiplicity s j (rqG fyS 1)=43)
  (h₂:multiplicity s j (rqG fyS 2)=0)
  (h₃:a*(88+43+0)≤b*88024)
  (h₄:a*(43+2*0)≤b*28896)
  [Module.Finite Ω U]
  (q:fyv fzd (adu fy2 A₀) (P₂ U) 3 r d):
  2*(a*∑i∈jets s j,finrank (Generic 2)
   ((P₂ U).map (axis (jet (j i)) (algebraMap Ω (Generic 2) (c i))).toLinearMap)) ≤
  b*d 2:=by
 have hb:=balanced fzd (adu fy2 A₀) (jets s j)
  (fun i=>jet (j i)) (fun i=>algebraMap Ω (Generic 2) (c i)) (a:=a) (b:=b)
  (by rw[tTi,tTi,tTi,h₀,h₁,h₂];exact h₃)
  (by rw[tTi,tTi,h₁,h₂];exact h₄)
  (fun i=>Fin.elim0 i)
 exact tTd (jets s j) (fun i=>jet (j i))
  (fun i=>algebraMap Ω (Generic 2) (c i)) q.size (by decide) q.d3a hb
def gxn(f:R):=(wt (fsT slots 0) f+1)*(wt (fsT slots 1) f+1)
theorem tTg(p:Projection)(i:Fin 4)(hi:i≠rqv fyS 0)
  (c:Ω)(z f:R)(ht:fyu slots V f)[Module.Finite Ω V]
  (he:auB z V=U):
  finrank Ω (U.map (axis (p.e (.inl i)) c).toLinearMap) ≤
  gxn f*finrank (Generic 2)
   ((P₂ U).map (axis (jet i) (algebraMap Ω (Generic 2) c)).toLinearMap):=by
 have hr:=fyw.tTe MonomialOrder.lex ht.2 (jet i) c z
 have hm:p.e (.inl i)=slots (.inl (jet i)):=by
  change p.e (.inl i)=rqG slots (jet i)
  simpa only[tTf _ hi] using p.h.jet (jet i)
 rw[he,Fin.prod_univ_two] at hr
 rw[hm]
 exact hr
private theorem tTj{a b m z:ℕ}(hb:2*(69200*b)≤103*z)
  (hx:a≤ m*b):2*(69200*a)≤ m*(103*z):=by
 apply(Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 69200 hx)).trans
 simpa only[mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left m hb
theorem tTh(p:Projection)(s:Finset ρ)(j:ρ→Fin 4)(c:ρ→Ω)
  (h₀:multiplicity s j (rqG fyS 0)=88)
  (h₁:multiplicity s j (rqG fyS 1)=43)
  (h₂:multiplicity s j (rqG fyS 2)=0)
  [Module.Finite Ω U]
  (q:fyv fzd (adu fy2 A₀) (P₂ U) 3 r d)
  (z f:R)(ht:fyu slots V f)[Module.Finite Ω V]
  (he:auB z V=U):
  2*(69200*∑i∈jets s j,
   finrank Ω (U.map (axis (p.e (.inl (j i))) (c i)).toLinearMap)) ≤
  gxn f*(103*d 2):=by
 have hb:=mE1 (a:=69200) (b:=103) s j c h₀ h₁ h₂
  (by decide) (by decide) q
 have hx:=Finset.sum_le_sum (s:=jets s j)
  (fun i hi=>tTg p (j i) (Finset.mem_filter.mp hi).2 (c i) z f ht he)
 rw[←Finset.mul_sum] at hx
 exact tTj hb hx
end ahk.Geo.tS9
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.tS9
open baw baw.baA baw.avW abk.Geometry Finset Module a6D.Sections
open scoped Classical
local notation "A₀" => baw.avW.baD.aEO
local notation "P₂" => fyZ (Generic 2) (dIt slots Ω)
local notation "C₂" => (3120000*276800)
variable{ρ:Type*}{U V:System}{p:Projection}{r:ℚ}{d:ℕ→ℕ}
theorem rYX(p:Projection)(s:Finset ρ)(j:ρ→Fin 4)(c:ρ→Ω)
  (h₃:69200*multiplicity s j (rqv fyS 0) ≤
   103*(A₀ (p.o (.inl 0))+1))
  [Module.Finite Ω U](hv:U≤ba8 slots Ω 88021 28892 A₀):
  69200*∑i∈s.filter (fun i=>j i=rqv fyS 0),
   finrank Ω (U.map (axis (p.e (.inl (j i))) (c i)).toLinearMap) ≤
  103*C₂*finrank (Generic 2) (P₂ U):=by
 let t:=s.filter (fun i=>j i=rqv fyS 0)
 let u:=p.o (.inl 0)
 have h (i) (hi:i∈t):
   finrank Ω (U.map (axis (p.e (.inl (j i))) (c i)).toLinearMap) ≤
   (A₀ (1-u)+1)*finrank (Generic 2) (P₂ U):=by
  rw[(Finset.mem_filter.mp hi).2,p.h.seed]
  exact tTo hv u (c i)
 have he (v:Fin 2):(A₀ v+1)*(A₀ (1-v)+1)=C₂:=by
  fin_cases v<;>decide
 apply(Nat.mul_le_mul_left _ (Finset.sum_le_sum h)).trans
 rw[sum_const,smul_eq_mul,←mul_assoc]
 have hem:a6D.Sections.multiplicity s j (rqv fyS 0)=t.card:=by
  unfold a6D.Sections.multiplicity
  congr 1
  ext i;simp only[t,Finset.mem_filter]
 rw[hem] at h₃
 apply(Nat.mul_le_mul_right _ h₃).trans
 rw[←he u]
 simp only[u,mul_assoc,le_refl]
theorem tTl(p:Projection)(s:Finset ρ)(j:ρ→Fin 4)(c:ρ→Ω)
  (hp:Set.InjOn (fun i=>(j i,c i)) ↑s)
  (h₀:multiplicity s j (rqG fyS 0)=88)
  (h₁:multiplicity s j (rqG fyS 1)=43)
  (h₂:multiplicity s j (rqG fyS 2)=0)
  (h₃:69200*multiplicity s j (rqv fyS 0) ≤
   103*(A₀ (p.o (.inl 0))+1))
  [Module.Finite Ω U](hv:U≤ba8 slots Ω 88021 28892 A₀)
  (q:fyv fzd (adu fy2 A₀) (P₂ U) 3 r d)
  (z f:R)(ht:fyu slots V f)[Module.Finite Ω V]
  (he:auB z V=U):
  2*(69200*finrank Ω U)≤2*(69200*finrank Ω (aqm U
   (∏i∈s,a6D.Sections.factor (p.e (.inl (j i))) (c i)))) +
   gxn f*(103*d 2)+2*(103*C₂*finrank (Generic 2) (P₂ U)):=by
 have hp':Set.InjOn (fun i=>(p.e (.inl (j i)),c i)) ↑s:=by
  intro i hi l hl he
  apply hp hi hl
  simpa only[Prod.mk.injEq,Equiv.apply_eq_iff_eq,Sum.inl.injEq] using he
 have hs:=tSV U s (fun i=>p.e (.inl (j i))) c hp'
 rw[←Finset.sum_filter_add_sum_filter_not s (fun i=>j i=rqv fyS 0)] at hs
 have hjet:=tTh p s j c h₀ h₁ h₂ q z f ht he
 have hsd:=rYX p s j c h₃ hv
 apply(Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 69200 hs)).trans
 rw[mul_add 69200,mul_add 69200,mul_add 2,mul_add 2,add_assoc,
  add_comm (gxn f*(103*d 2))]
 exact add_le_add (le_refl _) (add_le_add (Nat.mul_le_mul_left 2 hsd) hjet)
private theorem tTk{a a' w b c:ℕ}{u v:ℚ}
  (ha:2*(69200*a)≤2*(69200*a')+w*(103*b)+2*(103*C₂*c))
  (hb:(w:ℚ)≤u*C₂)
  (hc:6*(c:ℚ)/92151602049024≤v):
  6*(a:ℚ)/(92151602049024*C₂) ≤
  6*(a':ℚ)/(92151602049024*C₂) +
   103/69200*(3*u*((b:ℚ)/92151602049024)+v):=by
 have ha':=Nat.cast_le (α:=ℚ) |>.mpr ha
 push_cast at ha'
 linarith only[ha',mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℚ) b),hc]
local instance:Infinite (Generic 2):=
 Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
theorem tTm{W:System}{w:ℕ}{u:ℚ}
  (hv:U≤ba8 slots Ω 88021 28892 A₀)
  (q:fyv fzd (adu fy2 A₀) (P₂ U) 3 r d)
  (hw:(w:ℚ)≤u*C₂)
  (ha:2*(69200*finrank Ω U)≤2*(69200*finrank Ω W) +
   w*(103*d 2)+2*(103*C₂*finrank (Generic 2) (P₂ U))):
  Lens.reB U≤Lens.reB W+103/69200*(3*u*ratio d 2+ratio d 3):=by
 have hm:6*(finrank (Generic 2) (P₂ U):ℚ)/92151602049024≤ratio d 3:=by
  simpa using q.aEI MonomialOrder.lex (fyw.fto hv)
 have h0:d 0=92151602049024:=by rw[q.volume];norm_num
 have hh:=tTk ha hw hm
 have hv₂:ratio d 2=(d 2:ℚ)/92151602049024:=by rw[ratio,h0];norm_num
 rw[hv₂]
 norm_num[Lens.reB,Fin.prod_univ_two] at hh ⊢
 exact hh
variable{a:ℕ→ℕ}
theorem f8M(p:Projection)(hp:p=hHf∨p=idy)
  {z f:R}(hz:z≠0)(hpr:Primitive V)
  (hf:f∈V)(ht:fyu slots V f)
  (he:auB z V=U)
  (q:fyv fzd (adu fy2 A₀) (P₂ U) 3 r d)
  (h:fyv fyS (adu p.o A₀)
   (fyZ (Generic 1) (dIt p.e Ω) U) 4 r a):
  4*ratio a 1-3*ratio d 1 =
   ((wt (fsT slots (p.o (.inl 0))) f:ℚ)+1)/((A₀ (p.o (.inl 0)):ℚ)+1):=by
 subst U
 rcases hp with rfl|rfl
 · change _=((wt (fsT slots 1) f:ℚ)+1)/(((276799:ℕ):ℚ)+1)
   rw[tTp hz hpr hf ht q h];norm_num
 · change _=((wt (fsT slots 0) f:ℚ)+1)/(((3119999:ℕ):ℚ)+1)
   rw[tTn hz hpr hf ht q h];norm_num
theorem tTq(i:Fin 2){f:R}(hf:f∈V)
  (hv:V≤ba8 slots Ω 88021 28892 A₀):
  (gxn f:ℚ)≤((wt (fsT slots i) f:ℚ)+1)/((A₀ i:ℚ)+1)*C₂:=by
 have h:=((ba9 slots).mp (hv hf)).2.2
 have h₀:(wt (fsT slots 0) f:ℚ)≤3119999:=by
  exact_mod_cast (show wt (fsT slots 0) f≤3119999 from h 0)
 have h₁:(wt (fsT slots 1) f:ℚ)≤276799:=by
  exact_mod_cast (show wt (fsT slots 1) f≤276799 from h 1)
 rw[gxn,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one]
 fin_cases i
 · change _≤((wt (fsT slots 0) f:ℚ)+1)/(((3119999:ℕ):ℚ)+1)*C₂
   norm_num
   linarith only[mul_le_mul_of_nonneg_left h₁
    (show(0:ℚ)≤(wt (fsT slots 0) f:ℚ)+1 by positivity)]
 · change _≤((wt (fsT slots 1) f:ℚ)+1)/(((276799:ℕ):ℚ)+1)*C₂
   norm_num
   linarith only[mul_le_mul_of_nonneg_right h₀
    (show(0:ℚ)≤(wt (fsT slots 1) f:ℚ)+1 by positivity)]
theorem tTr{k:ℕ}{g z f:R}(i:Fin 2)
  (hg:g≠0)(hx:A₀ i+1≤672*wt (fsT slots i) g)
  (hz:z≠0)(hf:f≠0)
  (hv:g^k*(z*f)∈ba8 slots Ω 88021 28892 A₀):
  ((wt (fsT slots i) f:ℚ)+1)/((A₀ i:ℚ)+1)≤1-(k:ℚ)/672:=by
 have hs:=((ba9 slots).mp hv).2.2 i
 have hm {u v:R} (hu:u≠0) (hv:v≠0):
   wt (fsT slots i) (u*v)=wt (fsT slots i) u+wt (fsT slots i) v:=
  bcA _ (fy8 slots i) hu hv
 rw[hm (pow_ne_zero k hg) (mul_ne_zero hz hf),hm hz hf,f2E (fy8 slots i) hg] at hs
 have h₁:(k:ℚ)*((A₀ i:ℚ)+1)≤k*(672*(wt (fsT slots i) g:ℚ)):=by
  exact_mod_cast Nat.mul_le_mul_left k hx
 have h₂:(k:ℚ)*(wt (fsT slots i) g:ℚ)+(wt (fsT slots i) f:ℚ)≤(A₀ i:ℚ):=by
  exact_mod_cast (show k*wt (fsT slots i) g+wt (fsT slots i) f≤A₀ i by omega)
 apply(div_le_iff₀ (by positivity:0<(A₀ i:ℚ)+1)).2
 linarith only[h₁,h₂]
set_option maxHeartbeats 3500000 in
theorem tTb(p:Projection)(hpp:p=hHf∨p=idy)(s:Finset ρ)(j:ρ→Fin 4)(c:ρ→Ω)
  (hp:Set.InjOn (fun i=>(j i,c i)) ↑s)
  (h₀:multiplicity s j (rqG fyS 0)=88)
  (h₁:multiplicity s j (rqG fyS 1)=43)
  (h₂:multiplicity s j (rqG fyS 2)=0)
  (h₃:69200*multiplicity s j (rqv fyS 0) ≤
   103*(A₀ (p.o (.inl 0))+1))
  [Module.Finite Ω U](hv:U≤ba8 slots Ω 88021 28892 A₀)
  (q:fyv fzd (adu fy2 A₀) (P₂ U) 3 r d)
  (h:fyv fyS (adu p.o A₀)
   (fyZ (Generic 1) (dIt p.e Ω) U) 4 r a)
  (g:R)(hge:(∏i∈s,a6D.Sections.factor (p.e (.inl (j i))) (c i))=g)
  (hg:g≠0)(hx:A₀ (p.o (.inl 0))+1≤672*wt (fsT slots (p.o (.inl 0))) g)
  (k:ℕ)(hv':U≤aqm (ba8 slots Ω 88021 28892 A₀) (g^k)):
  0≤4*ratio a 1-3*ratio d 1 ∧
  4*ratio a 1-3*ratio d 1≤1-(k:ℚ)/672 ∧
  Lens.reB U≤Lens.reB (aqm U g) +
   103/69200*(3*(4*ratio a 1-3*ratio d 1)*ratio d 2+ratio d 3):=by
 have hn:U≠ ⊥ := by
  intro hz
  have hh:fyZ (Generic 2) (dIt slots Ω) U= ⊥ := by simp[fyZ,hz]
  apply q.pos
  rw[hh]
  exact bot_unique (fyN (by intro f hf _ _;rw[Submodule.mem_bot] at hf;simp[hf]))
 obtain⟨z,hc,hdiv,hpr⟩:=fzc hn
 let V:=aqm U z
 have hV:V≤ba8 slots Ω 88021 28892 baw.avW.baD.aEO:=
  fun _ h=>fyM slots hc (hv h)
 have:=(fyC slots Ω 88021 28892 baw.avW.baD.aEO).2
 have:Module.Finite Ω V:=Submodule.finiteDimensional_of_le hV
 obtain⟨⟨f,hf⟩,ht⟩:=(fyT slots (show V≠ ⊥ from fyL hn hdiv)).choose
 have he:auB z V=U:=fy1 U hdiv
 have hw:=f8M p hpp hc hpr hf ht he q h
 have hcut:=tTl p s j c hp h₀ h₁ h₂ h₃ hv q z f ht he
 rw[hge] at hcut
 rw[hw]
 exact⟨by positivity,
  tTr (p.o (.inl 0)) hg hx hc ht.1 (hv' (show z*f∈U from hf)),
  tTm hv q (tTq _ hf hV) hcut⟩
end ahk.Geo.tS9
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{C G:ℕ}{E z s δ b Q:ℚ}{N:Net Ω (Fin 5)}
local notation "unitC" => baw.avW.factor
namespace Lens
variable{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
variable(l₀:Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance:Infinite (Param Ω ν):=Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable{x:ℚ}{j₀:ℕ}
open a6D.Sections (rpQ dG9 prev_le dG8 rpK rqD rqC rqE)
local notation "CapA" => (![3119999,276799] : Fin 2 → ℕ)
local notation "CapD" => (92151602049024 * ∏ i, ((CapA i:ℚ)+1))
private theorem tTa
  {d:ℕ→ℕ}{U₁ U₂:System}(o:(ι ⊕ ν) ≃ Fin 2)
  (hlim:l₀.lim=adu o CapA)
  (p:fyv l₀.u l₀.lim (fyZ Fν l₀.π U₁) (l₀.n+2) x d)
  (hd:69200*(l₀.n+1).factorial*finrank Ω U₁ ≤
     69200*(l₀.n+1).factorial*finrank Ω U₂ +
     103*(∏i,(gone o CapA i+1))*d (l₀.n+1)):
  reB U₁≤reB U₂+((l₀.n+2:ℕ):ℚ)*(103/69200)*ratio d (l₀.n+1):=by
 have hs:6*d 0*(∏i,(gone o CapA i+1)) =
  ((l₀.n+1)+1)*(l₀.n+1).factorial*(92151602049024*(∏i,(CapA i+1))):=by
  rw[p.volume,hlim,rqp o CapA,
   show(l₀.n+2).factorial=(l₀.n+1+1)*(l₀.n+1).factorial from Nat.factorial_succ _]
  ring
 have zz:=dG9 (p.d3a.positive 0 (Nat.zero_le _)) hd hs
  (Finset.prod_pos fun _ _=>Nat.succ_pos _)
 change reB U₁≤reB U₂+((l₀.n+1+1:ℕ):ℚ)*(103/69200)*ratio d (l₀.n+1)
 rw[Nat.cast_add,Nat.cast_one]
 simpa only[reB,ratio,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using zz
local instance:Infinite (Generic 1):=
 Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
local instance:Infinite (Generic 2):=
 Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable{s₀ t a T:ℚ}
set_option maxHeartbeats 6600000 in
theorem reA(p₀:Projection)(hpp:p₀=hHf∨p₀=idy)
  (dc:p₀.rSz N C z s₀ δ b)
  (hQ:Q≤dc.aKV)
  (hbox:N.V j₀≤ba8 slots Ω 88021 28892 CapA)
  (hrank:x≤reB (N.V j₀))
  (hj:j₀≤N.T)(hu:z<(j₀:ℚ)/unitC C)
  (mov:hEZ.Witness N C j₀ t a T):
  hJ3 x (j₀/unitC C-z) s₀ δ b Q (j₀/unitC C) t a T:=by
 obtain⟨agI,hsites,hmove⟩:=mov
 let targets:=agI ∪ dc.U.image (fun i=>(p₀.image (dc.M i)).comap p₀.π)
 have hp:∀J∈targets,J.IsPrime:=by
  intro J hJ
  rcases Finset.mem_union.mp hJ with h|h
  · exact hsites J h
  obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp h
  exact(dc.site i hi 0).prime.comap _
 have hA:=p₀.h
 let l₀:=p₀.lens
 have hlim:l₀.lim=adu p₀.o CapA:=rfl
 have hhlim:∀i,CapA i+1=3120000∨CapA i+1=276800:=by
  intro i;fin_cases i<;>decide
 let r:Fin 4→ℕ:=fun x=>Sum.elim (fun i:Fin 3=> ![88,43,0] i)
  (fun j=>if CapA (p₀.o (.inl j))+1=3120000 then 4643 else 412) (fyS.symm x)
 have rx (i:Fin 3):r (rqG fyS i)= ![88,43,0] i:=by simp[r,rqG]
 have rs (i:Fin 1):r (rqv fyS i) =
   if CapA (p₀.o (.inl i))+1=3120000 then 4643 else 412:=by simp[r,rqv]
 obtain⟨s,j,c,pair,mults,hg,hout,weights⟩:=rpQ p₀.e r targets hp
 let g:R:= ∏i∈s,a6D.Sections.factor (p₀.e (.inl (j i))) (c i)
 have gj:wt (fsQ slots) g=131:=by
  unfold g
  rw[weights _ (bcs slots),rqD hA r,rx,rx,rx];rfl
 have gi:wt (fsP slots) g=43:=by
  unfold g
  rw[weights _ (bcr slots),rqC hA r,rx,rx];rfl
 have gs (i:Fin 1):wt (fsT slots (p₀.o (.inl i))) g =
   if CapA (p₀.o (.inl i))+1=3120000 then 4643 else 412:=by
  unfold g
  rw[weights _ (fy8 slots _),rqE hA r i]
  exact rs i
 let V:=fun k:ℕ=>aqm (N.V j₀) (g^k)
 let L:=fun k:ℕ=>if k=0 then x else reB (V k)
 refine⟨L,if_pos rfl,?_,?_⟩
 · have hzero:V 672= ⊥ := (hA.rpN hhlim hg gj gi gs hbox (le_refl 672)).2.1 rfl
   change reB (V 672)=0
   rw[hzero,reB,finrank_bot,Nat.cast_zero,mul_zero,zero_div]
 intro k hk
 by_cases h:L k≤L (k+1)
 · exact Or.inl (sub_nonpos.mpr h)
 unfold hJ4
 right
 have hL:L k≤reB (V k):=by
  by_cases he:k=0
  · subst k
    have hz:V 0=N.V j₀:=by
     ext f
     change g^0*f∈N.V j₀↔f∈N.V j₀
     simp
    simpa only[L,if_pos rfl,hz] using hrank
  simp[L,he]
 have hN:L (k+1)=reB (V (k+1)):=by simp[L]
 have hM:0<reB (V k):=by
  apply lt_of_le_of_lt _ ((lt_of_not_ge h).trans_le hL)
  rw[hN]
  unfold reB
  exact div_nonneg (by positivity) (by positivity)
 obtain⟨hv,_,hfit⟩:=hA.rpN hhlim hg gj gi gs hbox hk.le
 letI:=(fyC slots Ω 88021 28892 CapA).2
 letI:Module.Finite Ω (V k):=Submodule.finiteDimensional_of_le hv
 obtain⟨d,hd⟩:=hA.data MonomialOrder.lex (Fintype.card_fin 4) hv hM le_rfl
 have discountAB (a b:ℕ) (h₁:a*(88+43+0)≤b*88024)
   (h₂:a*(43+2*0)≤b*28896)
   (h₃:∀i,a*(if CapA (p₀.o (.inl i))+1=3120000 then 4643 else 412)≤b*(CapA (p₀.o (.inl i))+1)):
   a*(l₀.n+1).factorial*finrank Ω (V k) ≤
    a*(l₀.n+1).factorial*finrank Ω (aqm (V k) g) +
    b*(∏i,(gone p₀.o CapA i+1))*d (l₀.n+1):=by
  have hab:=a6D.Sections.balanced fyS (adu p₀.o CapA) s j
   (fun i=>algebraMap Ω (Generic 1) (c i)) (a:=a) (b:=b)
   (by rw[mults,mults,mults,rx,rx,rx];exact h₁)
   (by rw[mults,mults,rx,rx];exact h₂)
   (by intro i;rw[mults,rs];exact h₃ i)
  exact hA.rpW (n:=l₀.n+1) (a:=a) (b:=b)
   (V:=V k) (H:=fy4 fyS (Generic 1) (adu p₀.o CapA)) (d:=d)
   MonomialOrder.lex hv s j c l₀.card hd.d3a pair hab
 have dh:=discountAB 69200 103 Dp Dp
  (by intro i;rcases hhlim (p₀.o (.inl i)) with hi|hi<;>rw[hi]<;>decide)
 have hnext:aqm (V k) g=V (k+1):=by
  ext f
  change g^k*(g*f)∈N.V j₀↔g^(k+1)*f∈N.V j₀
  rw[pow_succ,mul_assoc]
 change 69200*(l₀.n+1).factorial*finrank Ω (V k) ≤
  69200*(l₀.n+1).factorial*finrank Ω (aqm (V k) g) +
  103*(∏i,(gone p₀.o CapA i+1))*d (l₀.n+1) at dh
 rw[hnext] at dh
 have p:fyv fyS l₀.lim (fyZ (Generic 1) l₀.π (V k))
   (l₀.n+2) (reB (V k)) d:=by rw[hlim];exact hd
 have step:=l₀.tTa p₀.o hlim p dh
 obtain⟨d₃,p₃⟩:=fyw.data MonomialOrder.lex (Fintype.card_fin 3) hv hM le_rfl
 have hpw (i:Ideal R) (hi:i∈targets):g^k∉i:=
  fun z=>hout i hi ((hp i hi).mem_of_pow_mem k z)
 have hkk:(k:ℚ)<672:=by exact_mod_cast hk
 have hr₀:0≤1-(k:ℚ)/672:=by linarith only[hkk]
 have hfit₃:=(fyw.rpN hhlim hg gj gi (fun i=>Fin.elim0 i) hbox hk.le).2.2
 obtain⟨hs₁,hs₂⟩:=hmove hM hr₀ (pow_ne_zero k hg) le_rfl hv
  (fun i hi=>hpw i (Finset.mem_union_left _ hi)) p₃ hfit₃
 have hx:CapA (p₀.o (.inl 0))+1≤672*wt (fsT slots (p₀.o (.inl 0))) g:=by
  rw[gs 0]
  rcases hhlim (p₀.o (.inl 0)) with e|e<;>rw[e]<;>decide
 have h₃:69200*a6D.Sections.multiplicity s j (rqv fyS 0) ≤
   103*(CapA (p₀.o (.inl 0))+1):=by
  rw[mults,rs 0]
  rcases hhlim (p₀.o (.inl 0)) with e|e<;>rw[e]<;>decide
 obtain⟨he₀,he₁,he₂⟩:=tS9.tTb p₀ hpp s j c pair
  (by rw[mults];exact rx 0)
  (by rw[mults];exact rx 1)
  (by rw[mults];exact rx 2)
  h₃ hv p₃ p g rfl hg hx k
  (by intro f hf;exact hbox (show g^k*f∈N.V j₀ from hf))
 rw[hnext] at he₂
 have cl:hJC (j₀/unitC C-z) s₀ δ b Q (1-(k:ℚ)/672)
   (ratio d 1) (ratio d 2) (ratio d 3):=by
  have hh:hJC (j₀/unitC C-z) s₀ δ b dc.aKV (1-(k:ℚ)/672)
    (ratio d 1) (ratio d 2) (ratio d 3):=by
   refine dc.hE4.tS4 (L:=fun i=>p₀.image (dc.M i))
    (q:=dc.q) (k:=dc.k) (ℓ:=dc.ℓ) hj hd rfl hu dc.gap dc.pos dc.wide dc.base
    dc.anti ?_ dc.small dc.nonneg dc.fsB (pow_ne_zero k hg) le_rfl ?_ hr₀ ?_ hfit
   · intro i hi
     rw[hd.volume]
     exact dc.site i hi _
   · intro i hi
     exact hpw _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
   · exact sub_le_self _ (by positivity)
  obtain⟨hx,hy,hz,hzy,hu₀,hu₁,hpos⟩:=hh
  have hs:=dc.gap
  have hp:=dc.pos
  have ht:=sub_pos.mpr hu
  refine⟨hx,hy,hz,hzy,hu₀,hu₁,le_trans ?_ hpos⟩
  gcongr
 have hpd (i:ℕ) (hi:i≤3):0<ratio d₃ i:=by
  unfold ratio
  exact div_pos (Nat.cast_pos.mpr (p₃.d3a.positive i hi))
   (Nat.cast_pos.mpr (p₃.d3a.positive 0 Dp))
 refine⟨ratio d 1,ratio d 2,ratio d 3,ratio d₃ 1,ratio d₃ 2,ratio d₃ 3,
  cl,hpd 1 Dp,hs₁,hpd 2 Dp,p₃.three.hodge₁,(hpd 3 Dp).le,
  p₃.kCz 1 Dp,he₀,he₁,?_,?_,hs₂⟩
 · rw[hN]
   apply sub_le_iff_le_add'.mpr
   exact hL.trans step
 · rw[hN]
   exact sub_le_iff_le_add'.mpr (hL.trans he₂)
end Lens
end ahk.Geo
end
end
section
namespace ahk.Certificate.Tangent
section
variable{x y r R a T L X₀ U m k g α β:ℚ}
theorem pair(x y:ℚ):4*x*y≤(x+y)^2:=by
 linarith only[sq_nonneg (x-y)]
theorem four{x y z:ℚ}(hx:0≤x)(hy:0≤y)(hz:0≤z):
  256*x*y*z^2≤(x+y+2*z)^4:=by
 have h₁:=mul_le_mul_of_nonneg_right (pair x y) (sq_nonneg (8*z))
 have h₂:=pow_le_pow_left₀ (show 0≤4*(x+y)*(2*z) by positivity) (pair (x+y) (2*z)) 2
 linarith only[h₁,h₂]
theorem five{x y z:ℚ}(hx:0≤x)(hy:0≤y)(hz:0≤z):
  3125*x*y*z^3≤(x+y+3*z)^5:=by
 have h₁:=mul_nonneg (sq_nonneg (x-y)) (pow_nonneg hz 3)
 have h₂:=mul_nonneg (sq_nonneg (x+y-2*z))
  (show 0≤4*(x+y)^3+76*(x+y)^2*z+648*(x+y)*z^2+243*z^3 by positivity)
 linarith only[h₁,h₂]
theorem support(n:ℕ)(hn:n=2∨n=3)
  (hx:0<x)(hy:0≤y)(hr:0≤r)
  (hX:0<X₀)(hU:0<U)(hm:0≤ m)
  (hroot:X₀*U*m^n≤R)(hvol:R≤x*y*(r/x)^n):
  (n+2:ℚ)*m≤ m*x/X₀+m*y/U+n*(r/x):=by
 have h:=hroot.trans hvol
 have hp:m^(n+2)≤(m*x/X₀)*(m*y/U)*(r/x)^n:=by
  calc
   _=m^2/(X₀*U)*(X₀*U*m^n):=by rw[pow_add];field_simp
   _≤ m^2/(X₀*U)*(x*y*(r/x)^n):=mul_le_mul_of_nonneg_left h (by positivity)
   _=_:=by ring
 rcases hn with rfl|rfl
 · norm_num at hp ⊢
   have h₁:=four (x:=m*x/X₀) (y:=m*y/U) (z:=r/x) (by positivity) (by positivity) (by positivity)
   apply le_of_pow_le_pow_left₀ (by decide:(4:ℕ)≠0) (by positivity)
   linarith only[hp,h₁]
 · norm_num at hp ⊢
   have h₁:=five (x:=m*x/X₀) (y:=m*y/U) (z:=r/x) (by positivity) (by positivity) (by positivity)
   apply le_of_pow_le_pow_left₀ (by decide:(5:ℕ)≠0) (by positivity)
   linarith only[hp,h₁]
theorem plane(n:ℕ)(hn:n=2∨n=3)
  (hx:0<x)(hy:0≤y)(hr:0≤r)
  (hX:0<X₀)(hU:0<U)(hm:0≤ m)
  (hroot:X₀*U*m^n≤R)(hvol:R≤x*y*(r/x)^n)
  (hT:0<T)(hk:0<k)
  (ad3:(max 0 (L-a*(1-x)))^2≤T^2*(x^2-r))
  (hα:(n:ℚ)*ney a T k+T*m/X₀≤2*n*k*α)
  (hβ:T*m/U≤2*n*k*β):
  2*n*k*(L-a)+(n+2:ℚ)*T*m≤2*n*k*(α*x+β*y):=by
 have h₁:=support n hn hx hy hr hX hU hm hroot hvol
 have h₂:=neC hT hk.le hx ad3
 simp only[div_eq_mul_inv] at h₁ h₂ hα hβ
 linarith only[mul_le_mul_of_nonneg_left h₁ hT.le,
  mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg n),
  mul_le_mul_of_nonneg_right hα hx.le,mul_le_mul_of_nonneg_right hβ hy]
def reo(α β g:ℚ):=
 min (α+β) (min (4*g*β+max 0 (α-3*β)) ((4*g*α+max 0 (3*β-α))/3))
def ren(α β g:ℚ):=
 β+α*g+max 0 (α-4*β)*min (1-g) (1/4)
lemma reE{c z:ℚ}(hz:0≤z)(hz':z≤1):c*z≤ max 0 c:=
 calc
  _≤ max 0 c*z:=mul_le_mul_of_nonneg_right (le_max_right _ _) hz
  _≤ max 0 c:=mul_le_of_le_one_right (le_max_left ..) hz'
theorem three_le(hx:0≤x)(hx':x≤1)(hy:0≤y)(hy':y≤1)
  (ha:0≤α)(hb:0≤β)(h:3*x+y≤4*g):α*x+β*y≤reo α β g:=by
 refine le_min (add_le_add (mul_le_of_le_one_right ha hx') (mul_le_of_le_one_right hb hy')) (le_min ?_ ?_)
 · linarith only[mul_le_mul_of_nonneg_left h hb,reE (c:=α-3*β) hx hx']
 · linarith only[mul_le_mul_of_nonneg_left h ha,reE (c:=3*β-α) hy hy']
theorem rey(hx:x≤1)(hy:0≤y)(hy':y≤1)(hg:g≤1)
  (ha:0≤α)(hb:0≤β)(h:4*x+y≤1+4*g):α*x+β*y≤ren α β g:=by
 unfold ren
 rcases le_total x g with h₀|h₀
 · have he:=mul_nonneg (le_max_left 0 (α-4*β)) (le_min (sub_nonneg.mpr hg) (by norm_num:(0:ℚ)≤1/4))
   linarith only[mul_le_mul_of_nonneg_left h₀ ha,mul_le_of_le_one_right hb hy',he]
 · have he:=mul_le_mul (le_max_right 0 (α-4*β))
    (show x-g≤ min (1-g) (1/4) from le_min (by linarith) (by linarith))
    (sub_nonneg.mpr h₀) (le_max_left ..)
   linarith only[mul_le_mul_of_nonneg_left h hb,he]
end
section
variable{x y r R a T L X₀ U m k g α β v z:ℚ}
/-- One rational supporting plane for either dimension. No inverse radicals are evaluated in Lean. -/
structure Face(n:ℕ) (ρ a T g L X₀ U m k α β:ℚ):Prop where
 dim:n=2∨n=3
 low:0<X₀
 high:0<U
 nonneg:0≤ m
 radius:X₀*U*m^n≤ρ
 scale:0<k
 left:0≤α
 right:0≤β
 slope:(n:ℚ)*ney a T k+T*m/X₀≤2*n*k*α
 agx:T*m/U≤2*n*k*β
 pay:2*n*k*(a+(if n=2 then reo α β g else ren α β g)-L)≤(n+2:ℚ)*T*m
variable{n:ℕ}{ρ:ℚ}
theorem Face.sound(f:Face n ρ a T g L X₀ U m k α β)
  (hx:0<x)(hy:0≤y)(hr:0≤r)(hT:0<T)
  (hvol:ρ≤x*y*(r/x)^n)
  (hc:α*x+β*y≤ if n=2 then reo α β g else ren α β g)
  (ad3:(max 0 (v-a*(1-x)))^2≤T^2*(x^2-r)):
  v≤L:=by
 have hn:0<(n:ℚ):=by rcases f.dim with he|he<;>norm_num[he]
 have hk:=f.scale
 have h:=plane n f.dim hx hy hr f.low f.high f.nonneg f.radius hvol hT hk ad3 f.slope f.agx
 have hp:(0:ℚ)<2*n*k:=by positivity
 apply le_of_mul_le_mul_left _ hp
 linarith only[h,f.pay,mul_le_mul_of_nonneg_left hc hp.le]
theorem Face.base{P:j3K R}{V:Residual3 R}
  (f:Face 2 ρ a T g L X₀ U m k α β)
  (hR:0<R)(hρ:ρ≤R)(hT:0<T)(hg:P.r₁≤g)
  (hc:R≤ min 1 (4*P.r₁-3*V.r₁)*V.r₃)
  (ad3:(max 0 (v-a*(1-V.r₁)))^2≤T^2*(V.r₁^2-V.r₂)):
  v≤L:=by
 let y:=min 1 (4*P.r₁-3*V.r₁)
 have hy:0<y:=pos_of_mul_pos_left (hR.trans_le hc) (V.pos₃ hR).le
 have hh:3*V.r₁+y≤4*g:=by
  linarith only[hg,show y≤4*P.r₁-3*V.r₁ from min_le_right ..]
 have hx:=V.pos₁ hR
 refine f.sound hx hy.le (V.pos₂ hR).le hT ?_
  (three_le hx.le V.bound hy.le (min_le_left ..) f.left f.right hh) ad3
 calc
  _≤y*V.r₃:=hρ.trans hc
  _≤V.r₁*y*(V.r₂/V.r₁)^2:=by
   field_simp
   linarith only[V.hodge₂]
theorem Face.other{P V:j3K R}
  (f:Face 3 ρ a T g L X₀ U m k α β)
  (hR:0<R)(hρ:ρ≤R)(hT:0<T)(hg:P.r₁≤g)(hg':g≤1)
  (hc:R≤ min 1 (1+4*P.r₁-4*V.r₁)*V.r₄)
  (ad3:(max 0 (v-a*(1-V.r₁)))^2≤T^2*(V.r₁^2-V.r₂)):
  v≤L:=by
 let y:=min 1 (1+4*P.r₁-4*V.r₁)
 have hy:0<y:=pos_of_mul_pos_left (hR.trans_le hc) (hR.le.trans V.rank₄)
 have hh:4*V.r₁+y≤1+4*g:=by
  linarith only[hg,show y≤1+4*P.r₁-4*V.r₁ from min_le_right ..]
 have hx:=V.toResidual3.pos₁ hR
 have hr:=V.toResidual3.pos₂ hR
 have hz:=V.toResidual3.pos₃ hR
 refine f.sound hx hy.le hr.le hT ?_
  (rey V.bound hy.le (min_le_left ..) hg' f.left f.right hh) ad3
 have hv:V.r₁^2*V.r₄≤V.r₂^3:=by
  apply le_of_mul_le_mul_left _ hr
  calc
   _=V.r₁^2*(V.r₂*V.r₄):=by ring
   _≤V.r₁^2*V.r₃^2:=mul_le_mul_of_nonneg_left V.hodge₃ (sq_nonneg _)
   _=(V.r₁*V.r₃)^2:=by ring
   _≤(V.r₂^2)^2:=pow_le_pow_left₀ (mul_nonneg hx.le hz.le) V.hodge₂ _
   _=_:=by ring
 calc
  _≤y*V.r₄:=hρ.trans hc
  _≤V.r₁*y*(V.r₂/V.r₁)^3:=by
   field_simp
   linarith only[hv]
end
end ahk.Certificate.Tangent
noncomputable section
namespace ahk.Geo.Lens
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
open MvPolynomial (degreeOf pderiv rename)
open ahk.Geo.rek
theorem nUY:hEZ.ap0:=by
 intro f i
 change intrinsic _≤1*intrinsic _+2*(intrinsic f-1*intrinsic f)
 simp
theorem idw(p:Projection):p.lens.ap0:=by
 intro f i
 let j:=p.o (.inl 0)
 let C₀:ℚ:=4*((adu p.o baw.avW.baD.aEO 0:ℚ)+1)
 have hd:(wt (fsT slots j) (minor f (pderiv i f)):ℚ)≤2*(wt (fsT slots j) f:ℚ):=
  by exact_mod_cast reD f i j
 have hs:0<C₀:=by unfold C₀;positivity
 change p.rate _≤3/4*intrinsic _+2*(p.rate f-3/4*intrinsic f)
 unfold Projection.rate
 rw[add_sub_cancel_left]
 apply add_le_add_right
 rw[←mul_div_assoc]
 apply div_le_div_of_nonneg_right _ hs.le
 linarith only[hd]
end ahk.Geo.Lens
end
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
open baw baw.baA baw.avW abk.Geometry Finset Module
open ahk.Certificate.a9e ahk.Dual
open ahk.Certificate (rat)
open scoped Classical
local notation "unitC" => baw.avW.factor
variable{G C M:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}{rows:aeP (value M)}
variable{z s:ℚ}{ayn:Finset (Ideal R)}{r:Ideal R→Entry}{b:Ideal R→Bool}
variable{i j:Bin}{l:List Bin}{ajC:ℕ→ℕ→ Prop}
variable{F:aeH}
theorem baH.inside(u:baH N G C E rows)(a:ℕ):
  N.V a≤ba8 slots Ω 88021 28892 baw.avW.aEO:=by
 intro f hf
 obtain⟨ha,hb,hc⟩:=(ba9 slots).mp (u.box a hf)
 refine(ba9 slots).mpr ⟨ha,hb,fun n=>(hc n).trans ?_⟩
 fin_cases n<;>decide
/-- The zero ideal is reserved for the unassigned part of the count. -/
structure Register(N:Net Ω (Fin 5)) (C:ℕ) (E:ℚ) (i:Bin)
  (ayn:Finset (Ideal R))(b:Ideal R→Bool)(r:Ideal R→Entry):Prop where
 time:∀P∈ayn,value 215000≤(r P).t
 stop:∀P∈ayn,(r P).t≤value i.stop
 afs:∀P∈ayn,0≤(r P).N
 idle:∀P∈ayn,P= ⊥ → (r P).family= .base∧(r P).H=0∧(r P).J=0
 parent:∀P∈ayn,P≠ ⊥ → Parent P (b P)
 start:∀P∈ayn,P≠ ⊥ → lGN N C P (value 215000) (value i.gap) (r P).t
 jet:∀P∈ayn,P≠ ⊥ → (r P).G=akY (b P) E*a7k P
 first:∀P∈ayn,P≠ ⊥ → (r P).H=hHf.a9j E (b P) P
 second:∀P∈ayn,P≠ ⊥ → (r P).J=idy.a9j E (b P) P
namespace Register
variable{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
variable{l₀:Lens τ ι ν}
theorem anE(reg:Register N C E i ayn b r)(ss:baH N G C E rows)
  (thin:l₀.ap0)(minY:l₀.coeff*3≤F.Y)(hc:l₀.Compatible F E)
  (hz:Lens.ido F ayn id (fun P=>(r P).N))
  (w:Entry→ℚ)
  (reb:l₀.hHW F ayn id (fun P=>w (r P)))
  (ha:∀P∈ayn,w (r P)≠0→ P≠ ⊥ ∧ w (r P)=l₀.aav E (b P) P ∧
   l₀.h4A F P∧F.f*w (r P)≤(r P).N):
  l₀.n4R N C F rows ayn (fun P=>w (r P)) (fun P=>(r P).t) (fun P=>(r P).N):=by
 apply l₀.nVg (M:=id) (ax:=b) thin minY ss.weights ss.scale hc ss.inside _ _ _ _ _ hz reb
 · intro P hp
   by_cases hw:w (r P)=0
   · exact hw.ge
   obtain⟨hn,he,_⟩:=ha P hp hw
   rw[he]
   exact l₀.nn ss.scale.aaS (reg.parent P hp hn)
 · intro P hp
   exact(Dual.gcn _).trans (reg.time P hp)
 · intro P hp
   by_cases hw:w (r P)=0
   · rw[hw,mul_zero]
     exact reg.afs P hp
   exact(ha P hp hw).2.2.2
 · exact fun _ _ _ _ _ _ h=>h
 intro P hp hw
 obtain⟨hn,he,hs,_⟩:=ha P hp hw
 exact⟨reg.parent P hp hn,he,hs,(reg.start P hp hn).1⟩
theorem outer(reg:Register N C E i ayn b r)(ss:baH N G C E rows)
  (hp:i.check=true)(p:Projection)(w:Entry→ℚ)
  (hF:Focus N p.π fyS (adu p.o baw.avW.baD.aEO) (unitC C) 4 rows)
  (ha:∀P∈ayn,P≠ ⊥ → w (r P)=p.a9j E (b P) P)
  (hz:∀P∈ayn,P= ⊥ → w (r P)=0):
  kBq rows (value 215000) (value i.gap) (E*Dual.V) ayn
   (fun P=>w (r P)) (fun P=>(r P).t):=by
 let U:=ayn.filter (· ≠ ⊥)
 have hv (P) (h:P∈U):=mem_filter.mp h
 have hc:=p.kBy (U₀:=U) (M:=id) (f:=b) (t:=fun P=>(r P).t) ss.weights ss.scale
  (Dual.gcn 215000) (hFO hp).1 hF (fun _ _ _ _ h=>h)
  (fun P h=>reg.parent P (hv P h).1 (hv P h).2)
  (fun P h=>reg.start P (hv P h).1 (hv P h).2)
  (fun P h=>reg.time P (hv P h).1)
 refine rex hc (fun P h=>(ha P (hv P h).1 (hv P h).2).symm) ?_ ?_
 · intro P h hn
   exact hz P h (by by_contra h₀;exact hn (mem_filter.mpr ⟨h,h₀⟩))
 intro P h
 by_cases he:P= ⊥
 · exact(hz P h he).ge
 rw[ha P h he]
 exact p.hF7 ss.scale.aaS (reg.parent P h he)
end Register
end ahk.Geo
end
namespace ahk
namespace aeH
open Finset
structure kC6(F:aeH) (cut:ℚ) (mode:ℕ) {m:ℚ}
  (L:aeP m){ι:Type}(I:Finset ι)(w t n:ι→ℚ)(z s c b Q:ℚ):Prop where
 nonneg:∀i∈I,0≤w i
 time:∀i∈I,0≤t i
 agx:∀i∈I,F.f*w i≤n i
 axa:∀J⊆I,0<(∑i∈J,w i)→ ∀i<L.n,0<L.R i →
  ∃(P:j3K (L.R i)) (U:Residual3 (L.R i)),
   (z<L.level i→ P.j3N (L.level i-z) s c b Q) ∧
   Alignment P mode U ∧
   F.ree ℕ cut U.r₁ U.r₂ J w t n (L.R i) (L.level i)
 apF:∀{W a T:ℚ} {J:Finset ι},kC5 F cut W a T →
  J⊆I→ W≤(∑i∈J,w i)→ ∀i<L.n,0<L.R i →
   rea ((if mode=3 then 2 else 3)+1) (L.R i) (L.level i) (mean J w t) a T
 kEo:0<Q→ ∀i<L.n,0<L.R i→z<L.level i →
  hJz (L.R i) (L.level i-z) s c b Q
 kC9:mode=3→ ∀{W a T:ℚ} {J:Finset ι},kC5 F cut W a T →
  J⊆I→ W≤(∑i∈J,w i)→0<Q →
  ∀i<L.n,0<L.R i→z<L.level i →
   hJ3 (L.R i) (L.level i-z) s c b Q (L.level i) (mean J w t) a T
end aeH
end ahk
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
open ahk.Dual (val)
open ahk.Certificate (Parameters)
variable{G C:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}
variable{M:ℕ}{tab:aeP (val M)}
local notation "unitC" => baw.avW.factor
local instance re5:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable{z s c b Q:ℚ}{κ:Type}{I:Finset κ}{w t n:κ→ℚ}{F:aeH}
theorem baH.reC(ss:baH N G C E tab):
  ∀i<tab.n,0<tab.R i→ ∃j:ℕ,j≤N.T∧(j:ℚ)/unitC C=tab.level i ∧
   tab.R i≤Lens.reB (N.V j):=by
 intro i hi hR
 obtain⟨j,he,hr⟩:=ss.raw i hi
 obtain⟨k,d,hk,hk',_⟩:=ss.base.axa i hi hR
 have heq:=he.trans hk'.symm
 rw[div_eq_div_iff ss.scale.fac.ne' ss.scale.fac.ne'] at heq
 have hjk:j=k:=Nat.cast_injective (R:=ℚ) (mul_right_cancel₀ ss.scale.fac.ne' heq)
 exact⟨j,hjk.symm ▸ hk,he,hr⟩
variable{δ:ℚ}
theorem baH.nh8(ss:baH N G C E tab)
  (h:n4O N C tab z s δ b Q)(hQ:0<Q)
  (i:ℕ)(hi:i<tab.n)(hR:0<tab.R i)(hu:z<tab.level i):
  hJz (tab.R i) (tab.level i-z) s δ b Q:=by
 obtain⟨j,hj,he,hrank⟩:=ss.reC i hi hR
 rcases h with h|h
 · obtain⟨d,hpay⟩:=h.real hQ
   exact d.axa hpay (ss.box j) hrank hj he hu
 obtain⟨d,hpay⟩:=h.real hQ
 exact d.axa hpay (ss.box j) hrank hj he hu
theorem baH.rez(ss:baH N G C E tab)
  (hp:n4O N C tab z s c b Q)
  (h:hEZ.n4R N C F tab I w t n)
  {W a T:ℚ}{J:Finset κ}
  (rate:kC5 F (hEZ.ahw F) W a T)
  (hJ:J⊆I)(hw:W≤ ∑i∈J,w i)(hQ:0<Q)
  (i:ℕ)(hi:i<tab.n)(hR:0<tab.R i)(hu:z<tab.level i):
  hJ3 (tab.R i) (tab.level i-z) s c b Q (tab.level i) (mean J w t) a T:=by
 obtain⟨j,hj,he,hrank⟩:=ss.reC i hi hR
 have mov:=h.witness rate hJ hw j hj
 rw[←he] at hu ⊢
 rcases hp with hp|hp
 · obtain⟨d,hpay⟩:=hp.real hQ
   exact Lens.reA hHf (.inl rfl) d hpay (ss.box j) hrank hj hu mov
 obtain⟨d,hpay⟩:=hp.real hQ
 exact Lens.reA idy (.inr rfl) d hpay (ss.box j) hrank hj hu mov
theorem baH.nVh(ss:baH N G C E tab)
  (hp:n4O N C tab z s c b Q)
  (h:hEZ.n4R N C F tab I w t n):
  F.kC6 (hEZ.ahw F) 3 tab I w t n z s c b Q:=by
 refine⟨h.nonneg,h.time,h.agx,?_,h.reT
  ⟨fy2,fyw,rfl⟩ ss.box ss.reC,ss.nh8 hp,?_⟩
 swap
 · intro _ W a T J rate hJ hw hQ i hi hR hu
   exact ss.rez hp h rate hJ hw hQ i hi hR hu
 intro J hJ hpos i hi hR
 rcases hp with hp | hp
 · obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.fAJ hi hR
   exact⟨u.four,q.three,hp.old i hi hR j f hj he u,.base q.three hc,
    h.axa J hJ hpos i hi hR j d hj he q⟩
 · obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.reR hi hR
   exact⟨u.four,q.three,hp.old i hi hR j f hj he u,.base q.three hc,
    h.axa J hJ hpos i hi hR j d hj he q⟩
theorem baH.idA(ss:baH N G C E tab)
  (hp:n4O N C tab z s c b Q)
  (h:hHf.lens.n4R N C F tab I w t n):
  F.kC6 (hHf.lens.ahw F) 5 tab I w t n z s c b Q:=by
 refine⟨h.nonneg,h.time,h.agx,?_,h.reT
  ⟨fy3,fyx,rfl⟩ ss.box ss.reC,ss.nh8 hp,by intro hmode;contradiction⟩
 intro J hJ hpos i hi hR
 rcases hp with hp | hp
 · obtain⟨j,d,hj,he,u⟩:=ss.left.axa i hi hR
   exact⟨u.four,u.four.toResidual3,hp.old i hi hR j d hj he u,.auP u.four,
    h.axa J hJ hpos i hi hR j d hj he u⟩
 · obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.reQ hi hR
   exact⟨u.four,q.four.toResidual3,hp.old i hi hR j f hj he u,.right q.four hc,
    h.axa J hJ hpos i hi hR j d hj he q⟩
end ahk.Geo
end
namespace ahk.aeH
open Finset ahk.Certificate ahk.Certificate.Tangent
variable{ι:Type}{F:aeH}{mode n:ℕ}{m t₀ s δ b Q cut:ℚ}
variable{L:aeP m}{I:Finset ι}{weight t N:ι→ℚ}
section
variable{W a T g ρ z X₀ U m₀ k α β:ℚ}
/-- Bound one level by a pressure cap and a supporting plane. The cap is needed only
after the proposed stopping time. Both projections may use the same four-variable test. -/
theorem kC6.stop(h:F.kC6 cut mode L I weight t N t₀ s δ b Q)
  (rate:kC5 F cut W a T){J:Finset ι}(hJ:J⊆I)(hw:W≤ ∑i∈J,weight i)
  {i:ℕ}(hi:i<L.n)(hR:0<L.R i)(hρ:ρ≤L.R i)
  (hn:n=if mode=3 then 2 else 3)
  (hg:g≤1)(cap:∀P:j3K (L.R i),
   (t₀<L.level i→ P.j3N (L.level i-t₀) s δ b Q) →
   z<L.level i-mean J weight t→ P.r₁≤g)
  (f:Face n ρ a T g z X₀ U m₀ k α β):
  L.level i≤ mean J weight t+z:=by
 obtain⟨P,V,hp,hlink,hfix⟩:=h.axa J hJ (rate.weight.trans_le hw) i hi hR
 have hc:=hfix.agu rate (fun j hj=>h.nonneg j (hJ hj)) hw
  (fun j hj=>h.agx j (hJ hj))
 by_contra! hz
 have h₀:=cap P hp (by linarith only[hz])
 suffices L.level i-mean J weight t≤z by linarith only[this,hz]
 subst n
 cases hlink with
 | base V hv=>exact Face.base f hR hρ rate.scale h₀ hv hc
 | left=>exact Face.other (V:=P) f hR hρ rate.scale h₀ hg (by simpa using P.rank₄) hc
 | right V hv=>exact Face.other f hR hρ rate.scale h₀ hg hv hc
end
section
variable{W a T g ρ z X₀ U m₀ k α β v:ℚ}
def rei(t₀ s δ b Q ρ v g:ℚ):Prop:=
 ∀{R w:ℚ},ρ<R→v<w→ ∀P:j3K R,
  (t₀<w→ P.j3N (w-t₀) s δ b Q)→ P.r₁≤g
theorem rer:rei t₀ s δ b Q ρ v 1:=fun _ _ P _=>P.bound
theorem kC6.width(h:F.kC6 cut mode L I weight t N t₀ s δ b Q)
  (rate:kC5 F cut W a T){J:Finset ι}(hJ:J⊆I)(hw:W≤ ∑i∈J,weight i)
  (ht:mean J weight t≤z)(hρ:0≤ρ)
  (hn:n=if mode=3 then 2 else 3)
  (hg:g≤1)(hv:0≤v)(cap:rei t₀ s δ b Q ρ v g)
  (f:Face n ρ a T g (v-z) X₀ U m₀ k α β):
  L.hHt ρ v:=by
 refine⟨hv,?_⟩
 intro i hi hr
 by_contra! hh
 have hc:=h.stop rate hJ hw hi (hρ.trans_lt hr) hr.le hn hg
  (fun P hp _=>cap hr hh P hp) f
 linarith
def rej(n:ℕ)(t₀ s δ b Q ρ a T z v:ℚ):Prop:=
 0≤v∧ ∃g X₀ U m₀ k α β,g≤(1:ℚ)∧rei t₀ s δ b Q ρ v g ∧
  Face n ρ a T g (v-z) X₀ U m₀ k α β
theorem kC6.average(h:F.kC6 cut mode L I weight t N t₀ s δ b Q)
  (rate:kC5 F cut W a T)(hn:n=if mode=3 then 2 else 3)
  {D:ℕ}(hd:0<D)(x:ℕ→ℚ)
  (paths:∀j<D,L.hHt (aha D j) (x j)∨rej n t₀ s δ b Q (aha D j) a T z (x j))
  (budget: ∑j∈range D,x j<(D:ℚ)*m):
  kC4 I weight t W z:=by
 intro J hJ _ hw
 by_contra! hh
 apply not_le_of_gt budget
 apply L.integrate hd
 intro j hj
 rcases paths j hj with hw'|⟨hv,g,X₀,U,m₀,k,α,β,hg,hc,hf⟩
 · exact hw'
 exact h.width rate hJ hw hh.le (hKq _ _) hn hg hv hc hf
end
end ahk.aeH
noncomputable section
namespace ahk.Certificate.Interval
open ahk.Geo
structure gio(E:ℚ) where
 g:aeH
 h:aeH
 gl:nfu
 hl:nfu
 gc:hEZ.Compatible g E
 hc:hHf.lens.Compatible h E
 gm:hEZ.coeff*3≤g.Y
 hm:hHf.lens.coeff*3≤h.Y
 aEO:h.L=g.L
 aas:h.A=g.A
 gv:gl.Valid g 100000000 (hEZ.ahw g)
 hv:hl.Valid h 100000000 (hHf.lens.ahw h)
def h5H:gio (15959/1000) where
 g:=mg0
 h:=mh0
 gl:=dg0
 hl:=dh0
 gc:=by constructor<;>norm_num[mg0,hEZ,h4z,Dual.V]
 hc:=by constructor<;>norm_num[mh0,Projection.lens,h4z,Dual.V]
 gm:=by norm_num[hEZ,mg0]
 hm:=by norm_num[Projection.lens,mh0]
 aEO:=rfl
 aas:=rfl
 gv:=by
  convert reG using 1
  norm_num[Lens.ahw,hEZ,h4z,mg0]
 hv:=by
  convert reL using 1
  norm_num[Lens.ahw,Projection.lens,h4z,mh0]
def h5I:gio (16374/1000) where
 g:=mg1
 h:=mh1
 gl:=dg1
 hl:=dh1
 gc:=by constructor<;>norm_num[mg1,hEZ,h4z,Dual.V]
 hc:=by constructor<;>norm_num[mh1,Projection.lens,h4z,Dual.V]
 gm:=by norm_num[hEZ,mg1]
 hm:=by norm_num[Projection.lens,mh1]
 aEO:=rfl
 aas:=rfl
 gv:=by
  convert reH using 1
  norm_num[Lens.ahw,hEZ,h4z,mg1]
 hv:=by
  convert reM using 1
  norm_num[Lens.ahw,Projection.lens,h4z,mh1]
def h5T:gio (17484/1000) where
 g:=mg2
 h:=mh2
 gl:=dg2
 hl:=dh2
 gc:=by constructor<;>norm_num[mg2,hEZ,h4z,Dual.V]
 hc:=by constructor<;>norm_num[mh2,Projection.lens,h4z,Dual.V]
 gm:=by norm_num[hEZ,mg2]
 hm:=by norm_num[Projection.lens,mh2]
 aEO:=rfl
 aas:=rfl
 gv:=by
  convert reI using 1
  norm_num[Lens.ahw,hEZ,h4z,mg2]
 hv:=by
  convert reN using 1
  norm_num[Lens.ahw,Projection.lens,h4z,mh2]
def h55:gio (16095/1000) where
 g:=mg3
 h:=mh3
 gl:=dg3
 hl:=dh3
 gc:=by constructor<;>norm_num[mg3,hEZ,h4z,Dual.V]
 hc:=by constructor<;>norm_num[mh3,Projection.lens,h4z,Dual.V]
 gm:=by norm_num[hEZ,mg3]
 hm:=by norm_num[Projection.lens,mh3]
 aEO:=rfl
 aas:=rfl
 gv:=by
  convert reJ using 1
  norm_num[Lens.ahw,hEZ,h4z,mg3]
 hv:=by
  convert reO using 1
  norm_num[Lens.ahw,Projection.lens,h4z,mh3]
def h6c:gio (10751/1000) where
 g:=mg4
 h:=mh4
 gl:=dg4
 hl:=dh4
 gc:=by constructor<;>norm_num[mg4,hEZ,h4z,Dual.V]
 hc:=by constructor<;>norm_num[mh4,Projection.lens,h4z,Dual.V]
 gm:=by norm_num[hEZ,mg4]
 hm:=by norm_num[Projection.lens,mh4]
 aEO:=rfl
 aas:=rfl
 gv:=by
  convert reK using 1
  norm_num[Lens.ahw,hEZ,h4z,mg4]
 hv:=by
  convert reP using 1
  norm_num[Lens.ahw,Projection.lens,h4z,mh4]
end ahk.Certificate.Interval
end
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
open baw baw.baA baw.avW abk.Geometry Finset Module
section
open ahk.Certificate.a9e ahk.Dual
open ahk.Certificate (rat)
open scoped Classical
variable{G C M:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}{rows:aeP (value M)}
variable{ayn:Finset (Ideal R)}{r:Ideal R→Entry}{b:Ideal R→Bool}
variable{i j:Bin}{l:List Bin}{ajC:ℕ→ℕ→ Prop}
variable{a:Certificate.Interval.gio E}
structure nUK{E:ℚ} (a:Certificate.Interval.gio E)
  (ayn:Finset (Ideal R))(r:Ideal R→Entry):Prop where
 nU0:Lens.ido a.g ayn id (fun P=>(r P).N)
 base:∀P∈ayn,(r P).g≠0 →
  hEZ.h4A a.g P∧a.g.f*(r P).g≤(r P).N
 apx:∀P∈ayn,(r P).h≠0 →
  hHf.lens.h4A a.h P∧a.h.f*(r P).h≤(r P).N
structure nXB{E:ℚ} (a:Certificate.Interval.gio E) (N:Net Ω (Fin 5)) (C:ℕ) {M:ℕ}
  (rows:aeP (value M))(i:Bin)(ayn:Finset (Ideal R))(r:Ideal R→Entry):Prop where
 g:hEZ.n4R N C a.g rows ayn (fun P=>(r P).g)
  (fun P=>(r P).t) (fun P=>(r P).N)
 h:hHf.lens.n4R N C a.h rows ayn (fun P=>(r P).h)
  (fun P=>(r P).t) (fun P=>(r P).N)
 B:kBq rows (value 215000) (value i.gap) (E*Dual.V) ayn
  (fun P=>(r P).H) (fun P=>(r P).t)
 J:kBq rows (value 215000) (value i.gap) (E*Dual.V) ayn
  (fun P=>(r P).J) (fun P=>(r P).t)
 jet:a.g.kC6 (hEZ.ahw a.g) 3 rows ayn (fun P=>(r P).g)
  (fun P=>(r P).t) (fun P=>(r P).N)
  (value 215000) (value i.gap) (value (i.stop-215000)) (value 170000) (rat 200 i.lo)
 plane:a.h.kC6 (hHf.lens.ahw a.h) 5 rows ayn (fun P=>(r P).h)
  (fun P=>(r P).t) (fun P=>(r P).N)
  (value 215000) (value i.gap) (value (i.stop-215000)) (value 170000) (rat 200 i.lo)
theorem Register.sources(reg:Register N C E i ayn b r)(ss:baH N G C E rows)
  (loc:nXC N C rows ajC l i j)(aav:nUK a ayn r)
  (sg:hEZ.hHW a.g ayn id (fun P=>(r P).g))
  (sh:hHf.lens.hHW a.h ayn id (fun P=>(r P).h)):
  nXB a N C rows i ayn r:=by
 have hg:=reg.anE ss Lens.nUY a.gm a.gc aav.nU0 Entry.g sg (by
  intro P hp hw
  have hn:P≠ ⊥ := by
   intro he
   apply hw
   rw[Entry.g,(reg.idle P hp he).1]
   rfl
  refine⟨hn,?_,aav.base P hp hw⟩
  unfold Entry.g at hw ⊢
  split_ifs at hw ⊢
  · exact reg.jet P hp hn
  contradiction)
 have inv:Lens.ido a.h ayn id (fun P=>(r P).N):=by
  intro F hf hu hs ad3 I hI hi
  rw[a.aas]
  rw[a.aEO] at ad3
  exact aav.nU0 F hf hu hs ad3 I hI hi
 have hh:=reg.anE ss (Lens.idw hHf) a.hm a.hc inv Entry.h sh (by
  intro P hp hw
  have hn:P≠ ⊥ := by
   intro he
   apply hw
   rw[Entry.h,(reg.idle P hp he).1]
   rfl
  refine⟨hn,?_,aav.apx P hp hw⟩
  unfold Entry.h at hw ⊢
  split_ifs at hw ⊢
  · exact reg.first P hp hn
  contradiction)
 exact⟨hg,hh,reg.outer ss loc.valid hHf Entry.H ss.left reg.first
  (fun P hp he=>(reg.idle P hp he).2.1),
  reg.outer ss loc.valid idy Entry.J ss.right reg.second
   (fun P hp he=>(reg.idle P hp he).2.2),
  ss.nVh loc.lower hg,ss.idA loc.lower hh⟩
end
section
open scoped Classical
local instance re2:Infinite (Generic 1):=
 Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable{U V:System}{c f F:R}{r:ℚ}{d:ℕ→ℕ}
/-- The loss in first mixed degree for a factor that survives restriction of
the first seed. The normalization is chosen so the whole box has cost 88024. -/
def reV(f:R):ℚ:=
 3/4*(owe slots f/pwN)+(wt (fsT slots 1) f:ℚ)*88024/(4*276800)
theorem reZ(f:R):0≤reV f:=
 add_nonneg (mul_nonneg (by norm_num) (div_nonneg (pvx _ _) (by norm_num[pwN])))
  (by positivity)
theorem reY(hc:c≠0)(hf:f≠0):
  reV (c*f)=reV c+reV f:=by
 simp only[reV,owe,pvw,wt,
  bcA _ (bcs slots) hc hf,
  bcA _ (bcr slots) hc hf,
  bcA _ (fy8 slots 1) hc hf,Nat.cast_add]
 ring
theorem re0(hc:c≠0)(n:ℕ):reV (c^n)=n*reV c:=by
 unfold reV owe
 rw[pvw,pvw,f2E (bcs slots) hc,f2E (bcr slots) hc,
  f2E (fy8 slots 1) hc]
 push_cast
 ring
theorem reW(hf:f∈ba8 slots Ω 88021 28892 baw.avW.baD.aEO):
  reV f≤88024-(3/4*(ou2 3 3/pwN)+88024/(4*276800)):=by
 obtain⟨h₁,h₂,h₃⟩:=(ba9 slots).mp hf
 have h₁':(wt (fsQ slots) f:ℚ)≤88021:=by exact_mod_cast h₁
 have h₂':(wt (fsP slots) f:ℚ)≤28892:=by exact_mod_cast h₂
 have h₃':(wt (fsT slots 1) f:ℚ)≤276799:=
  by exact_mod_cast (show wt (fsT slots 1) f≤276799 from h₃ 1)
 norm_num[reV,owe,pvw,pwN]
 linarith only[h₁',h₂',h₃']
theorem re1(hc:c≠0)(hpr:Primitive V)
  (hf:f∈V)(ht:fyu slots V f)
  (p:fyv fyS (adu fy3 baw.avW.baD.aEO)
   (fyZ (Generic 1) (dIt fza Ω) (auB c V)) 4 r d):
  ratio d 1*88024=reV f +
   (3/4*(ou2 3 3/pwN)+88024/(4*276800)):=by
 obtain⟨b,hb,hb',hbj,hbi,hbs⟩:=fyv.fyR (n:=2) fyx hc hpr hf ht p
 have ht₄:=fzi (E:=fyS) (adu fy3 baw.avW.baD.aEO) hb
 have he:d 0=fzb 4 (adu fy3 baw.avW.baD.aEO):=p.volume
 have hi:fy3 (.inl 0)=1:=rfl
 have hl:adu fy3 baw.avW.baD.aEO 0=276799:=rfl
 rw[hb',hbj,hbi,hbs 0,hi,hl,←he] at ht₄
 unfold baw.baA.normalized at ht₄
 rw[mul_div_right_comm] at ht₄
 unfold ratio
 rw[ht₄]
 simp only[reV,owe,pvw,Nat.cast_add]
 push_cast
 ring
theorem re3(hv:U≤ba8 slots Ω 88021 28892 baw.avW.baD.aEO)(hF:F≠0)
  (hd:∀f∈U,F∣f)
  (p:fyv fyS (adu fy3 baw.avW.baD.aEO)
   (fyZ (Generic 1) (dIt fza Ω) U) 4 r d):
  p.four.r₁*88024+reV F≤88024:=by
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
 have hsub:V≤ba8 slots Ω 88021 28892 baw.avW.baD.aEO:=
  fun _ h=>fyM slots hc (fyM slots hF (hv h))
 have:=(fyC slots Ω 88021 28892 baw.avW.baD.aEO).2
 have:Module.Finite Ω V:=Submodule.finiteDimensional_of_le hsub
 obtain⟨⟨f,hf⟩,ht⟩:=(fyT slots (show V≠ ⊥ from fyL hV hdiv)).choose
 have hh:=re1 (d:=d) (r:=r) (mul_ne_zero hF hc) hpr hf ht
  (by rw[hm];exact p)
 have hcf:F*(c*f)∈U:=hf
 have hk:=reW (hv hcf)
 rw[reY hF (mul_ne_zero hc ht.1),reY hc ht.1] at hk
 change ratio d 1*88024+reV F≤88024
 linarith only[hk,hh,reZ c]
variable{N:Net Ω (Fin 5)}{C D:ℕ}{z k:ℚ}
local notation "unitC" => baw.avW.factor
/-- A common factor accumulating after time z forces an affine upper
bound on the first residual of each section. -/
def nXF(N:Net Ω (Fin 5))(C:ℕ)(z k:ℚ):Prop:=
 ∀{t:ℕ} {r:ℚ} {d:ℕ→ℕ},t≤N.T →
 ∀p:fyv fyS (adu fy3 baw.avW.baD.aEO)
  (fyZ (Generic 1) (dIt fza Ω) (N.V t)) 4 r d,
  p.four.r₁≤1-k*((t:ℚ)/unitC C-z)
theorem re4(hc:0<C)(hd:0<D)(hk:0≤k)
  (ad3:k*D≤reV F*C)
  (hb:∀t,N.V t≤ba8 slots Ω 88021 28892 baw.avW.baD.aEO)
  (hn:F≠0)(hf:∀i≤N.T, ∀j:ℕ,
   z*unitC C+(j:ℚ)*D< i→ ∀f∈N.V i,F^(j+1)∣f):
  nXF N C z k:=by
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
 have hh:=re3 (hb t) (pow_ne_zero (j+1) hn) (hf t ht j hlt) p
 rw[re0 hn,Nat.cast_succ] at hh
 have hs:=mul_le_mul_of_nonneg_left ((div_le_iff₀ hD).mp hj₂) hk
 have hs':=mul_le_mul_of_nonneg_left ad3 (show 0≤(j:ℚ)+1 by positivity)
 have he:((t:ℚ)/unitC C)*unitC C=t:=div_mul_cancel₀ _ hcu.ne'
 unfold baw.avW.factor at *
 apply le_of_mul_le_mul_right _ hC
 linarith only[mul_le_mul_of_nonneg_right hh hC.le,hs,hs',congrArg (fun a:ℚ=>k*a) he]
open f2k
open ahk.Certificate.a9e (Bounded)
variable{G M:ℕ}{E:ℚ}{tab:aeP (ahk.Dual.val M)}
theorem reX(hx:4≤wt (fsQ slots) F)(hy:1≤wt (fsP slots) F)
  (hb:6≤wt (fsT slots 1) F):(304:ℚ)/100≤reV F:=by
 have hx':(4:ℚ)≤wt (fsQ slots) F:=by exact_mod_cast hx
 have hy':(1:ℚ)≤wt (fsP slots) F:=by exact_mod_cast hy
 have hb':(6:ℚ)≤wt (fsT slots 1) F:=by exact_mod_cast hb
 rw[reV,owe,pvw,pwN]
 linarith only[hx',hy',hb']
/-- A divisor outside the two smaller tag classes reduces the first
    residual of the section in every subsequent layer. -/
theorem baH.reU(ss:baH N G C E tab)
  (b:Bounded N (z*unitC C) G C):
  nXF N C z (304/100) ∨
  ∀{F},f2l N (z*unitC C) C F→ reh F ∧
   (4≤wt (fsQ slots) F→1≤wt (fsP slots) F→wt (fsT slots 1) F≤5):=by
 by_cases h:nXF N C z (304/100)
 · exact .inl h
 right
 intro F hf
 refine⟨b.agu hf,?_⟩
 intro hx hy
 by_contra! h'
 exact h (re4 ss.weights.pos ss.weights.pos (by norm_num)
  (mul_le_mul_of_nonneg_right (reX hx hy h') (Nat.cast_nonneg _)) ss.box hf.1 hf.2)
variable{κ:Type}{I:Finset κ}{w t n:κ→ℚ}{H:aeH}
/-- The pressure witness and this shadow witness may use different
    projections, so each estimate can be applied independently. -/
theorem baH.n4Y(ss:baH N G C E tab)
  (hs:nXF N C z k)
  (h:hEZ.n4R N C H tab I w t n)
  {J:Finset κ}(hJ:J⊆I)(hpos:0 < ∑j∈J,w j)
  {i:ℕ}(hi:i<tab.n)(hR:0<tab.R i):
  ∃(P:j3K (tab.R i)) (U:Residual3 (tab.R i)),
   P.r₁≤1-k*(tab.level i-z) ∧
   aeH.Alignment P 3 U ∧
   H.ree ℕ (hEZ.ahw H) U.r₁ U.r₂ J w t n (tab.R i) (tab.level i):=by
 obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.fAJ hi hR
 have htop:=hs hj u
 rw[he] at htop
 exact⟨u.four,q.three,htop,.base q.three hc,h.axa J hJ hpos i hi hR j d hj he q⟩
end
end ahk.Geo
end
set_option backward.isDefEq.respectTransparency false
namespace ahk.Certificate.a9e.a9c
def budget(n:ℕ):ℚ:=(n:ℚ)/10000000000000000
end ahk.Certificate.a9e.a9c
namespace ahk.j3K
variable{R s h u q Q x y z ρ d b D:ℚ}{P:j3K R}
lemma rew(hP:P.j3N u s d b Q)(hd:0<d)(hs:h≤ s)(hl:d≤h)
  (hb:0<b)(hu:s<u):
  P.j3N u h d b Q:=by
 have h₀:=hd.trans_le hl
 have h₁:=h₀.trans_le hs
 have h₂:=h₁.trans hu
 have h₃:=hs.trans_lt hu
 have h₄:=hl.trans h₃.le
 unfold j3N at *
 rw[min_eq_right hu.le,min_eq_right h₄,mul_div_cancel_right₀ _ hd.ne',ite_eq_right hu.not_ge] at hP
 rw[min_eq_right h₃.le,min_eq_right h₄,mul_div_cancel_right₀ _ hd.ne',ite_eq_right h₃.not_ge]
 apply le_of_mul_le_mul_right _ h₁
 have hA:=sub_nonneg.mpr P.step₂
 have hB:=sub_nonneg.mpr P.step₃
 have hC:=sub_nonneg.mpr P.step₄
 have hc:0≤(d+b)/(u+b):=by positivity
 have he:0≤b/(u+b):=by positivity
 have hm:0≤(h+b)/(u+b)*s-(s+b)/(u+b)*h:=by
  rw[div_mul_eq_mul_div,div_mul_eq_mul_div,←sub_div]
  exact div_nonneg (by linarith only[mul_le_mul_of_nonneg_right hs hb.le]) (by positivity)
 unfold post at *
 linarith only[mul_le_mul_of_nonneg_right hP h₀.le,
  mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr P.bound),
  mul_nonneg hm hA,mul_nonneg hm (mul_nonneg hc hB),
  mul_nonneg hm (mul_nonneg hc (mul_nonneg he hC))]
/-- A test at the largest pre-cutoff permits the post-cutoff estimate
    at the smallest gap, without assuming continuity at the switch. -/
lemma j3N.restrict(hP:P.j3N u s d b Q)(hd:0<d)(hdD:d≤D)
  (hD:D≤h)(hs:h≤ s)(hb:0<b)(hq:0<q)(hQ:q≤Q)
  (hρ:0≤ρ)(hR:ρ<R)(hz:z^3≤ρ^2)(hz₁:z≤1)(hz₂:ρ≤z)
  (hx:0≤x)(hu:x<u)
  (hpre:x<s→j3W (b/(x+b)) z ρ≤q*x^2*min x D/D):
  P.j3N u h D b Q:=by
 have h₀:=hd.trans_le hdD
 have h₁:=h₀.trans_le hD
 have h₂:=h₁.trans_le hs
 have h₃:=hx.trans_lt hu
 have hd':=hP.abi h₃ h₂ hd hb.le (hq.le.trans hQ) hdD
 rcases lt_or_ge s u with hh|hh
 · exact rew hd' h₀ hs hD hb hh
 unfold j3N at hd'
 rw[min_eq_left hh,ite_eq_left hh] at hd'
 have hub:0<u+b:=by positivity
 have hy:0≤b/(u+b):=by positivity
 have hy':b/(u+b)≤1:=(div_le_one hub).mpr (by linarith)
 have hyy:b/(u+b)≤b/(x+b):=by gcongr
 have hP':=(hd'.trans (P.pre_le hρ hR hz hz₁ hy hy')).trans
   ((j3X hz₂ hyy).trans (hpre (hu.trans_le hh)))
 exfalso
 apply hP'.not_gt
 apply(div_lt_div_iff_of_pos_right h₀).mpr
 have hx':=le_min hx h₀.le
 have hu':=lt_min h₃ h₀
 calc
  _≤q*x^2*min u D:=by gcongr
  _<q*u^2*min u D:=by gcongr
  _≤Q*u^2*min u D:=by gcongr
  _=_:=by ring
end ahk.j3K
namespace ahk.Certificate.a9e.nXA
section
open j3K
structure Range where
 n:ℕ
 q:ℕ
 first:ℕ
 top:ℕ
 gap:ℕ
structure Valid(r:Range) (s d Q z:ℚ):Prop where
 count:0<r.n
 active:0<r.q
 low:215000<r.top
 good:r.top-215000≤r.first
 positive:0<d
 cap:d≤value (r.top-215000)
 agx:rat 200 r.q≤Q
 aE7:value r.first≤ s
 limit:s≤value r.gap
 d31:z≤value (r.gap+215100)
structure Witness where
 kind:ℕ
 x:ℕ
 p:ℕ
 y:ℕ
 t:ℕ
 u:ℕ
 v:ℕ
 b:ℕ
def before(r:Range)(w:Witness)(a i:ℕ):=
 w.x-215000<r.gap →
 hKc r.n 100000000 (r.top-215000) 170000 r.q 200 (w.x-215000) a i
instance (r:Range) (w:Witness) (a i:ℕ):Decidable (before r w a i):=by
 unfold before;infer_instance
def Witness.test(r:Range)(m A T a:ℕ)(w:Witness)(i:ℕ):Bool:=
 decide (215000≤w.x) &&
 if w.kind=0 then
  decide (before r w a i∧w.p≤100000000∧w.p^4*r.n≤ i*100000000^4 ∧
   hKb 100000000 r.first (r.top-215000) 170000 r.q 200 (max (w.x-215000) r.first) w.p)
 else if w.kind=4 then decide (T≤A∧m+A≤w.x)
 else
  (decide (m≤w.x) && kBV r.n 100000000 A T (w.x-m) w.p w.u w.v w.b i) &&
  if w.kind=3 then decide (100*100000000+304*(r.gap+215100)≤100*w.p+304*w.x)
  else decide (100000000≤w.p∨before r w a i ∧
   reu r.n 100000000 r.first (r.top-215000) 170000 r.q 200 (w.x-215000) w.p w.y w.t i)
variable{r:Range}{w:Witness}{s d Q z R l:ℚ}{i m A T:ℕ}
variable{root:ℕ→ℕ}{P:j3K R}
lemma cap(h:Valid r s d Q z)(hZ:hKk r.n 100000000 root=true)
  (hi:i<r.n)(hR:aha r.n i<R)(hx:value w.x<l)(ht:215000≤w.x)
  (hP:value 215000<l→ P.j3N (l-value 215000) s d (value 170000) Q)
  (hc:before r w (root i) i):
  P.j3N (l-value 215000) (value r.first) (value (r.top-215000)) (value 170000) Q ∧
  (value (w.x-215000)<value r.first →
   j3W (value 170000/(value (w.x-215000)+value 170000)) (value (root i)) (aha r.n i) ≤
   rat 200 r.q*value (w.x-215000)^2*min (value (w.x-215000)) (value (r.top-215000)) /
    value (r.top-215000)):=by
 have hS:0<(100000000:ℕ):=by decide
 have hv:=h.low
 have hd:0<r.top-215000:=by omega
 have hg:=(hKl hS).mpr h.good
 obtain⟨hz,hz₁,hz₂⟩:=hKk.sound h.count hS hZ hi
 have pre:value (w.x-215000)<s →
   j3W (value 170000/(value (w.x-215000)+value 170000)) (value (root i)) (aha r.n i) ≤
   rat 200 r.q*value (w.x-215000)^2*min (value (w.x-215000)) (value (r.top-215000)) /
    value (r.top-215000):=by
  intro hlt
  have hu:w.x-215000<r.gap:=
   lt_of_not_ge fun he=>(hlt.trans_le h.limit).not_ge ((hKl hS).mpr he)
  simpa only[hKn hS] using
   hKc.sound hS h.count Dp hd Dp hi hz (hc hu)
 have ht':=((hKl hS).mpr ht).trans_lt hx
 exact⟨(hP ht').restrict h.positive h.cap hg h.aE7 (hKp hS Dp)
  (hKp Dp h.active) h.agx (hKq _ _) hR hz₂ (hKo hS hz) hz₁
  (hG6 _ _) (by rw[rat_sub ht];linarith only[hx]) pre,
  fun u=>pre (u.trans_le h.aE7)⟩
lemma pure(h:Valid r s d Q z)(hZ:hKk r.n 100000000 root=true)
  (hi:i<r.n)(hR:aha r.n i<R)(hx:value w.x<l)(ht:215000≤w.x)
  (hP:value 215000<l→ P.j3N (l-value 215000) s d (value 170000) Q)
  (hc:before r w (root i) i)(hp:w.p≤100000000)
  (hr:w.p^4*r.n≤ i*100000000^4)
  (hh:hKb 100000000 r.first (r.top-215000) 170000 r.q 200 (max (w.x-215000) r.first) w.p):
  False:=by
 have hS:0<(100000000:ℕ):=by decide
 have h₀:=h.low
 have hd:0<r.top-215000:=by omega
 have hs:=hd.trans_le h.good
 obtain⟨hz,hz₁,hz₂⟩:=hKk.sound h.count hS hZ hi
 obtain⟨ha,hb⟩:=cap h hZ hi hR hx ht hP hc
 have hv:hJ5 (rat 200 r.q) (value r.first) (value (r.top-215000))
   (value 170000) (aha r.n i) (value (w.x-215000)) (value w.p) (value (root i)):=by
  refine⟨hG6 _ _,reS h.count hS hr,hz₂,hG6 _ _,hKo hS hp,
   hz₁,hKo hS hz,hb,?_⟩
  unfold value
  rw[←hKm hS]
  exact hKb.sound (s:=r.first) (v:=r.q) (r:=200) (b:=170000) (u:=max (w.x-215000) r.first) hS Dp Dp hp hh
 have hu:=j3R ⟨P,ha⟩ (sub_pos.mpr (((hKl hS).mpr ht).trans_lt hx))
  (hKp hS hs) (hKp hS hd) ((hKl hS).mpr h.good) (hKp hS Dp)
  (hKp Dp h.active) h.agx (hKq _ _) hR hv
 change l-value 215000≤rat 100000000 (w.x-215000) at hu
 rw[rat_sub ht] at hu
 unfold value at hx hu
 linarith only[hu,hx]
end
section
variable{r:Range}{w:Witness}{s d Q z R l:ℚ}{i m A T:ℕ}
variable{root:ℕ→ℕ}{P D:j3K R}{U V:Residual3 R}
def gjD(U:Residual3 R)(l:ℚ)(m A T:ℕ):=
 (max 0 (l-value m-value A*(1-U.r₁)))^2≤(value T)^2*(U.r₁^2-U.r₂)
lemma base(hn:0<r.n)(hR:aha r.n i<R)(hx:value w.x<l)
  (hz:m≤w.x)
  (hm:kBV r.n 100000000 A T (w.x-m) w.p w.u w.v w.b i=true)
  (hp:P.r₁≤value w.p)(ha:aeH.Alignment P 3 U)(hc:gjD U l m A T):False:=by
 cases ha with
 | base U hlink=>
  have hS:0<(100000000:ℕ):=by decide
  have hR₀:=(hKq r.n i).trans_lt hR
  let y:=min 1 (4*P.r₁-3*U.r₁)
  have hy:0<y:=pos_of_mul_pos_left (hR₀.trans_le hlink) (U.pos₃ hR₀).le
  have hy₁:y≤1:=min_le_left ..
  have ha:3*U.r₁+y≤4*rat 100000000 w.p:=by
   have hd:y≤4*P.r₁-3*U.r₁:=min_le_right ..
   unfold value at hp
   linarith only[hd,hp]
  have hvol:U.r₁*R≤y*U.r₂^2:=by
   calc
    U.r₁*R≤U.r₁*(y*U.r₃):=mul_le_mul_of_nonneg_left hlink (U.pos₁ hR₀).le
    _=y*(U.r₁*U.r₃):=by ring
    _≤y*U.r₂^2:=mul_le_mul_of_nonneg_left U.hodge₂ hy.le
  have hlt:=kBV.sound (m:=l-value m) hS hn hm hR (U.pos₁ hR₀) hy (U.pos₂ hR₀).le
   hy₁ ha hvol hc
  rw[rat_sub hz] at hlt
  unfold value at hlt hx
  linarith only[hlt,hx]
lemma re6(hR:0<R)(hm:gjD U l m A T)(ht:T≤A):
  l≤value (m+A):=by
 have ha:0≤value A:=hG6 _ _
 have hu:0<U.r₁:=U.pos₁ hR
 have hv:0≤U.r₂:=(U.pos₂ hR).le
 have hle:value T≤value A:=(hKl (by decide:(0:ℕ)<100000000)).mpr ht
 have ht':0≤value T:=hG6 _ _
 have hmax:max 0 (l-value m-value A*(1-U.r₁))≤value A*U.r₁:=by
  apply le_of_sq_le_sq _ (by positivity)
  apply le_trans hm
  rw[mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ hv) (sq_nonneg _))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht' hle 2) (sq_nonneg _)
 change l≤rat 100000000 (m+A)
 rw[rat_add]
 have h:=(le_max_right _ _).trans hmax
 unfold value at h
 linarith only[h]
theorem Witness.sound(h:Valid r s d Q z)(hZ:hKk r.n 100000000 root=true)
  (hi:i<r.n)(hR:aha r.n i<R)
  (hP:value 215000<l→ P.j3N (l-value 215000) s d (value 170000) Q)
  (hu:aeH.Alignment P 3 U)(hc:gjD U l m A T)
  (hD:D.r₁≤1-(304/100)*(l-z))
  (hv:aeH.Alignment D 3 V)(hd:gjD V l m A T)
  (ht:w.test r m A T (root i) i=true):l≤value w.x:=by
 have hS:0<(100000000:ℕ):=by decide
 by_contra! hx
 unfold test at ht
 obtain⟨ht,hh⟩:=(Bool.and_eq_true _ _).mp ht
 have ht':=of_decide_eq_true ht
 split at hh
 · obtain⟨hb,hp,hr,hf⟩:=of_decide_eq_true hh
   exact pure h hZ hi hR hx ht' hP hb hp hr hf
 split at hh
 · obtain⟨hb,hx'⟩:=of_decide_eq_true hh
   exact hx.not_ge ((re6 ((hKq _ _).trans_lt hR) hc hb).trans ((hKl hS).mpr hx'))
 obtain⟨hh,hj⟩:=(Bool.and_eq_true _ _).mp hh
 obtain⟨hz,hm⟩:=(Bool.and_eq_true _ _).mp hh
 have hz':=of_decide_eq_true hz
 split at hj
 · apply base h.count hR hx hz' hm _ hv hd
   have hx':=(Nat.cast_le (α:=ℚ)).mpr (of_decide_eq_true hj)
   push_cast at hx'
   have hs:=h.d31
   unfold value rat at hx hs ⊢
   push_cast at hs
   linarith only[hx',hx,hs,hD]
 apply base h.count hR hx hz' hm _ hu hc
 rcases of_decide_eq_true hj with hp|⟨hpre,ct⟩
 · exact P.bound.trans ((one_le_div (by norm_num:(0:ℚ)<(100000000:ℕ))).mpr
    (by exact_mod_cast hp))
 have h₁:=h.low
 have h₂:0<r.top-215000:=by omega
 have hg:=h.good
 have hs:=h₂.trans_le hg
 exact(reu.sound h₂ hg h.count rfl hs h₂ hg Dp Dp h.active ct
  (cap h hZ hi hR hx ht' hP hpre).1 h.agx hR
  (by rw[rat_sub ht'];unfold value at hx;exact sub_lt_sub_right hx _)).le
end
end ahk.Certificate.a9e.nXA
noncomputable section
namespace ahk.Certificate.a9e.nXA
open Finset baw baw.baA baw.avW abk.Geometry ahk.Geo
section
def S:ℕ:=100000000
def afn:nfu:=ahk.Certificate.Interval.dg0
structure rd9 where
 A:ℕ
 T:ℕ
 witnesses:ℕ→ Witness
def rd9.checked(o:rd9)(r:Range)(M W z:ℕ)(root:ℕ→ℕ):Bool:=
 afn.check S W o.A o.T &&
 decide (bbK r.n (fun i=>(o.witnesses i).x)<r.n*M) &&
 hJ8 r.n (fun i=>(o.witnesses i).test r z o.A o.T (root i) i)
variable{M G C:ℕ}{N:Net Ω (Fin 5)}{L:aeP (value M)}
variable{E s d Q z:ℚ}{F:aeH}{ι:Type}{I:Finset ι}{w t v:ι→ℚ}
variable{r:Range}{root:ℕ→ℕ}{o:rd9}{W y:ℕ}
structure Source(N:Net Ω (Fin 5)) (C:ℕ) {M:ℕ} (L:aeP (value M))
  (I:Finset ι)(w t v:ι→ℚ)(s d Q z:ℚ)(F:aeH):Prop where
 origin:hEZ.n4R N C F L I w t v
 lower:n4O N C L (value 215000) s d (value 170000) Q
 tag:nXF N C z (304/100)
 rate:afn.Valid F S (hEZ.ahw F)
theorem rd9.bound(sv:baH N G C E L)(h:Valid r s d Q z)
  (src:Source N C L I w t v s d Q z F)(hZ:hKk r.n S root=true)
  (hk:o.checked r M W y root=true):kC4 I w t (value W) (value y):=by
 intro J hJ hp hW
 by_contra! hy
 simp only[checked,Bool.and_eq_true,decide_eq_true_eq,hJ9] at hk
 obtain⟨⟨hs,hc⟩,hd⟩:=hk
 have hs₀:0<S:=by decide
 have hr:=nfu.check.sound hs₀ src.rate hs
 have hLr:=sv.nVh src.lower src.origin
 have hw:=fun i hi=>hLr.nonneg i (hJ hi)
 have hprice:=fun i hi=>hLr.agx i (hJ hi)
 have bound (j:ℕ) (hj:j<r.n):
   L.hHt (aha r.n j) (value (o.witnesses j).x):=by
  refine⟨hG6 _ _,?_⟩
  intro i hi hh
  have hR:=(hKq _ _).trans_lt hh
  obtain⟨P,U,hP,ha,hf⟩:=hLr.axa J hJ hp i hi hR
  obtain⟨D,V,hD,hb,hg⟩:=sv.n4Y src.tag src.origin hJ hp hi hR
  refine Witness.sound h hZ hj hh hP ha ?_ hD hb ?_ (hd j hj)
  · exact le_trans (pow_le_pow_left₀ (le_max_left _ _)
     (max_le_max le_rfl (sub_le_sub (sub_le_sub_left hy.le (L.level i)) le_rfl)) 2) (hf.agu hr hw hW hprice)
  · exact le_trans (pow_le_pow_left₀ (le_max_left _ _)
     (max_le_max le_rfl (sub_le_sub (sub_le_sub_left hy.le (L.level i)) le_rfl)) 2) (hg.agu hr hw hW hprice)
 have hl:=L.integrate h.count bound
 have hl':=nid hs₀ hc
 rw[n4X] at hl'
 apply hl'.not_ge
 refine le_trans ?_ hl
 unfold value rat S
 push_cast
 exact le_of_eq (by ring)
end
section
open a9c
inductive n4P(p:ℕ→ Prop):ℕ→ Prop
 | nil:n4P p 0
 | step {j:ℕ} (prev:n4P p j) (aMV:p j):n4P p (j+1)
theorem n4P.get{p:ℕ→ Prop}{n:ℕ}(h:n4P p n)(j:ℕ)(hj:j<n):p j:=by
 induction h with
 | nil=>omega
 | @step n _ aMV ih=>
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with he | hl
  · exact he.symm ▸ aMV
  · exact ih hl
structure Complete(r:Range) (M:ℕ) (root:ℕ→ℕ) (J:Rows):Prop where
 rank:hKk r.n S root=true
 gh2:J.z 0≤215000∧r.top<J.z (J.last+1)
 lines:n4P (fun j=> ∃o:rd9,o.checked r M (J.w j) (J.z (j+1)) root=true) (J.last+1)
def aNd(J:Rows)(U B:ℕ):Bool:=
 hJ8 (J.last+1) fun j=>decide (J.w j*(U-J.z j)≤B)
variable{M G C:ℕ}{N:Net Ω (Fin 5)}{L:aeP (value M)}
variable{E s d Q z:ℚ}{F:aeH}{ι:Type}{I:Finset ι}{w t v:ι→ℚ}
variable{r:Range}{root:ℕ→ℕ}{J:Rows}{U B:ℕ}
theorem Complete.ready(hc:Complete r M root J)(sv:baH N G C E L)
  (h:Valid r s d Q z)(src:Source N C L I w t v s d Q z F):
  J.dcu S 215000 r.top I w t:=by
 refine⟨Dual.val_le.mpr hc.gh2.1,nid (by decide:0<S) hc.gh2.2,?_⟩
 intro j hj
 obtain⟨o,ho⟩:=hc.lines.get j (Nat.lt_succ_of_le hj)
 exact rd9.bound sv h src hc.rank ho
theorem Complete.moment(hc:Complete r M root J)(sv:baH N G C E L)
  (h:Valid r s d Q z)(src:Source N C L I w t v s d Q z F)
  (hm:kBv I w t (value 215000) (value r.top))(hB:aNd J U B=true):
  (∑a∈I,w a*max 0 (value U-t a))≤a9c.budget B:=by
 have hb:0≤a9c.budget B:=by unfold a9c.budget;positivity
 apply aAv.moment (hc.ready sv h src) hm hb
 intro j hj
 have hx:J.w j*(U-J.z j)≤B:=
  of_decide_eq_true (hJ9.mp hB j (Nat.lt_succ_of_le hj))
 change value (J.w j)*max 0 (value U-value (J.z j))≤a9c.budget B
 unfold value
 rcases le_total U (J.z j) with hle|hle
 · rw[max_eq_left (sub_nonpos.mpr ((hKl (by decide:0<100000000)).mpr hle)),mul_zero]
   exact hb
 · rw[max_eq_right (sub_nonneg.mpr ((hKl (by decide:0<100000000)).mpr hle)), ←rat_sub hle]
   have hc':=(Nat.cast_le (α:=ℚ)).mpr hx
   unfold rat a9c.budget
   push_cast at hc' ⊢
   linarith only[hc']
end
end ahk.Certificate.a9e.nXA
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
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
open ahk.Dual (ps8 Active Frame ps7 avX Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}
variable{t₀:Ideal R→ℚ}
namespace uzT
variable(q:uzT N C p g w₀ Γ P τ Γ' I₀ f)
section
include q
theorem low:start≤τ:=by
 rw[q.uzX,uzV];split
 · exact uwV.le.trans uwP.le
 exact le_max_left _ _
theorem rQH(hne:P≠ ⊥)(ha:middle<τ):τ≤age N C P:=by
 have he:=q.uzX
 rw[uzV,ite_eq_right hne] at he
 rcases max_choice start (age N C P) with hm|hm
 · exact(ha.not_ge ((he.trans hm).le.trans uwV.le)).elim
 exact(he.trans hm).le
theorem uAI(he:0<E)(l:hEU):0≤uAg l E P:=by
 unfold uAg;split
 · exact le_rfl
 next hn=>exact l.hF7 he (q.regular hn)
theorem uAH(he:0<E)(l:hEU):uAf E P/2≤uAg l E P:=by
 unfold uAf uAg;split
 · norm_num
 next hn=>exact l.abu he (q.regular hn)
theorem uAG(he:0<E):0≤uz0 E P:=
 uzh (q.uAI he _) (q.uAI he _)
theorem uz9:0≤ ∑i∈I₀,uz2 τ i:=
 sum_nonneg fun i hi=>q.all.uz9 hi
theorem uAK(he:0<E):(uz1 P E τ Γ' I₀).N*aae.scale≤Γ'.card:=
 uAi (Nat.cast_nonneg _) (add_nonneg (q.uAG he) q.uz9)
theorem uAJ(he:0<E):uwb N C E (val p.gap) P (hGo P) (uz1 P E τ Γ' I₀):=by
 refine⟨⟨q.low,q.high,le_max_left _ _,sum_nonneg (fun i hi=>q.all.hFR he hi),?_,
  q.uAI he kEw,q.uAI he kEI⟩,?_,q.regular,q.a4b,?_,?_,?_,q.uAH he kEw,
  fun hn=>(hn rfl).elim,Or.inl rfl⟩
 · change 0≤uAf E P;unfold uAf;split
   · exact le_rfl
   next hn=>exact kEv.nn he (q.regular hn)
 · intro hh;simp[uz1,uAf,uAg,hh]
 · intro hh;exact ite_eq_right hh
 · intro hh;exact ite_eq_right hh
 intro hh;exact ite_eq_right hh
theorem active(ss:fAB N G C E p tab)(sd:kDB p c E)(pk:Packet g w₀ Γ h)
  (ht:ujQ c h):
  ps7 c E (uz1 P E τ Γ' I₀) (uAp I₀) (nXY I₀) (uAo f) (uzZ f τ):=by
 refine uzU.alloc (ρ:=uz1 P E τ Γ' I₀) q.all ss sd pk ht rfl ?_
 intro ha
 refine or_iff_not_imp_left.mpr fun h₀=>le_trans ?_ (q.covers ha)
 have hx:=uAj h₀
 exact(add_le_add (le_refl _) (le_add_of_nonneg_left (q.uAG ss.scale.aaS))).trans hx
end
section
include q
theorem inside(ss:fAB N G C E p tab)(sd:kDB p c E)(hne:P≠ ⊥):
  val c.s*(uz1 P E τ Γ' I₀).Q≤(uz1 P E τ Γ' I₀).H:=by
 have hs:=q.uAJ ss.scale.aaS
 have hn:=hs.basic.charge
 obtain h₀|⟨i,hi⟩:=I₀.eq_empty_or_nonempty
 · rw[show(uz1 P E τ Γ' I₀).Q=0 by simp[uz1,h₀],mul_zero]
   exact hs.basic.height
 have ha:=q.rQH hne (q.all.low i hi)
 have hu:=q.regular hne
 have hh:=kEw.inside (z:=start) (r:=τ-start) (d₀:=nX8) (M:=id) (U₀:=I₀)
  ss.weights ss.scale ss.kEH.gap.le Dual.ulZ.le (sub_nonneg.mpr q.low)
  ss.left.hE4 hu (by linarith only[ha]) q.all.antichain q.all.child q.all.d5e q.aCG
 rw[hs.height hne]
 refine le_trans (mul_le_mul_of_nonneg_right sd.frame.side hn) ?_
 rw[mul_comm Dual.V,mul_comm]
 exact(le_div_iff₀ (mul_pos ss.scale.aaS Dual.hHe)).mp hh
theorem j4m(ss:fAB N G C E p tab)(sd:kDB p c E)(pk:Packet g w₀ Γ h)
  (hne:P≠ ⊥):ps8 c (uz1 P E τ Γ' I₀):=by
 have hs:=q.uAJ ss.scale.aaS
 refine⟨hs.basic,q.inside ss sd hne,hs.front,q.uAH ss.scale.aaS kEI,?_⟩
 have hh:=(q.uAK ss.scale.aaS).trans (Nat.cast_le.mpr (card_le_card q.sub))
 obtain⟨_,_,_,_,_,_,_,_,hc,_⟩:=pk
 rw[←hc] at hh
 apply le_of_mul_le_mul_right _ aae.gj8
 exact hh.trans (by norm_num[aae.scale])
theorem host(ss:fAB N G C E p tab)(sd:kDB p c E)(pk:Packet g w₀ Γ h)
  (ht:ujQ c h)(hne:P≠ ⊥)(hg:uwZ P (uz1 P E τ Γ' I₀)):
  Host c E P (hGo P) (uz1 P E τ Γ' I₀) g w₀ Γ Γ' h
   (uAp I₀) (nXY I₀) (uAo f) (uzZ f τ):=by
 have hs:=q.uAJ ss.scale.aaS
 refine⟨q.regular hne,pk,ht,sd.frame,sd.agx,sd.high,q.ground,q.sub,q.uAK ss.scale.aaS,
  q.j4m ss sd pk hne,hs.degree hne,hs.height hne,hs.reverse hne,hg,q.active ss sd pk ht,?_⟩
 intro i h ha
 have hi:i∈I₀:=(mem_filter.mp h).1
 obtain⟨hj,hl⟩:=q.all.top h
 refine⟨i,f i,hj,ss.ak5 sd hj hl q.high ha (q.all.afs _ hi) pk ht (q.all.sub _ hi),
  dite_eq_left hj.size.le,q.aCG i hi,?_⟩
 intro r hr
 rw[hs.degree hne]
 have he:start+r≤age N C P:=(by
  have he':r≤τ-start:=hr.2.2
  linarith only[he',q.rQH hne ha])
 exact ss.uws (q.regular hne) hj hr.2.1.le he hl.1 (q.aCG i hi)
end
section
include q
theorem certify(ss:fAB N G C E p tab)(sd:kDB p c E)(pk:Packet g w₀ Γ h)
  (ht:ujQ c h)(hd:uwK p)(hc:uw0 p.G P (uz1 P E τ Γ' I₀).N)
  (hp:uzf c D₁ E g w₀ Γ h):
  ∃ρ:Entry,uwb N C E (val p.gap) P (hGo P) ρ∧Dual.Local c D₁ ρ ∧
  ρ.N=(uz1 P E τ Γ' I₀).N∧ρ.Q=(uz1 P E τ Γ' I₀).Q∧ρ.t=τ:=by
 let ρ:=uz1 P E τ Γ' I₀
 have hs:uwb N C E (val p.gap) P (hGo P) ρ:=q.uAJ ss.scale.aaS
 have h₀:c.aEk ρ:=(q.active ss sd pk ht).plain sd.frame
 by_cases he:P= ⊥
 · have hx:ρ.t=d3c:=q.uzX.trans (ite_eq_left he)
   exact⟨ρ,hs,.free hx rfl h₀,rfl,rfl,rfl⟩
 by_cases hu:ρ.N≤uv9*ρ.H
 · refine⟨ρ,hs,.small (.front rfl ?_) h₀,rfl,rfl,rfl⟩
   intro x _
   exact hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.basic.height)
 by_cases hv:ρ.N≤uv8*ρ.J
 · exact⟨ρ,hs,.small (.back rfl hv) h₀,rfl,rfl,rfl⟩
 have hr:=And.intro (le_of_not_ge hu) (le_of_not_ge hv)
 have hg:=hs.uw8 ss hd hc he hr
 have hh:=q.host ss sd pk ht he hg
 have hn:ρ.N≠0:=fun h=>hu (h.trans_le (mul_nonneg (Dual.gcn _) hs.basic.height))
 have ha:ρ.N*aae.scale+(uz0 E P + ∑i∈I₀,uz2 τ i)≤Γ'.card:=uAj hn
 have hy:aDc ρ≤uz0 E P:=uw5 hh.j4m hg.H hg.J
 obtain⟨fam,hfam,hy'⟩:=hp hh (le_trans (add_le_add le_rfl
  (hy.trans (le_add_of_nonneg_right q.uz9))) ha)
 exact⟨uxn ρ fam,hs.changed he hr hfam,hy',rfl,rfl,rfl⟩
end
end uzT
end ahk.Geo
end
namespace ahk.Dual.Data
open Certificate
def uAA:ℕ→ℕ:=entry 3 0x249249249200000000000000022492492240000000
def uAv:ℕ→ℕ:=entry 34 0x3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b6108503b56d4be178211f3003b3e3326080fa3a94a65dd5f7be9d41b59547d1d4a535b69d82666da760999d6f7526075bdd4981d6f752607c664c105f02b33bc7d1d4a535f19930417c664c10611f3003b8ceeb32ea1360fcc02ebd3c4e8baf4f13a2ebd3c4e8baf4f13a2ebd3c4e8baf4f13a2ebd3c4e8baf4f13a2ebd3c4e8baf4f13a3678312b4d9e0c4adb2277ef8e3528c940842140ed60f17072f75625576a108503b5744fd8121d13f60483e3326080f8cc9820
def uAw:ℕ→ℕ:=entry 34 0x1c42ba9e07525729a1e4ffeaf07d5a82de205d42c00858f9322226a86d12f550674c1c42ba9e07525729a1e4ffeaf07d5a82de205d42c01b49cd76c784e72db6242031446d14caa0c8137d27587b1f15ae26bf9d2369a53a8e5a00b0f06700a14749562d7ca2690965ca1cd2ee87b72080a62d3c9a1509619de9db1a526edb372080a62db1394d8d6f80aaead7c9762171865402fee5da7d9252df54138f55025853832df36ce0cb7cdb372c3d2e4c411c3ee29d602c007619a968bd5419d3089aa1b445a1a6184d1eaeecc16fd04eb053d5e330883b5daa69d98ba09e97b1449e4ecba3846abd4091fc8080d432
def uAx:ℕ→ℕ:=entry 33 0x36a080cf9b504067cda82033e6d41019f36a080cf9b504067cda82033e6d41019f43396432219cb21910ce590c88672c864433964324224c848de83451fb227be62a3e5b75ac9f5b7a67177f91d8aea5e4bf37d4599f7b6e7d81f1b73ec0f904fe0f3d827f079ec13f83cf5f23a6ed31197ffeb89de7d5a4493bf8ba249dfc5d094a1f6699afe63548ccb91b4bb962fca5dcb17e52ee58bf29772c5f94edf9bd545dcb17e52ee58bf29772c5f94bb962fca5dcb17e543396432219cb2192c93f3a751ae503e885008ed4c25287d99d79890f108932123747827b6ba3c13db4f96dd6b27cb6eb59
def uAB:ℕ→ℕ:=entry 30 0x8aa35a423989ad092ea8a4233c2ac09301914266de0b089ebbec0de37db09cd42e42850b0c0a613d2c2ad4a800938aa304f44f0d0c8773a021c818708c0677430217c106796dec266c32f0d73ddc825ff94809ec57e0281e97909431bb024e230f099fb30c28f51a009cff73c26c41190965229826a2f1f0a42364026564d3ccf2f2f80beae580acfa428485901d13708c384e0df6615e5d6e892647aa22288318f11df210378df6c22a464c0b5b40302406adf086c310029c7c4c0781643c21c8187076a0fd02ae538203f70578313dec2
def uAC:ℕ→ℕ:=entry 29 0x8fdc4804c8e44028e133e1445a5c0aeb1b085e3ac4c2b92756776d32b0a2bc87856b477c2e361b618a46300af5493905f06586e5472c22f0b6a1a8df8688aeab685dd29762d117d316b7efa8905e7784dde8021ee57d5108682c099187b04a9ac181c4514510619ff887da824444eb201e16788103b99f07733a73e7bd1467fb102d3d346d4194888f8bafdfc05dda19533b2b5fa661c9593693ed6c7f1eeb3bb69958578db1c2df2ef612464e50f000f28683df78473b1601f8a27314a3bc0071d8f58811585e26bc509
def uAD:ℕ→ℕ:=entry 29 0x8b09f404765e5824d5d1211ab1f20936e5c84d14a2c229474206f6e280c18d5b86382ce8333dda61a6e14b0b6171509eba3fc37f7056128454008c61370669411819efff0133cb260d7833604c197fc284669a163b9770a43f71051c2164268b2a4168fff90acf51088980640296681413570a60b2fe3c053aaa73368ed8405fa9660aeadfc8922507062fa66e2728a4115fc86b125c579c8917e3e78f6f360449035055821142d7748012087aa08f2bdf853a7700200870610e92fe076ca1a055e60040fe65d21ab6ec2
def uAz:ℕ→ℕ:=entry 28 0x6e82240717e9d0751b5807057e20752db307a871206defc902c485207d02190808a7808461580888fb00759af50fcbdfa09fca8806bb59206f9d3309975cd052922e07a81b80ab91ab079276607e8e8107feabd0762026075997707abd0508296ae07d249607b99e2077d21d07b3045082d5a307a3be7a35d620025ff79089e15e0e6ac590f7ecdd0f8de7411746981d2c1f11b3a3f3300c6e602c485206e73f80000000072dd9306b6b30085365e05fb8a506bb59205e8f1b088c480032912b09d00b3
def uAy:ℕ→ℕ:=entry 36 0x2d8be05de2e27855352ee10d6502debc33a22ee4b49e02ff2211c42d6dd66391ce364bab306d0cfab3119ffa2a31d3413023299ee7692efa6d65843c441e64361fdbc112c9310ce82d5d1cf37350f4c38a2718b50822f7e3cf2b380c6ef4c2f3beee57304282d713083b4ece2ea61c6112e8be1a552f898dbaa3102b85852ffe5e9de2fb399f4a2efa37d252f9f8385d310e581512f70e6de8d996410341ac69f24a32e096abc41b466d1e4419ab04d443a94954483f0d1a15d316bd7d5a101aab3774534f051ce364bab2d88f89cb0000000002e02986912c83e1b7d317e28e012a0e0a94f2c9310ce829cd596c232236f48d1ead884a235a8838d4
def uAE:dQA:=
 ⟨56,fun i=>
  let f:=match uAA i with
   | 0=>Family.full
   | 1=>Family.weak
   | 2=>Family.front
   | 3=>Family.back
   | _=>Family.base
  ⟨f,uAv i,uAw i,uAx i,uAB i,uAC i,uAD i,uAz i,uAy i,true⟩⟩
theorem uAF:uAE.valid=true:=by decide+kernel
end ahk.Dual.Data
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
namespace ahk.Dual.Data
open Certificate
def uAQ:ℕ→ℕ:=entry 3 0x112491249249240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def uAL:ℕ→ℕ:=entry 34 0xb104ceaf2c4133abcb104ceaf2c4133abcb104ceaf2c4133abcce4bda723392f69c8ce4bda723392f69c8ce4bda723392f69c8ce4bda723392f69c8ce4bda723392f69c8ce4bda728b6819e46171e04718570df1461468f430851a3d0c1f87c708e7e1f1c239f721e86e7dc87a1b9f721e86e7d1b360b1f46cd82c76cd59331db3564cc7676b72add880548a75c9731a9bdee59096f7b96425bc93d0e86ece52321b9dec0a767d3314999df23d0560816e58d80ab3143602acc50d7f50a9225fd42a4897f50a922592fab6856364258058d9096016364258058826757d62099d5f58826757d461d19be5187466f944c2919d5130a467544c2919d4a35837ed28d60dfb4a35837ed277b85da49dee1769277b85da49dee1769277b85da49dee17692620fdba49883f6e90b8f023842e3c08e10b8f023842e3c08e10b8f023842e3c08e10a347a18428d1e8610a347a18428d1e8610a347a18428d1e8610a347a18428d1e8610a347a18428d1e86108d9f1f742367c7dd08d9f1f742367c7dd08d9f1f73b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e635
def uAM:ℕ→ℕ:=entry 34 0x5c6517b0af9acf8391ac8d8a846b2362a0aa1ade9d1bf4a25aecd0ec3ef9edd932a63585e66e7dd6b838dc0f53c0a64953df8d6b7a146c522078539296c5e89438e630746b089d9146acb90850f71b2914e60809415024e0535217dfe89597ec0965375abe31685c3de956345f2194d296b7c58c7c15bd15693e8252b6cead5338b18a15a50de5a96896355a5234dba114bc276364939e4b016e0d6544612c10d1d8bc85fe8647b34f8db055129866a65c059c4a9bfd4310e123e8cb50659b31db6d508c38b04e95e221e1e5dce11d6a2e5ddcdc4b977737182b5076052d5ad9c42e328bd86142dfdc4566b3b496b6b1a83f2a89aa600aa26a980a170ccd41d6ea33bb4edfa978523813fbd48e04fef4a348845026e0c8e789b83239e26e0c8e78ae43514925bccbcd69dfa90e58b5325b69dbb41f95618e3dfdd1d505e9d226a8c5d6996a9c7c8553cc2da154f30b6625b990fd6676312145376e7710170482035acad144d6b2b4512afd4820a2fd4bf128bf52fc499c2e91ea670ba47a93345f890a2b1c5a6e06abaad57411817f1a1a5c1d455f4aad0138bd287b476295838f2ccc23f3cb3308fce34200dc3203cb9c0c80f2e702f19c75989d519aa1275466a84958c39f0246a6265c89e428e61f8f05f707a5967831e9659e0edbb249d0a28674a2e05fe66c573e6307b1a0f87dc45e8766935572567304e03f91a91cdd11fe41633bfa8f21f7e2f38a52f330d309fb6a31d87a980a469b742272915a4498c1a638224db93548554347d205c610907d8ed3cb1e6b08dcc79ac2373
def uAN:ℕ→ℕ:=entry 33 0x1633af608b19d7b0470a9aacc2c675ec11633af608b19d7b04677243633fa6985699dc90d8cfe9a615a677243633fa6985699dc90d8cfe9a615a677243633fa6985699dc90d8e2e3913e70bdb5863918480cec2a03410a44b77b18fc8a8e718a32bdddbef75298603a80b6913b837ab892ed7c53ea0b0901e7bb87c705c1f5da769ce2404119db6e607745352f71e6ff97b8f37fcb7a58fa79c7bf6bc2dd3bb67e67f95c5eb3d15d2b5829e65b8c0a1eecc6050f76635f3e60157fe95576d7cf98055955d67dac7f9a3a96fea487ab1fe68ea58a8926d2c544936962a249b4a35ae30951ad7184a8ab67be55148b496a2ad9ef94a5bae94252dd74a1296eba50abe506614a050c8ba5028645d57ca0cc29a00d46a4a050c8ba4d73541d26b9aa0e8613d7464309eba32184f5d190c27ae8c8613d7464309eba322d753a253a8301008566933645aea744a159a4cd916ba9d128566933645aea744a159a4cd90acd266c9c943c70425ca79327250f1c109729e4c84b94f26474efd4f9f2e7229ced861aaa8e9dfa9f3e5ce4539db0c35551d3bf53e7cb9c8a73b6186aaa3a77ea7cf973914e76c30d55474efd4f9f2e7229ced861aaa8e9dfa9f3b6186aa9f2e7229ced861aaa8e9dfa9f3b6186aa9d8572514ec2b928a8df0b68f3b0ae4a2a37c2da3cec2b928a8df0b68f3b0ae4a2a37c2da3cec2b928a8df0b68f3b0ae4a2a37c2da3cec2b928a7615c94546f85b479d8572514ec2b928a8df0b68f3b0ae4a2a37c2da3d1be16d1e7615c945
def uAR:ℕ→ℕ:=entry 30 0x30837e4f02d22e20620c56218a0ce84643c61b3083850c0d267e11cc5d8c480948451b649fbc7a5325621b31b1c94f1193287147ccb0a22712e534ef4c29966f08e2f04c221c6e61628e1bc4eaca1b141600ac202891e11f4308020127ae12aa8bd44a1d05c10a142785f54de113a90da8531b9e0078d2d544218e001351f26c4741e0915478afc1c56efb071036301c2ac1d069e4a881a6313309d4ac1418854d917d35a1c60e10041907ead862d8cc70a85cda416a78801844ff88641bfed05a45c4047e77d61906f39c14c9c260ca73df014b3ab718e3080c64173db07a49b442b9232810ded9bc3e46f300f9576f4604b7821902dc04640b701190470cc63b15371913f8641caa4ab091a0aa02e2ecd90e4f19c03aa5d8c1903a3503e784ee13b388dc4fc3123156fe1a85ec8c40203c1a2888fbe7d28779f8ca2d91332d2bb7e45560ab91598532c78922341e8af28ca4882b3102baf885345b6111b17220506afaa191466706ecfac01d2d20b486c5c2f22f0d878920b64b2827fff4a190ed8295a9ac8aff77422c025394c396dd4310b16a0c865fa732314248cf39b323577d1440f0443b1d2d26346b551e21e051ab4891543925d03300a4c4c552ce7aad4bb5dae233f36ab8deb27993b32257cf08e6be3d47a61cfddbdca3edfc9dd169aa78474a701d229e374494d7a3131c26664c7ad6993be1a50
def uAS:ℕ→ℕ:=entry 29 0x654966d8598d2989ca15ed4eafa5d18148a88f52b1622db5779b142942d81ea1a616b43ff0a3670883723d4c19b129a0334f52fea84ff795cb3c193dbf68240a914114d9f41a07f8e0c6b0360631b59c16060a317c2f6f05be27bc66578ba311376b179a3bf0d3636f06d8176835c90ef0b83ae30c9c44a06bdf37235036bf1bf44f385d56074318dcd6193aab50ccf73e06e3c72c53a73721cdae26184e91e8cd8ac4c682ef06326ce741636738879984086552d2c343e61910a9f2a8f4d16dc6880d9821ec7e51a7cb730b122144684fb7a3470bec21412291147e2d46f833403d705561ebf8568d4d97c4694e91434a748a1a554e60ec42a0c66f65aa47c769425ea82814871030a6f3c603e919b419be4a4a709c0253bc0de89fcb2083f5d5cf1fe881b10c34b26847915e41465d0a0d5b4c8e96d828b477a925b4b0e6aee90f8d7c438ccbee2ac558d543bad92ef6d155dc248dc202a48ca3b9a4912be5194d2e68a1ce7f479d18ca30560ed0f42aca886cc6641c4c381d35d38ce9c651a7b748c63c4da841d2868a8d5f096a6b02d743738c3f8ba9169a8421ca4ec0252b7627bffbca8f499e58c376f0022bc76f85ed38a46a99cd6f8aae4e36cb71df4d0b5e02a399eec5eeb12cadb539d65aad2a30014c32806a47b8a2508e8f3a8bdd2093c02c92a3269a4
def uAT:ℕ→ℕ:=entry 29 0x615aab780b5273e3e66fd818b60c38c925aa0c2b571e06981cc2382a5d901e7598873adae3d56d6529973ef12abea68c7a67fe58926fc392c4ea98652d6423957ca111314e182a4a289d8662457a2312101926a13ac4b7040386c84c85f9a289d548123c3808bee3e7450b6caa2dc72e9078f9c3091b59a4553437e277cfd81795a9d838c15641d0d38c0e1a3ea06a0b96034d99d027623da0c4784817dccee8da2d06464478c637a6e670a8a4e782d6286c647fc6a322380305a6cb18900cfe86446fa00a69bee0d196488297acdc6762e3c322325b07a889985751370439e1c4243aaf70f9d8448c0fa728746681434247ca19115de8c7ca2586483f320e5d530091f3c305c924f8395d0fe1d63ebc1912580082d16005d1b07227f8687167210f0bdfe408870155644a53bf2a5f0171466cf10b5167f8327993315a4c5f91d1fbe47a72370527381a1377b820af5920c46f363630683641a67c838de2e2788c7ffba46f2c2e23075c695fa47e4a91d99a50fc85031c916f97289518b07abde75bbdd5312ab0f9a5fb984c94668c7cbcf51359a45881e1bfe475003b840abc951e188f594a62f8497a2d2863472d82d04c511c393090d05457c862e84c3b5882ba43c5038f5bd7487f403154bc463b22e9e6e11de2902af1b274497cfbeae0eaae970a6b129e572ea
def uAP:ℕ→ℕ:=entry 28 0xa35d620025ff7914a2ad514bbb2f15188ba28d75e202c48521838ef61b0fb07170f93219bea931c5eb9c1f58bdd220be7b252cb8926ffc1128f4b0b0000000072dd9312a7b69108ed8810e8caf06c4a570f1d4ce06bfff50fb6d130f991ba0dfff8e14104e9108d12f117db7b065b71c0de93541043be50eff3ab11ea03005f6e4305f23e005ed97e0592569058db070846a8d052922e140ebcb1463ada151280b14cdb5708dbc6f04c4955146e68f1511bac04bfef20f2215a1511b09046007b0aa6f46045b61914f37341510ba9066f2b1092b8a00e33d290d1b6430d1e8781444351150e3ea150e3ea150f93614fb479151ca6406086f307a98b609b84160c0bc7a0c57d9a150ee670d25c791095e5c10c9726120bf8813f2d221b230761cd479c22113ea2245fb92606e9611f801e122e04a196029519b660b22a0b640d9cfe2118693a0ee51cb10ecc8f151d02e1752541188fe1e1c5d52d1d6a36f1ebca4021ce36c2200eb922d05432508cb9250c8d7292a08d29497f02a2d2332a4124c2b9cf7a2d03157032912b188fe671696e671945b3b1cd9d001fd545922ad77625cd9f8276ef8e2bbc1be2ede8fc31d583232a0c8d3396a42356d80634ee3bb3aa2bcb3c041fc3d2a06f3db5b5b4059d1740626ff427b2d8
def uAO:ℕ→ℕ:=entry 36 0xd003c84541aa2ffa334d4aee1384d789c5904e21223276bad443fb1cbca572f5392e2fbe58345af245198cac915617328fc5a40b1f845ebb78dc4629a97a7766e3fdbce694d563da6bd2934a40000000002e09c64244993bd1eb4568dc9c5462055d332cb823afb4260df8d12ca8fab4f43a7bb7524368fdbeb3feee87064c3d68db345653a3cc474bc98c92b5bcc4fe3fbbde1eb44ce1b1b542200f9714822492b72a03df04229f3b13ad29e37d2b228a01def8288f5ced331611ce64271dde2b04c3a7f4f14cd769a8a4e16364b94d996b80c330f98b78259dabff34ceb246c94e14d06db258b85ff8426b291034e14be025240cea55837e86c42f23f9f365d4dddfca7d4e13013502b9df813633efdf4d2406289a053de67aad83dedbf09e4c9d6eaec4e0e8326e4e0e8326e4e10eb69a4dec2de044e288c2362a40b17b62f8a49f8b357226a2c3b63857653c1a75d2a4e0fb2a873dfe85f90457751a1f45e09fb6e4865008004c06a131a5852fb64a5af5edb9b62a2155dc62ebf0b9868065f5f9483dd01a448a7a280d557cda7995609b7318636a738103f0fbc7c0475d6f8bc41e78e33946286ea194e29336d8520b8d1f1542470d5a5a3e872085bda3367d5dd56a9ba6243ddda1628b2c7c163ac924d366b3d6eb466b8e14b46c164e2e86c3e2a6316d5cb34736d75ba1186f24ee60470d96def41eb0b15cd54247871c50c796f0055516d01e5afe1b4235f714d7fc637c2e27267ba77fa169de0fe446f4b2f3627311dccfd76849e399776c364217881b84807a8d8372f7a00e96ba8025c53588195b7d4582c43e28d8352f0c4685fc1f7bc8604b520488168c7d6
def uAU:dQA:=
 ⟨135,fun i=>
  let f:=match uAQ i with
   | 0=>Family.full
   | 1=>Family.weak
   | 2=>Family.front
   | 3=>Family.back
   | _=>Family.base
  ⟨f,uAL i,uAM i,uAN i,uAR i,uAS i,uAT i,uAP i,uAO i,false⟩⟩
theorem uAV:uAU.valid=true:=by decide+kernel
end ahk.Dual.Data
section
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
variable{v₀ b₀ x₀:ℚ}
variable{y₀:ι→ℚ→ℕ→ℚ}
/-- Use the common ratio b / a.  The local ceiling z may be different
    at each prime, provided that its height is nonnegative. -/
theorem Balance.rT7(ha:b₀<a)(hb:x₀≤b₀)(hz:0≤x₀)
  (hq:∀j<5,l≤j→j<4→y (j+1)≤b₀):
  Balance 5 a x₀ y l (rT8 (b₀/a)) (rT8 (b₀/a)):=by
 have h₀:=hz.trans hb
 have hp:=h₀.trans_lt ha
 refine⟨hb.trans_lt ha,?_,fun _ _ _ _=>le_rfl⟩
 intro j hj hl
 rcases (show j≤4 by omega).eq_or_lt with hh|hh
 · subst j
   simp[rT8]
 rw[rT8,rT8,show 4-j=4-(j+1)+1 by omega,pow_succ,mul_assoc]
 apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_nonneg h₀ hp.le) _)
 have h₁:=(min_le_right a _).trans (hq j hj hl hh)
 have h₂:=mul_le_mul_of_nonneg_right ((div_le_one hp).mpr ha.le) hz
 rw[mul_sub,div_mul_cancel₀ _ hp.ne']
 linarith only[h₁,h₂]
theorem Focus.uAY(h:Focus N π e lim Λ 5 rows)
  (hn:∀i∈U, ∀j∈U,L i≤L j→i=j)
  (hh:∀a>b₀, ∀i∈U,boa N π (fy4 e F lim) Λ (fzb 5 lim) 5
   (L i) (z i) (q i) (k i) (y₀ i a))
  (hd:∀a>b₀, ∀i∈U, ∀j<5,k i≤j→z i≤y₀ i a (j+1))
  (hy:∀a>b₀, ∀i∈U,y₀ i a 5≤a)
  (hq:∀a>b₀, ∀i∈U, ∀j<5,k i≤j→j<4→y₀ i a (j+1)≤b₀)
  (ha:∀i∈U,0≤z i∧z i≤b₀)(hb:0≤b₀)
  (ho:∀i∈U,0≤ℓ i)
  (hg:∀a>b₀, ∀i∈U,a*ℓ i≤arh a (z i) (y₀ i a) (q i) (k i) 5):
  (μ-b₀) * ∑i∈U,ℓ i≤1673/10000*max 0 (1-b₀*∑i∈U,ℓ i):=by
 apply rT9 (rows:=rows) hb (sum_nonneg ho) (le_max_left _ _)
 intro i hi h₀ v hv hw hr
 obtain⟨t,d,ht,he,hs⟩:=h.axa _ hi ((pow_nonneg hv 5).trans_lt hr)
 have hp:=hb.trans_lt h₀
 have hu:=div_nonneg hb hp.le
 have hl:=(div_le_one hp).mpr h₀.le
 have hx:=h.hE4.sum (z:=z) (q:=q) (k:=k) (low:=fun j=>y₀ j (rows.level i))
  ht hs.d3a he hn (by rw[hs.volume];exact hh _ h₀) (hd _ h₀) (hy _ h₀) (Factors.drop hu)
  (fun j hj=>Balance.rT7 h₀ (ha _ hj).2 (ha _ hj).1 (hq _ h₀ j hj))
 have ht':=sub_nonneg.mpr ((mul_le_of_le_one_right hu hw).trans hl)
 have hc:=(mul_le_mul_of_nonneg_left ((sum_le_sum (hg _ h₀)).trans hx) ht').trans
  (hs.rUa hu hl hv hw hr.le)
 rw[←mul_sum,←mul_assoc] at hc
 have heq:(1-b₀/rows.level i*v)*rows.level i=rows.level i-b₀*v:=by
  rw[sub_mul,one_mul,mul_right_comm,div_mul_cancel₀ _ hp.ne']
 rw[heq] at hc
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right 0 _) (sub_nonneg.mpr hw))
 linarith only[hc]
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
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Certificate.Data
open dZX.dZY (dZ1)
variable{g:a5j}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule a6C.L dZ1}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
section
variable{b₁ m:ℕ}
local notation "whole" => AlgHom.id Ω R
variable{U:Finset (Ideal R)}{ω:Ideal R→ℚ}
/-- A point pays for the full interval above zero.  The curve starts at
    lastAt; half its available interval suffices to pay its error term. -/
def rUT(E:ℚ)(P:Ideal R)(d:ℕ)(x:ℚ):=
 (if d=0 then 1 else 1/2:ℚ)*(rSr 2 E P d*puz d x)
theorem r5H(he:0<E)(ht:middle≤τ):0≤rUT E P d τ:=by
 have hh:=mul_nonneg (rUS (b₁:=2) (P:=P) (d:=d) he) (puA ht d).le
 unfold rUT
 split<;>exact mul_nonneg (by norm_num) hh
theorem lKt(he:0<E)(hd:d≤1)(ht:middle≤τ)(hu:τ≤uwQ)
  (ha:uwQ<a):a*rUT E P d τ ≤
   arh a (fRZ d) (aS6 τ a) (rSr 2 E P d) d 5:=by
 rw[←puy (by omega) hu ha,rUT, ←mul_assoc]
 refine mul_le_mul_of_nonneg_right ?_
  (mul_nonneg (rUS he) (puA ht _).le)
 have hx:2*hGU≤uwQ:=by
  norm_num[hGU,uwQ,start,Dual.val,Dual.unit,Certificate.rat]
 interval_cases d<;>simp[fRZ]<;>linarith
theorem fAB.common(ss:fAB N G C E p tab)(sd:kDB p c E)
  (hn:∀i∈U, ∀j∈U,i≤j→i=j)
  (hd:∀i∈U,dim i≤1)
  (hl:∀i∈U,pua N C i (dim i) (ω i))
  (hp:∀i∈U,dQI i):
  (∑i∈U,rUT E i (dim i) (ω i))≤2297/1000:=by
 have hh (i) (hi:i∈U):=r5H (E:=E) (P:=i) (d:=dim i)
  ss.scale.aaS (hl i hi).lower
 have hk:=ss.five.uAY (L:=id) (U:=U) (b₀:=uwQ) (z:=fun i=>fRZ (dim i))
  (q:=fun i=>rSr 2 E i (dim i)) (k:=dim) (y₀:=fun i=>aS6 (ω i))
  (ℓ:=fun i=>rUT E i (dim i) (ω i)) hn
  (fun a _ i hi=>(hl i hi).site ss.scale (by have:=hd i hi;omega)
   ((hl i hi).both ss.weights (by have:=hd i hi;omega) (hp i hi)) a)
  (fun _ ha i hi=>aL8 ((hd i hi).trans (by decide)) (hl i hi).lower ha)
  (fun _ _ _ _=>le_rfl)
  (fun _ _ i hi j _ _=>under (hl i hi).upper j)
  (fun i hi=>by
   refine⟨?_,puu ((hd i hi).trans (by decide))⟩
   rcases (hd i hi).eq_or_lt with h|h
   · rw[h];exact pus.le
   rw[show dim i=0 by omega];exact le_rfl)
  uAd.le hh
  (fun _ ha i hi=>lKt ss.scale.aaS (hd i hi) (hl i hi).lower (hl i hi).upper ha)
 have hu:=(mul_le_mul_of_nonneg_right (sub_le_sub sd.minimum (le_refl uwQ))
  (sum_nonneg hh)).trans hk
 rcases max_choice (0:ℚ) (1-uwQ*∑i∈U,rUT E i (dim i) (ω i)) with h|h <;>
  rw[h] at hu<;>norm_num[uwQ,start,Dual.val,Dual.unit,Certificate.rat] at hu <;>
  linarith only[hu]
def uAX:ℚ:=251140095/100000000*aae.scale
theorem rUV(ss:fAB N G C E p tab)(sd:kDB p c E)(hP:P.IsPrime):
  1≤uAX*rUT E P 0 middle:=by
 have hh:1≤rON P 0:=by simpa[rON] using r5I hP
 have hn:=rPY
 have he:=ss.scale.aaS
 have hp:0<uAX:=by norm_num[uAX,aae.scale]
 have hd:0<puz 0 middle:=puA le_rfl 0
 rw[rUT,ite_eq_left rfl,one_mul,rSr,div_mul_eq_mul_div,←mul_div_assoc,
  le_div_iff₀ (by positivity),one_mul]
 refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le sd.high _) hn.le) ?_
 apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hd.le) hp.le)
 norm_num[puz,house,Dual.A,Dual.B,Dual.E₁,Dual.V,uwQ,uAX,
  hGU,middle,start,Dual.val,Dual.unit,Certificate.rat,aae.scale]
theorem rUU(ss:fAB N G C E p tab)(sd:kDB p c E)
  (hP:dim P=1)(ht:middle≤τ):
  urP P τ≤uAX*rUT E P 1 τ:=by
 apply(r5G hP ht).trans
 have hn:=rPY
 have he:=ss.scale.aaS
 rw[rUT,ite_eq_right (by decide:¬(1:ℕ)=0),rSr,div_mul_eq_mul_div (rON P 1),
  ←mul_div_assoc,←mul_div_assoc,le_div_iff₀ (by positivity),mul_right_comm,
  ←mul_assoc uAX]
 apply mul_le_mul_of_nonneg_right _ (mul_nonneg (rYj _ _) (puA ht _).le)
 have hh:=ajc.trans (uwV.trans (uwP.trans aiN))
 apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
  (pow_le_pow_left₀ he.le sd.high _) hn.le) (div_nonneg (by norm_num) (sub_pos.mpr hh).le))
 norm_num[house,Dual.A,Dual.B,Dual.E₁,Dual.V,uwQ,uAX,
  hGU,start,Dual.val,Dual.unit,Certificate.rat,aae.scale]
end
section
open ahk.Dual (ps8 Active Frame ps7 avX Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}
variable{t₀:Ideal R→ℚ}
variable{O₀:Finset (Ideal R)}{owner:Ideal R→Ideal R}{bag:Ideal R→Finset K}
variable{Q:aeH}{u₀:Ideal R→Entry}{cost extra:ℚ}
def uAW(I:Finset (Ideal R))(t:Ideal R→ℚ):=
 ∑J∈nXY I,urP J (t J)
theorem uzU.uAZ(q:uzU N C p g w₀ Γ I₀ f t₀)
  (ss:fAB N G C E p tab)(sd:kDB p c E):
  (∑i∈I₀,uz2 (t₀ i) i)≤3/1000*aae.scale+uAW I₀ t₀:=by
 have hs:=ss.uAu (U₀:=uAp I₀) (M:=id) (t:=t₀) sd Function.injective_id.injOn
  (fun i hi=>(q.top hi).1) (fun i hi=>(q.top hi).2)
  (fun i hi=>(q.low i (mem_filter.mp hi).1).le) (fun i hi=>q.high i (mem_filter.mp hi).1)
 rw[show(∑i∈I₀,uz2 (t₀ i) i) =
  (∑i∈uAp I₀,hF4 i) + ∑i∈nXY I₀,urP i (t₀ i) by
   simp only[uAp,nXY,uz2,Finset.sum_filter,←sum_add_distrib]
   exact sum_congr rfl (by intro i _;by_cases hi:nX8 i=1<;>simp[hi])]
 exact add_le_add hs le_rfl
end
end ahk.Geo
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
namespace ahk.Geo.ahm
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
def ngn:ℕ→ℕ→ℕ
 | 2,2=>19
 | 3,2=>57
 | 3,3=>40
 | 4,3=>168
 | 4,4=>172
 | 5,3=>6515
 | 5,4=>3275
 | _,_=>0
def uDk:Prop:=
 ∀{P:Ideal R} {c:Phase} {z:Entry} {E:ℚ} {F:R} {H:Raw}
  {g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}
  {ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→avX}{cv:κ→ Curve}
  {k:ℕ},
  Host c E P true z g s t Γ h I D sh cv →
  ((c=Dual.first∧E=E₁)∨(c=Dual.second∧E=E₂)) →
  dim (ggH P)=3→ baC P F 1→ bay P F H →
  1≤bbf F→1≤bbg F→ bbf F≤11000→ bbg F≤2000 →
  k∈([1,2,3,4,6,10,16,26,44,70]:List ℕ) →
  bbf F≤500*k→ bbg F≤20*k →
  0<ngn (bbh F) (bbi F) →
  Γ.card≤ngn (bbh F) (bbi F)*k^2*10^12
end ahk.Geo.ahm
end
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→avX}{cv:κ→ Curve}
namespace ahm
section
def family(x y b:ℕ):Family:=
 if y≥2∨x≥6 then .full
 else if x=5 then .weak
 else if b≥6 then .front else .base
def n9P(E:ℚ)(x y:ℕ):=E*Plane.fee θ x y
def uDq(E:ℚ)(x y b:ℕ):=
 n9P E x y/2+E*Plane.a θ*b/(2*Dual.B)
def uDr(E:ℚ)(x y a:ℕ):=
 n9P E x y/2+E*Plane.a θ*a/(2*Dual.A)
structure uDl(row:ajz) (E:ℚ) (x y a b:ℕ) (N:ℚ):Prop where
 cls:row.family=family x y b
 G:val row.G≤n9P E x y
 H:val row.H≤uDq E x y b
 J:val row.J≤uDr E x y a
 g:val row.g*N≤n9P E x y
 h:val row.h*N≤uDq E x y b
 j:val row.j*N≤uDr E x y a
 aKV:row.z=0∨(Plane.fee θ x y/θ+1≤row.tick∧val row.z*N≤Dual.B*Plane.fee θ x y)
def uDm(D₁:dQA)(E:ℚ)(lo hi:ℕ):Prop:=
 ∀{P:Ideal R} {F:R} {H:Raw} {g:a5j} {s:K}
  {t Γ:Finset K}{h:ℕ}{N:ℚ},
  Packet g s t h→lo≤h→h≤hi→Γ⊆t→On g s P Γ →
  baC P F 1→ bay P F H→dQI P →
  1≤bbi F→(bbi F≤2→4≤bbh F) →
  1≤bbf F→1≤bbg F→ bbf F≤11000→ bbg F≤2000 →
  0≤N→N≤251→N*aae.scale≤Γ.card →
  (bbh F=4→ bbi F=1→ bbg F≤30 →
    Γ.card≤342500*(2130706433*bbg F+30100)) →
  (3≤bbi F→0<ngn (bbh F) (bbi F) →
    Γ.card≤402820*(2130706433*bbg F+30100)) →
  ∃i<D₁.size,uDl (D₁.item i) E (bbh F) (bbi F) (bbf F) (bbg F) N
def uDh:=uDm Dual.Data.uAE E₁ 980 1514
def uDj:=uDm Dual.Data.uAU E₂ 1515 5433
end
section
structure atH where
 x:ℕ
 y:ℕ
 al:ℕ
 ah:ℕ
 bl:ℕ
 bh:ℕ
 rate:ℕ
def atH.Valid(r:atH)(lo hi:ℕ):Prop:=
 ∀{P:Ideal R} {F:R} {H:Raw} {g:a5j} {s:K}
  {t Γ:Finset K}{h:ℕ}{N:ℚ},
  Packet g s t h→lo≤h→h≤hi→Γ⊆t→On g s P Γ →
  baC P F 1→ bay P F H→dQI P →
  bbh F=r.x→ bbi F=r.y →
  r.al≤bbf F→ bbf F≤r.ah→ r.bl≤bbg F→ bbg F≤r.bh →
  0≤N→N≤251→N*aae.scale≤Γ.card →
  (bbh F=4→ bbi F=1→ bbg F≤30 →
    Γ.card≤342500*(2130706433*bbg F+30100)) →
  (3≤bbi F→0<ngn (bbh F) (bbi F) →
    Γ.card≤402820*(2130706433*bbg F+30100)) →
  N≤val r.rate
structure a9d where
 size:ℕ
 row:ℕ→atH
def a9d.Valid(b:a9d)(lo hi:ℕ):Prop:= ∀i<b.size,(b.row i).Valid lo hi
end
end ahm
end ahk.Geo
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm
open ahk.Dual ahk.Certificate
variable{u v:atH}{b:a9d}{x y a k m n d i j:ℕ}
variable{E N:ℚ}{r:ajz}{C:dQA}
section
def n9O(y:ℕ):ℕ:=if y≤2 then 4 else y
structure boa(x y a k:ℕ):Prop where
 x0:n9O y≤x
 x1:x+2*y≤18
 y0:1≤y
 y1:y≤5
 a0:1≤a
 a1:a≤11000
 k0:1≤k
 k1:k≤2000
def atH.pKM(u v:atH):Bool:=
 decide ((u.y=v.y∧u.x=v.x∧u.al=v.al∧u.ah=v.ah∧v.bl=u.bh+1) ∨
  (u.bh=2000∧v.bl=1 ∧
   ((u.y=v.y∧u.x=v.x∧v.al=u.ah+1) ∨
    (u.ah=11000∧v.al=1 ∧
     ((u.y=v.y∧v.x=u.x+1) ∨
     (u.x+2*u.y=18∧v.y=u.y+1∧v.x=n9O v.y))))))
def atH.hHU(u:atH):Bool:=
 decide (u.y=1∧u.x=4∧u.al=1∧u.bl=1)
def atH.uDo(u:atH):Bool:=
 decide (u.y=5∧u.x+2*u.y=18∧u.ah=11000∧u.bh=2000)
def atH.pending(u:atH)(x y a k:ℕ):Prop:=
 u.y<y∨(u.y=y∧(u.x<x∨(u.x=x∧u.al≤a∧(u.ah<a∨u.bl≤k))))
def atH.covers(u:atH)(x y a k:ℕ):Prop:=
 x=u.x∧y=u.y∧u.al≤a∧a≤u.ah∧u.bl≤k∧k≤u.bh
theorem boa.start(p:boa x y a k)(h:u.hHU=true):u.pending x y a k:=by
 obtain⟨r,s,t,w⟩:=of_decide_eq_true h
 have hx:=p.x0
 have ha:=p.a0
 have hk:=p.k0
 have hy:=p.y0
 unfold n9O at hx
 unfold atH.pending
 split at hx<;>omega
theorem boa.stop(p:boa x y a k)(h:u.uDo=true)(he:u.pending x y a k):
  u.covers x y a k:=by
 obtain⟨r,s,t,w⟩:=of_decide_eq_true h
 have hx:=p.x1
 have ha:=p.a1
 have hk:=p.k1
 have hy:=p.y1
 unfold atH.pending at he
 unfold atH.covers
 omega
theorem boa.step(p:boa x y a k)(h:u.pKM v=true)(he:u.pending x y a k)
  (hn:¬ u.covers x y a k):v.pending x y a k:=by
 have ha:=p.a0
 have ha':=p.a1
 have hk:=p.k0
 have hk':=p.k1
 unfold atH.pending at he ⊢
 unfold atH.covers at hn
 rcases of_decide_eq_true h with h|⟨h₁,h₂,h|⟨h₃,h₄,h|⟨a₀,b₀,c₀⟩⟩⟩
 · omega
 · omega
 · omega
 have hx:=p.x1
 by_cases h':v.y=y
 · rw[h'] at c₀
   have:=p.x0
   omega
 omega
end
section
def a9d.linked(b:a9d):Bool:=
 decide (0<b.size) && (b.row 0).hHU && (b.row (b.size-1)).uDo &&
  hJ8 (b.size-1) (fun i=>(b.row i).pKM (b.row (i+1)))
theorem a9d.cover(h:b.linked=true)(p:boa x y a k):
  ∃i<b.size,(b.row i).covers x y a k:=by
 simp only[linked,Bool.and_eq_true,decide_eq_true_eq,hJ9] at h
 obtain⟨⟨⟨hn,h₀⟩,hf⟩,hs⟩:=h
 by_contra! he
 have hu:∀i<b.size,(b.row i).pending x y a k:=by
  intro i hi
  induction i with
  | zero=>exact p.start h₀
  | succ i ih=>
   exact p.step (hs i (by omega)) (ih (by omega)) (he i (by omega))
 exact he _ (by show b.size-1<b.size;omega) (p.stop hf (hu _ (by omega)))
theorem atH.covers.cls(hc:u.covers x y a k)
  (hf:family u.x u.y u.bl=family u.x u.y u.bh):
  family x y k=family u.x u.y u.bl:=by
 obtain⟨rfl,rfl,_,_,hk,hk'⟩:=hc
 unfold family at *
 by_cases h:u.y≥2∨u.x≥6
 · simp[h]
 simp only[ite_eq_right h] at *
 by_cases h₅:u.x=5
 · simp[h₅]
 simp only[ite_eq_right h₅] at *
 split_ifs at *<;>first | rfl | contradiction | omega
end
section
def pJC(fixed unitCost rate top aLs:ℕ):Bool:=
 decide (max (fixed*Dual.unit) (unitCost*rate)*aLs≤top*Dual.unit^2)
theorem pJD{f z:ℕ}(hc:pJC f z n m d=true)(hd:0<d):
  val f≤(m:ℚ)/d∧val z*val n≤(m:ℚ)/d:=by
 have hu:=Dual.slV
 have h₀:=of_decide_eq_true hc
 have h₁:=(Nat.mul_le_mul_right d (le_max_left ..)).trans h₀
 have h₂:=(Nat.mul_le_mul_right d (le_max_right ..)).trans h₀
 have ha:=Nat.cast_le (α:=ℚ) |>.mpr (Nat.le_of_mul_le_mul_right
  (show f*d*Dual.unit≤ m*Dual.unit*Dual.unit by
   rw[mul_right_comm,mul_assoc m,←sq]
   exact h₁) hu)
 have hb:=Nat.cast_le (α:=ℚ) |>.mpr h₂
 push_cast at ha hb
 unfold val rat
 constructor
 · exact(div_le_div_iff₀ (by positivity) (by positivity)).mpr ha
 rw[div_mul_div_comm]
 exact(div_le_div_iff₀ (by positivity) (by positivity)).mpr (by rw[←sq];exact hb)
def n99(x y:ℕ):=28896*x+59128*y
def pJI(x y s b:ℕ):=2*s*n99 x y+28896*147152*b
def pJA(s:ℕ):=4*88024*s
theorem n9N(x y:ℕ):Plane.fee θ x y=(n99 x y:ℚ)/88024:=by
 unfold Plane.fee θ n99
 push_cast
 ring
theorem pJF(n d x y:ℕ):
  n9P ((n:ℚ)/d) x y=(↑(n*n99 x y):ℚ)/↑(d*88024):=by
 rw[n9P,n9N,div_mul_div_comm]
 push_cast
 rfl
theorem uDt(n d x y k:ℕ):
  uDq ((n:ℚ)/d) x y k =
   (↑(n*pJI x y 277200 k):ℚ)/↑(d*pJA 277200):=by
 unfold uDq n9P Plane.fee Plane.a θ B pJI n99 pJA
 push_cast
 ring
theorem uDu(n d x y a:ℕ):
  uDr ((n:ℚ)/d) x y a =
   (↑(n*pJI x y 3612000 a):ℚ)/↑(d*pJA 3612000):=by
 unfold uDr n9P Plane.fee Plane.a θ A pJI n99 pJA
 push_cast
 ring
end
section
def uDv(r:ajz)(u:atH)(n d:ℕ):Bool:=
 decide (r.family=family u.x u.y u.bl∧family u.x u.y u.bl=family u.x u.y u.bh) &&
 pJC r.G r.g u.rate (n*n99 u.x u.y) (d*88024) &&
 pJC r.H r.h u.rate (n*pJI u.x u.y 277200 u.bl) (d*pJA 277200) &&
 pJC r.J r.j u.rate (n*pJI u.x u.y 3612000 u.al) (d*pJA 3612000) &&
 (decide (r.z=0) ||
  (decide (n99 u.x u.y+28896≤r.tick*28896) &&
   pJC 0 r.z u.rate (277200*n99 u.x u.y) (88024*88024)))
theorem uDw(h:uDv r u n d=true)(hd:0<d):
  uDl r (↑n/d) u.x u.y u.al u.bl (val u.rate) ∧
  family u.x u.y u.bl=family u.x u.y u.bh:=by
 simp only[uDv,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨⟨hc,hf⟩,hg⟩,hh⟩,hj⟩,hz⟩:=h
 have hg':=pJD hg (by positivity)
 have hh':=pJD hh (by unfold pJA;positivity)
 have hj':=pJD hj (by unfold pJA;positivity)
 rw[←pJF] at hg'
 rw[←uDt] at hh'
 rw[←uDu] at hj'
 refine⟨⟨hc,hg'.1,hh'.1,hj'.1,hg'.2,hh'.2,hj'.2,?_⟩,hf⟩
 rcases hz with hz|⟨hz,hk⟩
 · exact .inl hz
 refine .inr ⟨?_,?_⟩
 · rw[n9N]
   have h₀:=Nat.cast_le (α:=ℚ) |>.mpr hz
   norm_num[θ] at h₀ ⊢
   linarith only[h₀]
 have he:=(pJD hk (by decide)).2
 rw[n9N,B,div_mul_div_comm]
 push_cast at he
 norm_num
 exact he
end
section
def a9d.rRI(b:a9d)(C:dQA)(n d:ℕ)(idx:ℕ→ℕ):Bool:=
 b.linked && hJ8 b.size (fun i=>
  decide (idx i<C.size) && uDv (C.item (idx i)) (b.row i) n d)
/-- At degree six on both axes, the usual width argument still gives a
payment. On the wider phase this payment extends through weighted degree 22. -/
def uDn:atH:=⟨6,6,1,1,1,1,25100000000⟩
def uDs(wide:Bool):atH:=⟨if wide then 21 else 17,1,1,1,1,1,25100000000⟩
def uDi(C:dQA)(n d j e:ℕ):Bool:=
 decide (j<C.size) && uDv (C.item j) (uDs (C.item e).wide) n d && decide ((C.item j).z=0) &&
 decide (e<C.size) && uDv (C.item e) uDn n d
theorem a9d.gather{idx:ℕ→ℕ}(hc:b.rRI C n d idx=true)(hd:0<d)
  (p:boa x y a k):
  ∃i<b.size, ∃j<C.size,(b.row i).covers x y a k ∧
   uDl (C.item j) ((n:ℚ)/d) (b.row i).x (b.row i).y
    (b.row i).al (b.row i).bl (val (b.row i).rate) ∧
   (C.item j).family=family x y k:=by
 simp only[rRI,Bool.and_eq_true,hJ9] at hc
 obtain⟨hl,hu⟩:=hc
 obtain⟨i,hi,hs⟩:=a9d.cover hl p
 obtain⟨hq,hr⟩:=hu i hi
 obtain⟨hv,hf⟩:=uDw hr hd
 exact⟨i,hi,_,of_decide_eq_true hq,hs,hv,hv.cls.trans (hs.cls hf).symm⟩
end
section
variable{x' y' a' k':ℕ}{N':ℚ}
theorem uDl.bld(h:uDl r E x' y' a' k' N')(he:0≤E)
  (hp:r.family=family x y k)
  (hf:Plane.fee θ x' y'≤Plane.fee θ x y)(ha:a'≤a)(hk:k'≤k)(hn:N≤N')
  (hz:r.z=0∨Plane.fee θ x y≤Plane.fee θ x' y'∨Plane.fee θ x y/θ+1≤r.tick):uDl r E x y a k N:=by
 have hg:n9P E x' y'≤n9P E x y:=mul_le_mul_of_nonneg_left hf he
 have hq:=div_le_div_of_nonneg_right hg (by norm_num:(0:ℚ)≤2)
 have hu:=mul_nonneg he Dual.slope.ap.le
 have hh:uDq E x' y' k'≤uDq E x y k:=
  add_le_add hq (div_le_div_of_nonneg_right
   (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hu)
   (mul_pos (by norm_num) Dual.hEi).le)
 have hj:uDr E x' y' a'≤uDr E x y a:=
  add_le_add hq (div_le_div_of_nonneg_right
   (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) hu)
   (mul_pos (by norm_num) Dual.ulD).le)
 refine⟨hp,h.G.trans hg,h.H.trans hh,h.J.trans hj,
  (mul_le_mul_of_nonneg_left hn (gcn _)).trans (h.g.trans hg),
  (mul_le_mul_of_nonneg_left hn (gcn _)).trans (h.h.trans hh),
  (mul_le_mul_of_nonneg_left hn (gcn _)).trans (h.j.trans hj),?_⟩
 rcases h.aKV with hz'|⟨h₁,h₂⟩
 · exact .inl hz'
 rcases hz with hz'|hz'
 · exact .inl hz'
 have hb:Plane.fee θ x y/θ+1≤r.tick:=by
  rcases hz' with hz'|hz'
  · exact(add_le_add_left (div_le_div_of_nonneg_right hz' Dual.slope.pos.le) _).trans h₁
  exact hz'
 exact .inr ⟨hb,(mul_le_mul_of_nonneg_left hn (gcn _)).trans
  (h₂.trans (mul_le_mul_of_nonneg_left hf Dual.hEi.le))⟩
theorem uDp{e:ℕ}(h:uDi C n d j e=true)(hd:0<d)
  (he:19≤x+2*y∨6≤y)(hxy:y≤x)(hn:N≤251)(hy:1≤y)
  (ha:1≤a)(hk:1≤k):
  ∃i<C.size,uDl (C.item i) (↑n/d) x y a k N:=by
 simp only[uDi,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨hj,hr⟩,hz⟩,hi⟩,ht⟩:=h
 have hf:family x y k=Family.full:=by
  unfold family
  rw[ite_eq_left (by omega:y≥2∨x≥6)]
 by_cases he₁:x+2*y<(if (C.item e).wide then 23 else 19)
 · refine⟨e,hi,(uDw ht hd).1.bld (by positivity) ?_ ?_ ha hk ?_ (.inr (.inr ?_))⟩
   · rw[hf]
     exact(uDw ht hd).1.cls
   · change Plane.fee θ (↑(6:ℕ)) (↑(6:ℕ))≤Plane.fee θ x y
     rw[n9N,n9N]
     apply div_le_div_of_nonneg_right _ (by norm_num)
     exact_mod_cast (show n99 6 6≤n99 x y by unfold n99;omega)
   · exact hn.trans (by norm_num[uDn,val,rat,unit])
   rw[n9N]
   have ha:5*n99 x y≤(if (C.item e).wide then 37 else 30)*88024:=by
    unfold n99
    split at he₁<;>rename_i h'<;>simp[h']<;>omega
   have h₀:=Nat.cast_le (α:=ℚ) |>.mpr ha
   have hfull:(C.item e).family=Family.full:=(uDw ht hd).1.cls
   cases hb:(C.item e).wide<;>norm_num[hb,hfull,ajz.tick,θ] at h₀ ⊢ <;>
    linarith only[h₀]
 refine⟨j,hj,(uDw hr hd).1.bld (by positivity) ?_ ?_ ha hk ?_ (.inl hz)⟩
 · rw[hf]
   refine(uDw hr hd).1.cls.trans ?_
   cases hb:(C.item e).wide<;>rfl
 · rw[n9N,n9N]
   apply div_le_div_of_nonneg_right _ (by norm_num)
   apply Nat.cast_le.mpr
   unfold n99 uDs
   cases hb:(C.item e).wide<;>simp[hb] at he₁ ⊢<;>omega
 exact hn.trans (by norm_num[uDs,val,rat,unit])
end
end ahk.Geo.ahm
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
noncomputable section
namespace ahk.Geo.ahm
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW
open scoped Classical
variable{D N F Q J:R}{G:Root F}
variable{i j k m n s u A B d w:ℕ}
def nlo(x y a b d w A B j τ:ℕ):=
 gxn x y a b (d-j+(x-1)*(τ-j)) (w-2*j+(y-1)*(τ-j))
  (A+a*(τ-j)) (B+b*(τ-j))
theorem Law.nlp(p:Law F J N D G)(h:d4n Q d w A B)(hn:¬F∣Q)
  (hsmall:w/2<bb9)
  (hj:(vertical F Q).rootMultiplicity G=j)(hu:s≤u)
  (hm:s*(i+j)+u*(m-1)<n):
  ∃f:MvPolynomial (Fin 3) Ω,f≠0 ∧
   (∀l,degreeOf l f≤nlo (bbh F) (bbi F) (bbf F) (bbg F) d w A B j (vertical F Q).natDegree l) ∧
   ∀z,Regular F J D z→dZ2 (f2t u s) z (F^i*Q) n →
    f∈afE (d4o z) m:=by
 let _:Fact (Irreducible (plane F)):=⟨p.dZ7⟩
 have hv:vertical F Q≠0:=fun h=>hn (bcl p.prime p.free p.balance.positive h)
 have hd:degreeOf 2 Q≤d:=MvPolynomial.degreeOf_le_iff.mpr fun e he=>by
  have:=(h e he).1
  omega
 have hk:(vertical F Q).natDegree≤ min (w/2) d:=
  Polynomial.natDegree_map_le.trans ((bcg 2 Q).trans (le_min h.bound hd))
 obtain⟨q,hq,he,hq'⟩:=nps hv (le_refl _) hj
 have hr:=p.balance.cap h hq (by omega) (by omega)
  (show q.natDegree≤j+((vertical F Q).natDegree-j) by omega)
 have hc:=szl p.dZ7.ne_zero (mgy p.free) p.balance.ordered (kfi p.free) hr
 obtain⟨f,hf,hd,ho⟩:=hc.ab6 (szm _ p.dZ7
  (mul_ne_zero (pow_ne_zero _ p.kb8) he))
 refine⟨f,hf,hd,?_⟩
 intro z hz hl
 exact ho _ _ (szn p.dZ7.ne_zero (kfi p.free) hr
  (p.visit hz h.bound hq (by omega) (d4K (by omega))
   (hz.order p.prime.ne_zero hu hl hm _) _))
end ahk.Geo.ahm
end
noncomputable section
namespace ahk.Geo.ahm
set_option backward.isDefEq.respectTransparency false
open ahk.Dual ahk.Certificate
variable{u v:atH}{b:a9d}{x y a k m n d i j:ℕ}
variable{E N:ℚ}{r:ajz}{C:dQA}
variable{lo hi:ℕ}
theorem a9d.uDC{e:ℕ}{idx:ℕ→ℕ}(v:b.Valid lo hi)(hd:0<d)
  (hc:b.rRI C n d idx=true)(ho:uDi C n d j e=true):
  uDm C (↑n/d) lo hi:=by
 intro P F H g s t Γ h N pk hl hh hs on₀ p ig asH hy hx ha hk ha' hk' hn hN hn₀ quart tiny
 by_cases he:19≤bbh F+2*bbi F∨6≤bbi F
 · exact uDp ho hd he p.xy hN hy ha hk
 have h₀:n9O (bbi F)≤bbh F:=by
  unfold n9O
  split
  · exact hx (by assumption)
  exact p.xy
 have ht:boa (bbh F) (bbi F) (bbf F) (bbg F):=
  ⟨h₀,by omega,hy,by omega,ha,ha',hk,hk'⟩
 obtain⟨i,hi,j,hj,hu,hv,hcls⟩:=a9d.gather hc hd ht
 obtain⟨h₁,h₂,h₃,h₄,h₅,h₆⟩:=hu
 have hz:=v i hi pk hl hh hs on₀ p ig asH h₁ h₂ h₃ h₄ h₅ h₆ hn hN hn₀ quart tiny
 exact⟨j,hj,hv.bld (by positivity) hcls (by rw[h₁,h₂]) h₃ h₅ hz (Or.inr (.inl (by rw[h₁,h₂])))⟩
end ahk.Geo.ahm
end
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
section
structure baG where
 x:ℕ
 y:ℕ
 a:ℕ
 b:ℕ
 A:ℕ
 B:ℕ
def dRf(F:R)(A B:ℕ):baG:=
 ⟨bbh F,bbi F,bbf F,bbg F,A,B⟩
abbrev kbU:=Fin 5 →₀ ℕ
def allowed(q:baG)(i j:ℕ)(e:kbU):Prop:=
 e 0+e 1+e 2+q.x*i+j≤88021 ∧
 e 1+2*e 2+q.y*i+2*j≤28892 ∧
 e 3+q.a*i<q.a*q.A∧e 4+q.b*i<q.b*q.B
def bin(q:baG)(i j:ℕ):System:=
 restrictSupport Ω {e | allowed q i j e}
variable{q:baG}{e:kbU}
theorem bbc:Q∈bin q i j↔ ∀e∈Q.support,allowed q i j e:=by
 rw[bin,mem_restrictSupport_iff]
 exact⟨fun h e he=>h he,fun h _ he=>h _ he⟩
instance kb5 (q:baG) (i j:ℕ):Module.Finite Ω (bin q i j):=by
 have:=(fyC slots Ω 88021 28892 ![q.a*q.A,q.b*q.B]).2
 apply Submodule.finiteDimensional_of_le (S₂:=ba8 slots Ω 88021 28892 ![q.a*q.A,q.b*q.B])
 intro Q hQ
 rw[ba8,mem_restrictSupport_iff]
 intro e he
 obtain⟨h₁,h₂,h₃,h₄⟩:=bbc.mp hQ _ he
 refine⟨show e 0+e 1+e 2≤88021 by omega,show e 1+2*e 2≤28892 by omega,?_⟩
 intro k;fin_cases k
 · exact(Nat.le_add_right (e 3) _).trans h₃.le
 exact(Nat.le_add_right (e 4) _).trans h₄.le
theorem bcv(hn:Q≠0):
  Q∈bin q i j↔wt (fsQ slots) Q+q.x*i+j≤88021 ∧
   wt (fsP slots) Q+q.y*i+2*j≤28892 ∧
   degreeOf 3 Q+q.a*i<q.a*q.A∧degreeOf 4 Q+q.b*i<q.b*q.B:=by
 rw[bbc]
 constructor
 · intro h
   have he:=support_nonempty.mpr hn
   obtain⟨u,hu,eu⟩:=exists_mem_eq_sup _ he (fsQ slots)
   obtain⟨v,hv,ev⟩:=exists_mem_eq_sup _ he (fsP slots)
   obtain⟨s,hs,es⟩:=exists_mem_eq_sup _ he (fun e:kbU=>e 3)
   obtain⟨t,ht,et⟩:=exists_mem_eq_sup _ he (fun e:kbU=>e 4)
   rw[wt,eu,wt,ev,degreeOf_eq_sup,es,degreeOf_eq_sup,et]
   exact⟨(h u hu).1,(h v hv).2.1,(h s hs).2.2.1,(h t ht).2.2.2⟩
 rintro ⟨hx,hy,ha,hb⟩ e he
 exact⟨le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=fsQ slots) he) _) _) hx,
  le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=fsP slots) he) _) _) hy,
  lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 3 he) _) ha,
  lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 4 he) _) hb⟩
theorem d8c(p:baC P F d):
  F*Q∈bin (dRf F A B) i j↔Q∈bin (dRf F A B) (i+1) j:=by
 by_cases h:Q=0
 · simp[h]
 rw[bcv (mul_ne_zero p.prime.ne_zero h),bcv h,wt,wt,
  bcA _ (bcs slots) p.prime.ne_zero h,
  bcA _ (bcr slots) p.prime.ne_zero h,
  degreeOf_mul_eq p.prime.ne_zero h,degreeOf_mul_eq p.prime.ne_zero h]
 simp only[dRf,bbh,bbf,bbg,wt,Nat.mul_succ]
 have hi:=p.index
 unfold wt at hi
 omega
end
section
variable{q:baG}{e:kbU}{U:System}
section
def bcq(q:baG)(i j:ℕ):System:=
 bin q i 0⊓restrictSupport Ω {e | e 2<j}
def times(Q:R)(U:System):System:=U.map (LinearMap.mulLeft Ω Q)
instance kdr (q:baG) (i j:ℕ):Module.Finite Ω (bcq q i j):=
 Submodule.finiteDimensional_of_le (show bcq q i j≤bin q i 0 from inf_le_left)
instance hO4 (Q:R) (U:System) [Module.Finite Ω U]:Module.Finite Ω (times Q U):=
 inferInstanceAs (Module.Finite Ω (U.map (LinearMap.mulLeft Ω Q)))
theorem bcx(h:Q≠0)(U:System):finrank Ω (times Q U)=finrank Ω U:=
 (Submodule.equivMapOfInjective (LinearMap.mulLeft Ω Q)
  (fun _ _ he=>mul_left_cancel₀ h he) U).finrank_eq.symm
theorem bct(hn:Q≠0)(h:Q∈bcq q i j):degreeOf 2 Q<j:=by
 rw[degreeOf_eq_sup]
 obtain⟨u,hu,eu⟩:=exists_mem_eq_sup _ (support_nonempty.mpr hn) (fun e:kbU=>e 2)
 rw[eu]
 exact(mem_restrictSupport_iff Ω).mp h.2 hu
theorem bcp(q:baG)(i j:ℕ)(U:System):
  bcq q i j⊓times (MvPolynomial.X 2^j) U= ⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨h,Q,hQ,rfl⟩
 by_cases hn:MvPolynomial.X 2^j*Q=0
 · exact hn
 have he:=bct hn h
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
  degreeOf_pow_eq _ _ _ (X_ne_zero _),degreeOf_X,ite_eq_left rfl,mul_one] at he
 omega
theorem kbW:
  allowed q i 0 (e+Finsupp.single 2 j)↔allowed q i j e:=by
 simp[allowed]
 omega
theorem keO(h:allowed q i j e)(c:Ω):monomial e c∈bin q i j:=by
 intro d hd
 have:=support_monomial_subset hd
 rwa[mem_singleton.mp this]
theorem anw(q:baG)(i j:ℕ):
  bcq q i j⊔times (MvPolynomial.X 2^j) (bin q i j)=bin q i 0:=by
 apply le_antisymm
 · refine sup_le inf_le_left ?_
   rintro _ ⟨Q,hQ,rfl⟩
   rw[LinearMap.mulLeft_apply,as_sum Q,Finset.mul_sum]
   apply Submodule.sum_mem
   intro e he
   rw[mul_comm,←monomial_add_single]
   exact keO (kbW.mpr (bbc.mp hQ e he)) _
 intro Q hQ
 rw[as_sum Q]
 apply Submodule.sum_mem
 intro e he
 have ha:=bbc.mp hQ e he
 by_cases hl:e 2<j
 · refine Submodule.mem_sup_left ⟨keO ha _,(mem_restrictSupport_iff Ω).mpr ?_⟩
   intro d hd
   rwa[mem_singleton.mp (support_monomial_subset hd)]
 apply Submodule.mem_sup_right
 let e':=e-Finsupp.single 2 j
 have hd:e'+Finsupp.single 2 j=e:=tsub_add_cancel_of_le
  (Finsupp.single_le_iff.mpr (le_of_not_gt hl))
 have h':allowed q i j e':=kbW.mp (by rwa[hd])
 refine⟨_,keO h' (Q.coeff e),?_⟩
 rw[LinearMap.mulLeft_apply,mul_comm,←monomial_add_single,hd]
end
section
def bbj(U:System)(F:R)(i:ℕ):=U.comap (LinearMap.mulLeft Ω (F^i))
theorem d4W(U:System)(F:R):bbj U F 0=U:=by
 ext x;change F^0*x∈U↔x∈U;simp
theorem kgx:
  Q∈bbj U F (i+1)↔F*Q∈bbj U F i:=by
 change F^(i+1)*Q∈U↔F^i*(F*Q)∈U
 rw[pow_succ,mul_assoc]
theorem d4V(p:baC P F d)(hu:U≤bin (dRf F A B) 0 0)(i:ℕ):
  bbj U F i≤bin (dRf F A B) i 0:=by
 induction i with
 | zero=>rwa[d4W]
 | succ i ih=>exact fun _ h=>(d8c p).mp (ih (kgx.mp h))
theorem Law.nlm(p:Law F J N D G)(h:¬F∣Q):
  (vertical F Q).rootMultiplicity G≤degreeOf 2 Q:=by
 let _:Fact (Irreducible (plane F)):=⟨p.dZ7⟩
 have hn:vertical F Q≠0:=fun he=>h (bcl p.prime p.free p.balance.positive he)
 obtain⟨q,_,_,hl⟩:=nps (v:=G) hn
  (Polynomial.natDegree_map_le.trans (bcg 2 Q)) rfl
 exact(Nat.le_add_right _ _).trans hl
theorem Law.dJm(p:Law F J N D G)(h:¬F∣Q):
  (vertical F Q).rootMultiplicity G≤(vertical F Q).natDegree:=by
 let _:Fact (Irreducible (plane F)):=⟨p.dZ7⟩
 have hn:vertical F Q≠0:=fun he=>h (bcl p.prime p.free p.balance.positive he)
 obtain⟨q,_,_,hl⟩:=nps (v:=G) hn (le_refl _) rfl
 exact(Nat.le_add_right _ _).trans hl
theorem Law.uDB(p:Law F J N D G)(V:System)
  (hj:∀Q∈bbj U F i, ¬F∣Q→j≤(vertical F Q).natDegree):
  (bcq q i j⊔times F V)⊓bbj U F i≤times F (bbj U F (i+1)):=by
 rintro Q ⟨h,hq⟩
 suffices F∣Q by
  obtain⟨Q,rfl⟩:=this
  exact⟨Q,kgx.mpr hq,rfl⟩
 by_contra hn
 obtain⟨L,hl,_,⟨Q',_,rfl⟩,he⟩:=Submodule.mem_sup.mp h
 change L+F*Q'=Q at he
 have hd:¬F∣L:=fun h=>hn (he ▸ dvd_add h (dvd_mul_right ..))
 have hv:vertical F F=0:=by
  have hr:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr dvd_rfl
  rw[bcm F p.free,hr,map_zero]
 have ht:=hj Q hq hn
 rw[←he,map_add,map_mul,hv,zero_mul,add_zero] at ht
 exact(bct (show L≠0 by rintro rfl;exact hd (dvd_zero _)) hl).not_ge (ht.trans (Polynomial.natDegree_map_le.trans (bcg 2 L)))
theorem Law.szi(p:Law F J N D G)(l:baC P F d)
  (hu:U≤bin (dRf F A B) 0 0)
  (hj:∀Q∈bbj U F i, ¬F∣Q→j≤(vertical F Q).natDegree):
  finrank Ω (bbj U F i)+finrank Ω (bin (dRf F A B) (i+1) j) ≤
   finrank Ω (bbj U F (i+1))+finrank Ω (bin (dRf F A B) i j):=by
 let q:=dRf F A B
 let V:=times (MvPolynomial.X 2^j) (bin q (i+1) j)
 let T:=bcq q i j⊔times F V
 let L:=bin q i 0
 have hi:=d4V l hu i
 have hu₀:=Submodule.finiteDimensional_of_le hi
 have hu₁:=Submodule.finiteDimensional_of_le (d4V l hu (i+1))
 have h₀:times F V≤times (MvPolynomial.X 2^j) (bin q i j):=by
  rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
  exact⟨F*Q,(d8c l).mpr hQ,mul_left_comm ..⟩
 have h₁:T⊔bbj U F i≤L:=sup_le
  ((sup_le_sup_left h₀ _).trans_eq (anw q i j)) hi
 have h₂:=Submodule.finrank_mono h₁
 have h₃:=Submodule.finrank_mono (p.uDB (q:=q) V hj)
 have h₄:=Submodule.finrank_sup_add_finrank_inf_eq T (bbj U F i)
 have h₅:=Submodule.finrank_sup_add_finrank_inf_eq (bcq q i j) (times F V)
 have h₆:=Submodule.finrank_sup_add_finrank_inf_eq (bcq q i j)
  (times (MvPolynomial.X 2^j) (bin q i j))
 have h₇:=le_antisymm ((inf_le_inf_left (bcq q i j) h₀).trans_eq
  (bcp _ _ _ _)) bot_le
 rw[h₇,finrank_bot,add_zero,bcx p.prime.ne_zero] at h₅
 have hw:(MvPolynomial.X 2:R)^j≠0:=pow_ne_zero _ (X_ne_zero _)
 rw[bcp,finrank_bot,add_zero,anw,bcx hw] at h₆
 rw[bcx p.prime.ne_zero] at h₃
 dsimp only[T,V,L,q] at *
 rw[bcx hw] at h₅
 omega
end
section
open Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
def uDy:ℚ:=13661/100000
def uDD(h:ℕ):ℚ:=(9920+h)/((134/1000)*bb9:ℚ)
def uDx:Prop:=
 ∀{g:a5j} {w:K} {t Γ:Finset K} {h d e m:ℕ}
  {f:MvPolynomial (Fin 2) Ω},
 Packet g w t h→980≤h→h≤5433→Γ⊆t →
 0< m→uDD h*d≤(1/2:ℚ)*m→f≠0→degreeOf 0 f≤e→degreeOf 1 f≤d →
 (∀z∈Γ,f∈afE ![point g w z 3,point g w z 0] m) →
 (Γ.card:ℚ)*m^2≤cost (max uDy (uDD h*d/m))*d*e+(e+(d:ℚ))*m
structure Tangent where
 μ:ℚ
 α:ℚ
 β:ℚ
 L:ℚ
 c:ℚ
 t:ℚ
 e:ℚ
structure ajh(r:Tangent) (q:baG) (h:ℕ):Prop where
 a:0<q.a
 b:0<q.b
 A:0<q.A
 B:0<q.B
 first:q.a*(q.y*q.A+28892+(2*q.y-1)*14446)<bb9
 second:q.b*q.B<bb9
 nk1:0<r.L
 nkZ:(9920+h:ℚ)≤r.L*((129/1000)*bb9) ∨
  ((9920+h:ℚ)≤r.L*((134/1000)*bb9)∧r.L≤r.α ∧
   10000001≤4000000*(r.μ*r.β-1)*(r.α+r.L))
 ebound:(47294+h:ℚ)≤r.e*(3*h)
 α:0≤r.α
 β:0<r.β
 c:0≤r.c
 t:0≤r.t
 leading:1≤r.μ*r.β
 square:r.c-2*(r.μ*r.β-1)*r.t≤(r.μ*r.L-1/(bb9:ℚ))*r.β+r.α-8001/1000
 linear:(r.μ*r.β-1)*r.t^2-2*r.c*r.t≤8001/1000*r.α-4*r.L
 base:r.c*r.t^2≤4*r.L*r.α
 ddW:89≤40*(r.μ*r.β-1)*(r.α+r.L)
 pole:r.β/bb9≤r.α+r.L
def aDf(r:Tangent)(q:baG)(i j τ:ℕ):ℚ:=
 let x:ℚ:=q.x
 let y:ℚ:=q.y
 let k:=(τ:ℚ)-j
 let d:=y*88021+(x-y)*28892-(2*x*y-y^2)*i-(2*x-y)*j+(2*x*y-y^2-x)*k
 let v:=y*q.B+28892+1-2*y*i-2*j+(2*y-1)*k
 i+(j:ℚ)+r.e*((r.L+r.α)*d+r.β*v)
def nk2:Prop:=
 ∀{g:a5j} {s:K} {t Γ:Finset K} {h n i A B d:ℕ}
  {P:Ideal R}{F Q:R}{G:Root F}{H:Raw}{r:Tangent},
  Packet g s t h→980≤h→h≤5433→Γ⊆t →
  baC P F d→ bay P F H→ Law F (dZ8 H) (d0l H) (dZ5 H) G →
  ajh r (dRf F A B) h →
  (∀z∈Γ,Regular F (dZ8 H) (dZ5 H) (point g s z)) →
  r.μ*bb9*bbg F<(Γ.card:ℚ) →
  Q∈bbj (aAM g s t h (bbf F*A) (bbg F*B) n) F i →
  ¬F∣Q→(n+1:ℚ)≤(3*h:ℚ)*aDf r (dRf F A B) i ((vertical F Q).rootMultiplicity G) ((vertical F Q).natDegree)
def nkX:Prop:=
 ∀{g:a5j} {s:K} {t Γ:Finset K} {h d:ℕ}
  {P:Ideal R}{F:R}{G:Root F}{H:Raw}{L:ℚ},
  Packet g s t h→980≤h→h≤5433→Γ⊆t →
  baC P F d→ bay P F H→ Law F (dZ8 H) (d0l H) (dZ5 H) G →
  dQI P→On g s P Γ→(∀z∈Γ, ¬Regular F (dZ8 H) (dZ5 H) (point g s z)) →
  6*bbi F*bbf F<bb9→(9920+h:ℚ)≤L*((129/1000)*bb9) →
  L*nk5 (bbh F) (bbi F)<1 →
  let m:ℚ:=nk5 (bbh F) (bbi F)
  let k:ℚ:=nk6 (bbi F) (bbf F) (bbg F)
  (Γ.card:ℚ)≤(cost (L*m)*m+1)*k+m
end
end
end ahk.Geo.ahm
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm
open baw baw.baA abk.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable{f q:MvPolynomial (Fin 2) Ω}
variable{m i j k n h d e:ℕ}{Δ Γ:Finset K}
variable{X₀:K→Fin 2→Ω}{z:K}{x:Fin 2→Ω}
variable{g:a5j}{w:K}
variable{a b u v r c:ℚ}
theorem a5q{u:ℚ}(hu:u<1):
  cost u*(1-u)^2=max (89/10*(1-u)^2) (4+4001/1000*(1-u)):=by
 have hx:=sub_pos.mpr hu
 rw[cost,max_mul_of_nonneg _ _ (sq_nonneg _)]
 congr 1
 field_simp
<;>ring
theorem nlb(hu:u<1):0<cost u:=by
 exact lt_of_lt_of_le (by norm_num:(0:ℚ)<89/10) (le_max_left _ _)
theorem mWJ(hu:0≤u)(hl:u<1):89/10≤cost u:=
 le_max_left _ _
theorem dOT(hu:u<1):
  4+4001/1000*(1-u)≤cost u*(1-u)^2:=by
 rw[a5q hu]
 exact le_max_right _ _
theorem nlG(hn:0≤u)(hu:u<1):
  cost u*(1-u)^2≤4+5*(1-u):=by
 rw[a5q hu]
 apply max_le
 · nlinarith only[mul_nonneg hn (sub_nonneg.mpr hu.le),hn]
 · linarith only[hu]
structure aB3(u c:ℚ):Prop where
 lower:0≤u
 upper:u<1
 uDz:u<c
 base:2/3≤c
 bm1:c<1
 ratio:(1-c)*cost u=2
 slope:(1-c)*(2+2*(u/(1-u)))≤c
theorem band(hu:0≤u)(hl:u<1):∃c,aB3 u c:=by
 have hp:=nlb hl
 have hq:=mWJ hu hl
 have ht:=sub_pos.mpr hl
 let c:=1-2/cost u
 have hr:(1-c)*cost u=2:=by
  unfold c
  rw[sub_sub_cancel,div_mul_cancel₀ _ hp.ne']
 have ha:2/3≤c:=by nlinarith
 have hb:c<1:=by nlinarith
 have hh:(1-c)*2≤c*(1-u):=by
  have hk:=dOT hl
  have hs:2*(1-u)^2+4*(1-u)≤cost u*(1-u)^2:=by
   nlinarith only[hk,hu,hl,mul_nonneg hu ht.le]
  apply le_of_mul_le_mul_right _ (mul_pos hp ht)
  linarith only[hs,congrArg (fun z:ℚ=>z*(1-u)) hr,
   congrArg (fun z:ℚ=>z*(1-u)^2) hr]
 refine⟨c,hu,hl,?_,ha,hb,hr,?_⟩
 · nlinarith
 apply le_of_mul_le_mul_right _ ht
 rw[mul_assoc,add_mul,mul_assoc,div_mul_cancel₀ _ ht.ne']
 linarith only[hh]
theorem aB3.pos(h₀:aB3 u c):0<c:=by linarith only[h₀.base]
theorem aB3.under(h₀:aB3 u c)(hr:1≤r)(hi:c*r<1):u*r<1:=
 (mul_lt_mul_of_pos_right h₀.uDz (by linarith:0<r)).trans hi
theorem aB3.uDA(h₀:aB3 u c)(hr:1≤r)(hi:c*r<1):
  (1-c*r)*cost (u*r)+2*r*(r-1)≤2:=by
 have hp:0<r:=by linarith
 have he:0<1-u:=sub_pos.mpr h₀.upper
 have hm:=h₀.under hr hi
 have hy:0≤r-1:=sub_nonneg.mpr hr
 have hd:0≤1-2*(r-1):=by linarith only[mul_le_mul_of_nonneg_right h₀.base hp.le,hi]
 let t:=(u/(1-u))*(r-1)
 have ht:0≤t:=mul_nonneg (div_nonneg h₀.lower he.le) hy
 have ht₁:(1-t)*(1-u)=1-u*r:=by
  unfold t
  field_simp
 <;>ring
 have hx:1-c*r≤(1-2*(r-1))*(1-c)*(1-t)^2:=by
  have hq:1-c*r≤(1-2*(r-1))*(1-c)*(1-2*t):=by
   have h':=mul_le_mul_of_nonneg_right h₀.slope hy
   have hk:=mul_nonneg (mul_nonneg (sub_nonneg.mpr h₀.bm1.le) hy) ht
   unfold t at hk ⊢
   linarith only[h',hk]
  exact hq.trans (mul_le_mul_of_nonneg_left (by nlinarith)
   (mul_nonneg hd (sub_nonneg.mpr h₀.bm1.le)))
 have hh:(1-t)^2*cost (u*r)≤cost u:=by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos he)
  rw[mul_right_comm,←mul_pow,ht₁,mul_comm,a5q hm,a5q h₀.upper]
  have hz:1-u*r≤1-u:=by linarith only[mul_nonneg h₀.lower hy]
  exact max_le_max (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hm.le) hz 2)
   (by norm_num)) (by linarith only[hz])
 have hl:=mul_le_mul_of_nonneg_right hx (nlb hm).le
 rw[mul_assoc ((1-2*(r-1))*(1-c))] at hl
 have hk:=hl.trans (mul_le_mul_of_nonneg_left hh (mul_nonneg hd (sub_nonneg.mpr h₀.bm1.le)))
 rw[mul_assoc,h₀.ratio] at hk
 nlinarith
theorem aB3.power(h₀:aB3 u c)(hb:0<b)(hk:a≤b)(hl:c*b<a)
  (hv:v*a≤u*b):
  v<1∧a*(a-c*b)*cost v+2*b*(b-a)≤2*a^2:=by
 have ha:0<a:=(mul_pos h₀.pos hb).trans hl
 have he:1≤b/a:=(one_le_div ha).mpr hk
 have hc:c*(b/a)<1:=by
  rw[←mul_div_assoc,div_lt_one ha]
  exact hl
 have hm:v≤u*(b/a):=by
  rw[←mul_div_assoc]
  exact(le_div_iff₀ ha).mpr hv
 have hh:=h₀.under he hc
 have hq:=h₀.uDA he hc
 have hv':=mul_le_mul_of_nonneg_left (cost_mono hm hh) (sub_nonneg.mpr hc.le)
 refine⟨hm.trans_lt hh,?_⟩
 have hx:=(add_le_add_left hv' _).trans hq
 field_simp at hx
 linarith only[hx]
end ahk.Geo.ahm
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}
open Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{g:a5j}{s:K}{t Γ:Finset K}{h m:ℕ}
variable{H:Raw}{r:Tangent}
section
variable{x y v:ℚ}
theorem ajh.nlg(p:ajh r q h)(hy:0≤y)(hx:0<x)
  (he:(r.μ*x-y/bb9)*x≤(89/10*y+x)*v):
  x≤(r.L+r.α)*y+r.β*v:=by
 have ha:=add_pos_of_pos_of_nonneg p.nk1 p.α
 have hd:89/10≤4*(r.μ*r.β-1)*(r.L+r.α):=by
  linarith only[p.ddW]
 have hb:89/10*x*y≤(r.μ*r.β-1)*x^2+89/10*(r.L+r.α)*y^2:=by
  apply le_of_mul_le_mul_left _ ha
  linarith only[sq_nonneg (x-2*(r.L+r.α)*y),mul_le_mul_of_nonneg_right hd (sq_nonneg x)]
 have hq:=mul_le_mul_of_nonneg_right p.pole (mul_nonneg hx.le hy)
 have he':=mul_le_mul_of_nonneg_right he p.β.le
 apply le_of_mul_le_mul_left _ (show 0<89/10*y+x by positivity)
 simp only[div_eq_mul_inv] at hq he' hb ⊢
 linarith only[hb,hq,he']
theorem ajh.nlf(p:ajh r q h)
  (hp:10000001≤4000000*(r.μ*r.β-1)*(r.α+r.L))(hy:0≤y)(hx:0<x)
  (he:(r.μ*x-y/bb9)*x≤(10000001/1000000*y+x)*v):
  x≤(r.L+r.α)*y+r.β*v:=by
 have ha:=add_pos_of_pos_of_nonneg p.nk1 p.α
 have hd:10000001/1000000≤4*(r.μ*r.β-1)*(r.L+r.α):=by
  linarith only[hp]
 have hb:10000001/1000000*x*y≤(r.μ*r.β-1)*x^2+10000001/1000000*(r.L+r.α)*y^2:=by
  apply le_of_mul_le_mul_left _ ha
  linarith only[sq_nonneg (x-2*(r.L+r.α)*y),mul_le_mul_of_nonneg_right hd (sq_nonneg x)]
 have hq:=mul_le_mul_of_nonneg_right p.pole (mul_nonneg hx.le hy)
 have he':=mul_le_mul_of_nonneg_right he p.β.le
 apply le_of_mul_le_mul_left _ (show 0<10000001/1000000*y+x by positivity)
 simp only[div_eq_mul_inv] at hq he' hb ⊢
 linarith only[hb,hq,he']
theorem ajh.cubic(p:ajh r q h)(hy:0≤y)(hx:0<x):
  0≤(r.μ*(x+r.L*y)-y/bb9)*x^2*r.β -
   ((8001/1000*x+4*r.L*y)*y+x^2)*(x-r.α*y):=by
 have ha:0≤((r.μ*r.β-1)*x+r.c*y)*(x-r.t*y)^2:=
  mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr p.leading) hx.le)
   (mul_nonneg p.c hy)) (sq_nonneg _)
 have hb:=mul_le_mul_of_nonneg_right p.square (show 0≤y*x^2 by positivity)
 have hc:=mul_le_mul_of_nonneg_right p.linear (show 0≤y^2*x by positivity)
 have hd:=mul_le_mul_of_nonneg_right p.base (show 0≤y^3 by positivity)
 simp only[div_eq_mul_inv] at hb ⊢
 linarith only[ha,hb,hc,hd]
theorem ajh.af6(p:ajh r q h)(hy:0≤y)(hx:0<x)
  (he:(r.μ*(x+r.L*y)-y/bb9)*x^2≤((8001/1000*x+4*r.L*y)*y+x^2)*v):
  x≤r.α*y+r.β*v:=by
 have hu:0<(8001/1000*x+4*r.L*y)*y+x^2:=by have:=p.nk1;positivity
 apply le_of_mul_le_mul_left _ hu
 linarith only[p.cubic hy hx,mul_le_mul_of_nonneg_right he p.β.le]
end
section
theorem nlk{u:ℚ}(hp:0< m)
  (hu:(9920+h:ℚ)≤u*((129/1000)*bb9)):
  radius h d m≤u*d/m:=by
 have h₀:0<(129/1000:ℚ)*bb9:=by unfold bb9;norm_num
 have h₁:0<(m:ℚ):=by positivity
 rw[radius,div_le_div_iff₀ (mul_pos h₀ h₁) h₁]
 linarith only[mul_le_mul_of_nonneg_right hu
  (show 0≤(d:ℚ)*m by positivity)]
theorem nk7(v:uyr):nkX:=by
 intro g s t Γ h d P F G H u pk hl hh hs p ig l ht on₀ nz ha hu hm
 obtain⟨f,hf,he,hd,hz⟩:=nld p ig ht l ha
 have hr:radius h (nk5 (bbh F) (bbi F)) 1 ≤
   u*nk5 (bbh F) (bbi F):=by
  simpa using nlk (d:=nk5 (bbh F) (bbi F)) (m:=1) (by decide) hu
 have hc:=v pk hl hh hs (by decide:0<1) (hr.trans_lt hm) hf he hd
  (fun z he=>hz _ (d0g g s z) (on₀ z he F p.mem) (on₀ z he (dZ8 H) ig.graph.law) (nz z he))
 simp only[Nat.cast_one,one_pow,mul_one] at hc
 dsimp only
 have hk:=mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (cost_mono hr hm)
   (Nat.cast_nonneg (α:=ℚ) (nk5 (bbh F) (bbi F))))
  (Nat.cast_nonneg (α:=ℚ) (nk6 (bbi F) (bbf F) (bbg F)))
 linarith only[hc,hk]
end
end ahk.Geo.ahm
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
noncomputable section
namespace ahk.Geo.ahm
open baw baw.baA baw.avW abk.Geometry MvPolynomial
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
def nk3:Prop:=
 ∀{g:a5j} {w:K} {t:Finset K} {h A B:ℕ},
 Packet g w t h→980≤h→h≤5433→0<A→ A<bb9→0<B→B<bb9 →
 ((57711357/100000000:ℚ)-162749920/(1000000*h) -
  (12814346/100000000)*(88021/A+88021/B))*(h*88021)*(A*B*15356474362984) ≤
  ∑i∈Finset.range (d20 h),(Module.finrank Ω (aAM g w t h A B i):ℚ)
end ahk.Geo.ahm
end
noncomputable section
namespace ahk.Geo.ahm
set_option backward.isDefEq.respectTransparency false
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n τ:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}
open Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{g:a5j}{s:K}{t Γ:Finset K}{h m:ℕ}
variable{H:Raw}{r:Tangent}
section
variable{M C v μ D E b l x:ℚ}
theorem syx(hM:0<M)(hx:0<x)(he:M=x+l*D):
  (4/(1-l*D/M)^2+(4001/1000)/(1-l*D/M))*x^2=(8001/1000*x+4*l*D)*M:=by
 have h:1-l*D/M=x/M:=by
  field_simp
  linarith
 rw[h]
 field_simp
 linarith only[he]
theorem aQI(hd:0≤D)(hb:1≤b)(hM:0<M)(he:E≤bb9*b*v)
  (ht:μ*bb9*b*M^2≤C*D*E+(E+D)*M)(hc:0≤C):
  (μ*M-D/bb9)*M≤(C*D+M)*v:=by
 have hp:(0:ℚ)<bb9:=by unfold bb9;norm_num
 have hp':0<(bb9:ℚ)*b:=mul_pos hp (by linarith)
 have hv:C*D*E+(E+D)*M≤C*D*(bb9*b*v)+(bb9*b*v+D*b)*M:=
  add_le_add (mul_le_mul_of_nonneg_left he (mul_nonneg hc hd))
   (mul_le_mul_of_nonneg_right (add_le_add he (le_mul_of_one_le_right hd hb)) hM.le)
 apply le_of_mul_le_mul_left _ hp'
 have hq:(bb9:ℚ)*(D/bb9)=D:=by field_simp
 calc
  _=μ*bb9*b*M^2-(bb9:ℚ)*(D/bb9)*b*M:=by ring
  _≤C*D*(bb9*b*v)+(bb9*b*v+D*b)*M-D*b*M:=by
   rw[hq]
   exact sub_le_sub (ht.trans hv) le_rfl
  _=_:=by ring
theorem khi(hM:0<M)(hx:0<x)(he:M=x+l*D)
  (ht:(μ*M-D/bb9)*M≤((4/(1-l*D/M)^2+(4001/1000)/(1-l*D/M))*D+M)*v):
  (μ*(x+l*D)-D/bb9)*x^2≤((8001/1000*x+4*l*D)*D+x^2)*v:=by
 apply le_of_mul_le_mul_right _ hM
 rw[←he]
 have hh:=syx hM hx he
 linarith only[mul_le_mul_of_nonneg_right ht (sq_nonneg x),
  congrArg (fun z:ℚ=>z*D*v) hh]
end
section
variable{f:MvPolynomial (Fin 2) Ω}{E b:ℕ}{v:ℚ}
theorem ajh.measure (p : ajh r q h) (v₀ : uyr) (v₁ : uDx)
    (pk : Packet g s t h) (hl : 980 ≤ h) (hh : h ≤ 5433) (hs : Γ ⊆ t)
    (hp : 0 < m) (hf : f ≠ 0) (he : degreeOf 0 f ≤ E) (hd : degreeOf 1 f ≤ d)
    (hc : ∀ z ∈ Γ, f ∈ afE ![point g s z 3,point g s z 0] m)
    (hb : 0 < b) (ht : r.μ*bb9*b < (Γ.card:ℚ)) (hk : (E:ℚ) ≤ bb9*b*v) :
    (m:ℚ) ≤ (r.L+r.α)*d+r.β*v := by
  have hb' : (1:ℚ) ≤ b := by exact_mod_cast hb
  have hv : 0 ≤ v := nonneg_of_mul_nonneg_right (le_trans (Nat.cast_nonneg E) hk)
    (by have h₁ : 0 < (bb9:ℚ) := by norm_num [bb9]
        positivity)
  have hm : (0:ℚ) < m := by positivity
  by_cases ha : (m:ℚ) ≤ r.L*d
  · linarith only [ha,mul_nonneg p.α (Nat.cast_nonneg (α:=ℚ) d),mul_nonneg p.β.le hv]
  have hx : 0 < (m:ℚ)-r.L*d := sub_pos.mpr (lt_of_not_ge ha)
  have hu : r.L*d/m < 1 := (div_lt_one hm).mpr (lt_of_not_ge ha)
  rcases p.nkZ with hOld | ⟨hNew,hα,hdisc⟩
  case inr =>
    by_cases hbnd : (m:ℚ) ≤ (r.L+r.α)*d
    · exact hbnd.trans (le_add_of_nonneg_right (mul_nonneg p.β.le hv))
    have hq : uDD h ≤ r.L :=
      (div_le_iff₀ (by unfold bb9; norm_num : (0:ℚ) < 134/1000*bb9)).mpr hNew
    have hd₀ : (0:ℚ) ≤ d := Nat.cast_nonneg _
    have hlim : uDD h*d ≤ 1/2 * (m:ℚ) := by
      linarith only [mul_le_mul_of_nonneg_right hq hd₀,mul_le_mul_of_nonneg_right hα hd₀,hbnd]
    have hmd : uDD h*d/m ≤ r.L*d/m :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq hd₀) hm.le
    have hz := v₁ pk hl hh hs hp hlim hf he hd hc
    have hm₁ := mul_le_mul_of_nonneg_right ht.le (sq_nonneg (m:ℚ))
    have hknee : cost uDy ≤ 10000001/1000000 := by norm_num [cost,uDy]
    have hc' : cost (max uDy (uDD h*d/m)) ≤
        max (10000001/1000000) (4/(1-r.L*d/m)^2+(4001/1000)/(1-r.L*d/m)) := by
      rcases le_total (uDD h*d/m) uDy with h₀|h₀
      · rw [max_eq_left h₀]
        exact hknee.trans (le_max_left ..)
      rw [max_eq_right h₀]
      apply (cost_mono hmd hu).trans
      exact max_le_max (by norm_num : (89/10:ℚ) ≤ 10000001/1000000) le_rfl
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hd₀) (Nat.cast_nonneg (α:=ℚ) E)
    have h₂ := (hm₁.trans hz).trans (add_le_add h₁ le_rfl)
    have hnn := (nlb ((max_lt (by norm_num [uDy]) (hmd.trans_lt hu)) :
      max uDy (uDD h*d/m) < 1)).le.trans hc'
    have h₃ := aQI hd₀ hb' hm hk h₂ hnn
    rcases le_total (4/(1-r.L*d/m)^2+(4001/1000)/(1-r.L*d/m)) (10000001/1000000:ℚ) with hflat|hcurve
    · rw [max_eq_left hflat] at h₃
      exact p.nlf hdisc hd₀ hm h₃
    rw [max_eq_right hcurve] at h₃
    have h₄ := khi hm hx (by ring) h₃
    have h₅ := p.af6 hd₀ hx h₄
    linarith only [h₅]
  have hr := nlk (d:=d) hp hOld
  have hz := v₀ pk hl hh hs hp (hr.trans_lt hu) hf he hd hc
  have h₀ := mul_le_mul_of_nonneg_right ht.le (sq_nonneg (m:ℚ))
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cost_mono hr hu) (Nat.cast_nonneg (α:=ℚ) d))
    (Nat.cast_nonneg (α:=ℚ) E)
  have h₂ := (h₀.trans hz).trans (add_le_add h₁ le_rfl)
  have h₃ := aQI (Nat.cast_nonneg d) hb' hm hk h₂ (nlb hu).le
  rcases le_total (4/(1-r.L*d/m)^2+(4001/1000)/(1-r.L*d/m)) (89/10:ℚ) with hflat|hcurve
  · rw [cost,max_eq_left hflat] at h₃
    have h₄ := p.nlg (Nat.cast_nonneg d) hm h₃
    linarith only [h₄]
  rw [cost,max_eq_right hcurve] at h₃
  have h₄ := khi hm hx (by ring) h₃
  have h₅ := p.af6 (Nat.cast_nonneg d) hx h₄
  linarith only [h₅]
end
section
theorem ajh.nlh(u:ajh r q h):
  aAM g s t h (q.a*q.A) (q.b*q.B) n≤bin q 0 0:=by
 intro Q hQ
 have hu:=nl1 _ _ _ _ _ hQ
 rw[ba8,mem_restrictSupport_iff] at hu
 apply bbc.mpr
 intro e he
 obtain⟨hd,hw,hs⟩:=hu he
 change e 0+e 1+e 2≤88021 at hd
 change e 1+2*e 2≤28892 at hw
 have ha:e 3≤q.a*q.A-1:=hs 0
 have hb:e 4≤q.b*q.B-1:=hs 1
 have hp:=Nat.mul_pos u.a u.A
 have hp':=Nat.mul_pos u.b u.B
 simp only[allowed,mul_zero,add_zero]
 omega
structure nkY(q:baG) (i j d w A B τ:ℕ):Prop where
 rank_le:j≤τ
 degree_le:τ≤w/2
 pos:0<q.y
 le:q.y≤q.x
 jd:j≤d
 jw:2*j≤w
 total:d+q.x*i=88021
 index:w+q.y*i=28892
 left:A+q.a*i<q.a*q.A
 right:B+q.b*i<q.b*q.B
variable{A₀ B₀:ℕ}
theorem Law.sizes(l:Law F J N D G)(hn:¬F∣Q)
  (hj:(vertical F Q).rootMultiplicity G=j)(hq:Q∈bin (dRf F A₀ B₀) i 0):
  ∃d w A B,nkY (dRf F A₀ B₀) i j d w A B (vertical F Q).natDegree∧d4n Q d w A B:=by
 have hn':Q≠0:=by rintro rfl;exact hn (dvd_zero _)
 let q:=dRf F A₀ B₀
 have hd:=bbc.mp hq
 obtain⟨e,he⟩:=support_nonempty.mpr hn'
 have hu:allowed q i 0 e:=hd e he
 unfold allowed at hu
 let d:=88021-q.x*i
 let w:=28892-q.y*i
 let A:=q.a*q.A-q.a*i-1
 let B:=q.b*q.B-q.b*i-1
 have hD:d4n Q d w A B:=by
  intro a ha
  have h₀:allowed q i 0 a:=hd a ha
  unfold allowed at h₀
  unfold d w A B
  omega
 have hj':j≤degreeOf 2 Q:=hj ▸ l.nlm hn
 have h₂:degreeOf 2 Q≤d:=degreeOf_le_iff.mpr fun a ha=>by
  have:=(hD a ha).1
  omega
 have h₃:degreeOf 2 Q≤w/2:=hD.bound
 refine⟨d,w,A,B,?_,hD⟩
 change nkY q i j d w A B (vertical F Q).natDegree
 have hs:j≤(vertical F Q).natDegree:=hj ▸ l.dJm hn
 have hc:(vertical F Q).natDegree≤degreeOf 2 Q:=
  Polynomial.natDegree_map_le.trans (bcg 2 Q)
 refine⟨hs,hc.trans h₃,l.balance.positive,l.balance.ordered,by omega,by omega,?_,?_,?_,?_⟩ <;>
  dsimp only[d,w,A,B]<;>omega
end
section
def nk8(q:baG)(i j τ:ℕ):ℚ:=
 (τ:ℚ)-j
def nla(q:baG)(i j τ:ℕ):ℚ:=
 let x:ℚ:=q.x
 let y:ℚ:=q.y
 y*88021+(x-y)*28892-(2*x*y-y^2)*i-(2*x-y)*j+(2*x*y-y^2-x)*nk8 q i j τ
def nk9(q:baG)(i j τ:ℕ):ℚ:=
 let y:ℚ:=q.y
 y*q.B+28892+1-2*y*i-2*j+(2*y-1)*nk8 q i j τ
def nln(q:baG)(d w A B j τ:ℕ):Fin 3→ℕ:=
 nlo q.x q.y q.a q.b d w A B j τ
theorem nkY.k(a:nkY q i j d w A B τ):
  ((τ-j:ℕ):ℚ)≤nk8 q i j τ:=by
 rw[nk8,Nat.cast_sub a.rank_le]
theorem nkY.aBo(a:nkY q i j d w A B τ)(p:ajh r q h):
  nln q d w A B j τ 1<bb9:=by
 have hw:w≤28892:=by have:=a.index;omega
 have hs:(τ-j)≤14446:=by have:=a.degree_le;omega
 have ht:A≤q.a*q.A:=by have:=a.left;omega
 have hy:1≤q.y:=a.pos
 change q.y*(A+q.a*(τ-j))+q.a*(w-2*j+(q.y-1)*(τ-j))<bb9
 refine lt_of_le_of_lt ?_ p.first
 calc
  _≤q.y*(q.a*q.A+q.a*14446)+q.a*(28892+(q.y-1)*14446):=
   Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add ht (Nat.mul_le_mul_left _ hs)))
    (Nat.mul_le_mul_left _ (Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ hs)))
  _=_:=by
   rw[show 2*q.y-1=q.y+(q.y-1) by omega]
   ring
end
section
theorem nkY.width(a:nkY q i j d w A B τ):
  (nln q d w A B j τ 0:ℚ)≤nla q i j τ:=by
 have ht:(d:ℚ)+q.x*i=88021:=by exact_mod_cast a.total
 have hw:(w:ℚ)+q.y*i=28892:=by exact_mod_cast a.index
 have hx:1≤q.x:=a.pos.trans_le a.le
 have hy:1≤q.y:=a.pos
 have h₀:0≤(q.x:ℚ)-q.y:=sub_nonneg.mpr (by exact_mod_cast a.le)
 have h₁:0≤(q.x:ℚ)-1:=sub_nonneg.mpr (by exact_mod_cast hx)
 have h₂:0≤(q.y:ℚ)-1:=sub_nonneg.mpr (by exact_mod_cast hy)
 have h₃:0≤(2:ℚ)*q.x*q.y-(q.y:ℚ)^2-q.x:=by
  linarith only[mul_nonneg h₀ h₂,mul_nonneg (Nat.cast_nonneg (α:=ℚ) q.y) h₁]
 change ((q.y*(d-j+(q.x-1)*(τ-j))+(q.x-q.y)*(w-2*j+(q.y-1)*(τ-j)):ℕ):ℚ)≤_
 dsimp only[nla]
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
  Nat.cast_sub a.jd,Nat.cast_sub hx,Nat.cast_sub a.le,Nat.cast_sub a.jw,Nat.cast_sub hy]
 have he:=mul_le_mul_of_nonneg_left a.k h₃
 linarith only[he,congrArg (fun z:ℚ=>q.y*z) ht,congrArg (fun z:ℚ=>((q.x:ℚ)-q.y)*z) hw]
theorem nkY.height(a:nkY q i j d w A B τ)(p:ajh r q h):
  (nln q d w A B j τ 2:ℚ)+1≤q.b*nk9 q i j τ:=by
 have hw:(w:ℚ)+q.y*i=28892:=by exact_mod_cast a.index
 have hB:(B:ℚ)+q.b*i≤q.b*q.B:=by exact_mod_cast a.right.le
 have hy:1≤q.y:=a.pos
 have h₁:1≤(q.b:ℚ):=by exact_mod_cast p.b
 have h₂:1≤(q.y:ℚ):=by exact_mod_cast hy
 have h₃:0≤(q.b:ℚ)*(2*q.y-1):=mul_nonneg (by positivity) (by linarith)
 change ((q.y*(B+q.b*(τ-j))+q.b*(w-2*j+(q.y-1)*(τ-j)):ℕ):ℚ)+1≤_
 dsimp only[nk9]
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
  Nat.cast_sub a.jw,Nat.cast_sub hy]
 have he:=mul_le_mul_of_nonneg_left a.k h₃
 linarith only[he,h₁,congrArg (fun z:ℚ=>q.b*z) hw,
  mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg q.y)]
theorem nkY.ae1(a:nkY q i j d w A B τ)(p:ajh r q h):
  ((nln q d w A B j τ 1+bb9*nln q d w A B j τ 2:ℕ):ℚ)≤bb9*q.b*nk9 q i j τ:=by
 have hp:0<(bb9:ℚ):=by norm_num[bb9]
 have ht:(nln q d w A B j τ 1:ℚ)≤bb9:=by exact_mod_cast (a.aBo p).le
 rw[Nat.cast_add,Nat.cast_mul]
 linarith only[ht,mul_le_mul_of_nonneg_left (a.height p) hp.le]
end
section
theorem nlc(h n i j:ℕ):
  ∃m:ℕ,n+1≤3*h*(i+j)+(47294+h)*m ∧
   (0< m→3*h*(i+j)+(47294+h)*(m-1)<n+1):=by
 have ex:∃m:ℕ,n+1≤3*h*(i+j)+(47294+h)*m:=by
  exact⟨n+1,le_trans (Nat.le_mul_of_pos_left _ (show 0<47294+h by omega))
   (Nat.le_add_left ..)⟩
 refine⟨Nat.find ex,Nat.find_spec ex,?_⟩
 intro h₀
 exact lt_of_not_ge (Nat.find_min ex (show Nat.find ex-1<Nat.find ex by omega))
theorem nkY.nlq(a:nkY q i j d w A B τ)(p:ajh r q h):
  0≤nk9 q i j τ:=by
 have hp:0<(q.b:ℚ):=by exact_mod_cast p.b
 exact nonneg_of_mul_nonneg_right (le_trans (by positivity) (a.height p)) hp
theorem nkY.finish(a:nkY q i j d w A B τ)(p:ajh r q h)
  (hc:n+1≤3*h*(i+j)+(47294+h)*m)
  (hm:0< m→(m:ℚ)≤(r.L+r.α)*nln q d w A B j τ 0+r.β*nk9 q i j τ):
  (n+1:ℚ)≤(3*h:ℚ)*aDf r q i j τ:=by
 have h₀:(n+1:ℚ)≤(3*h:ℚ)*(i+j)+(47294+h:ℚ)*m:=by exact_mod_cast hc
 have hp:=a.nlq p
 have hs:0≤r.L+r.α:=add_nonneg p.nk1.le p.α
 have h₁:(m:ℚ)≤(r.L+r.α)*nla q i j τ+r.β*nk9 q i j τ:=by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left a.width hs) le_rfl)
  rcases Nat.eq_zero_or_pos m with h|h
  · rw[h,Nat.cast_zero]
    exact add_nonneg (mul_nonneg hs (by positivity)) (mul_nonneg p.β.le hp)
  exact hm h
 have h₂:=mul_le_mul_of_nonneg_right p.ebound (Nat.cast_nonneg (α:=ℚ) m)
 have h₃:=mul_le_mul_of_nonneg_left h₁
  (show 0≤r.e*(3*h) by exact(le_trans (by positivity) p.ebound))
 change (n+1:ℚ)≤(3*h:ℚ)*(i+(j:ℚ)+r.e*((r.L+r.α)*nla q i j τ+r.β*nk9 q i j τ))
 linarith only[h₀,h₂,h₃]
end
section
theorem nlj(v:uyr)(v₁:uDx):nk2:=by
 intro g s t Γ h n i A B d P F Q G H r pk hl hh hs p _ig l u hz ht hq hn
 let j:=(vertical F Q).rootMultiplicity G
 obtain⟨d',w,A',B',c,hD⟩:=l.sizes hn (show(vertical F Q).rootMultiplicity G=j from rfl)
  (d4V p u.nlh i hq)
 obtain⟨m,hm,hstep⟩:=nlc h n i j
 apply c.finish u hm
 intro hpos
 have hw:w/2<bb9:=by have:=c.index;unfold bb9;omega
 obtain⟨f,hf,hb,hV⟩:=l.nlp hD hn hw (show(vertical F Q).rootMultiplicity G=j from rfl)
  (show 3*h≤47294+h by omega) (hstep hpos)
 have h₀:∀k,degreeOf k f≤nln (dRf F A B) d' w A' B' j (vertical F Q).natDegree k:=hb
 obtain⟨hc,he,hd⟩:=kcx hf ((h₀ 1).trans_lt (c.aBo u))
 refine u.measure v v₁ pk hl hh hs hpos hc
  (he.trans (Nat.add_le_add (h₀ 1) (Nat.mul_le_mul_left _ (h₀ 2))))
  (hd.trans (h₀ 0)) ?_ u.b ht (c.ae1 u)
 intro z he'
 apply kcz (d0g g s z)
 apply hV _ (hz z he')
 change F^i*Q∈aAM g s t h (bbf F*A) (bbg F*B) n at hq
 exact hq.2 _ ⟨z,hs he',rfl⟩
end
end ahk.Geo.ahm
end
noncomputable section
namespace baw.avW.Free
set_option backward.isDefEq.respectTransparency false
open dRo.dRq
open dZX.dZY (dZ1)
open dRo.kbB (kbK kgi)
open dRo.dTh (dVZ)
open K1 (I K p)
open a6C (L)
open dZW (dZ0 dZR)
open Module Finset
variable{h i j:ℕ}{U:Submodule L dZ1}
variable{A₀ B₀:ℕ}
def axa(A₀ B₀:ℕ)(U:Submodule L dZ1)(h i:ℕ):Submodule L dZ1:=
 fub 88021 28892 28892 (28892/2) A₀ B₀ (131071+h) (d20 h-i)⊓U
instance kdh (A₀ B₀:ℕ) (U:Submodule L dZ1) (h i:ℕ):Module.Finite L (axa A₀ B₀ U h i):=by
 unfold axa
 have hf:Module.Finite L (fub 88021 28892 28892 (28892/2) A₀
  B₀ (131071+h) (d20 h-i)):=(fus 88021 28892 28892 (28892/2) A₀
  B₀ (131071+h) (d20 h-i)).1
 exact Submodule.finiteDimensional_of_le (K:=L) (V:=dZ1)
  (S₂:=fub 88021 28892 28892 (28892/2) A₀ B₀ (131071+h) (d20 h-i)) inf_le_left
theorem kd6(hij:i≤j):axa A₀ B₀ U h j≤axa A₀ B₀ U h i:=by
 exact inf_le_inf_right _ (kcX (Nat.sub_le_sub_left hij _))
theorem acv(U:Submodule L dZ1)(h:ℕ):axa A₀ B₀ U h (d20 h)= ⊥ := by
 apply le_bot_iff.mp
 intro P hp
 apply(Submodule.mem_bot _).mpr
 have ht:=hp.1
 rw[Nat.sub_self] at ht
 exact kc2 (by omega) ht
def drop(A₀ B₀:ℕ)(U:Submodule L dZ1)(h i:ℕ):=
 finrank L (axa A₀ B₀ U h i)-finrank L (axa A₀ B₀ U h (i+1))
theorem dNL(U:Submodule L dZ1)(h n:ℕ):
  (∑i∈range n,drop A₀ B₀ U h i)+finrank L (axa A₀ B₀ U h n)=finrank L (axa A₀ B₀ U h 0):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,add_assoc,drop,Nat.sub_add_cancel,ih]
  exact Submodule.finrank_mono (kd6 (Nat.le_succ _))
theorem kdt(U:Submodule L dZ1)(h:ℕ):
  ∑i∈range (d20 h),drop A₀ B₀ U h i=finrank L (axa A₀ B₀ U h 0):=by
 have hx:=dNL (A₀:=A₀) (B₀:=B₀) U h (d20 h)
 rw[acv,finrank_bot,add_zero] at hx
 exact hx
theorem kch(hi:i<d20 h):
  ∃f:Fin (drop A₀ B₀ U h i)→dZ1,(∀a,f a∈axa A₀ B₀ U h i) ∧
   LinearIndependent dVZ (fun a (j l:ℕ)=>slice (f a) j l):=by
 let W:=d20 h-(i+1)
 let T:=Amb 88021 28892 A₀ B₀ (131071+h)
 have le:axa A₀ B₀ U h i≤T (W+1):=by
  rw[show W+1=d20 h-i by unfold W;omega]
  exact inf_le_left
 obtain⟨n,f,hn,hf,ht⟩:=kgr (E:=L) (M:=dZ1) (axa A₀ B₀ U h i) (T W)
 have li:=kdq (fun a=>le (hf a)) ht
 have eq:axa A₀ B₀ U h i⊓T W=axa A₀ B₀ U h (i+1):=by
  apply le_antisymm
  · exact fun _ h=>⟨h.2,h.1.2⟩
  · exact le_inf (kd6 (Nat.le_succ _)) inf_le_left
 rw[eq] at hn
 rw[show drop A₀ B₀ U h i=n by unfold drop;omega]
 exact⟨f,hf,li⟩
open MvPolynomial (mem_restrictSupport_iff)
open ahk.Geo (slots)
open dRo.kbB (kgj)
variable{P:dZ1}
theorem kc3(hp:P∈axa A₀ B₀ U h i):
  entry P∈ba8 slots dVZ 88021 28892 ![A₀,B₀]:=by
 have hh:=kgj (fut _ _ _ _ _ _ _ _ hp.1)
 apply(mem_restrictSupport_iff _).mpr
 intro r hr
 obtain⟨hd,_,hw,ha,hb⟩:=kb9 (d:=88021) (w:=28892) (t:=28892)
  (u:=28892/2) (a:=A₀) (b:=B₀) hh hr
 refine⟨hd,hw,?_⟩
 intro j;fin_cases j
 · exact ha
 · exact hb
end baw.avW.Free
end
noncomputable section
namespace baw.avW.Free
set_option backward.isDefEq.respectTransparency false
open dZX.dZY (dZ1)
open a6C (L a7X)
open dZW (dZ0 dZR d0b)
open dZV (dZZ)
open dRp.adI (mBD specialize mixed)
open Module Finset
open abk.Protocol abk.a5m abk.a5m.Orbit
variable{r:I→K}{g F:a5j}{t:Finset K}{B V:Polynomial K}
variable{a h:ℕ}{w:K}{U:Submodule L dZ1}
variable{A₀ B₀:ℕ}
-- Include the gain from omitting terms near the boundary of the ambient support.
def bdZ(A₀ B₀ h:ℕ):ℤ:=
 balance h 64489 178363 (131071+h) 88021 28892 28892 (28892/2) 0 0 A₀ B₀ +
  ((A₀:ℤ)+1)*(B₀+1)*(6844299300705246703-3055804369439330*h)
theorem uDI(h:ℕ)(hi:h≤5433):
  baw.dZS.fui 64489 88021 28892 4747 (131071+h-2*h) (64489*178363) 0 =
  36*(6844299300705246703-3055804369439330*(h:ℤ))+12:=by
 have hc:Fintype.card I=262144:=Fintype.card_fin _
 unfold baw.dZS.fui baw.dZS.ftv baw.dZS.fuc
 rw[hc]
 push_cast [Nat.cast_sub (show 2*h≤131071+h by omega)]
 ring
structure dZU(A₀ B₀:ℕ) (g:a5j) (w:K) (t:Finset K) (h:ℕ) (U:Submodule L dZ1):Prop where
 lo:980≤h
 hi:h≤5433
 rank:bdZ A₀ B₀ h≤(finrank L (axa A₀ B₀ U h 0):ℤ)
 adO:∀i<d20 h, ∀P∈axa A₀ B₀ U h i, ∀z∈t,
  ∀a b m:ℕ,(47294+h)*m+3*h*(a+b)≤ i →
   dZZ (specialize (mixed a b P) (z-w)) (a7X (g z)) (m+1)
theorem uDN(A₀ B₀:ℕ)(c:Chord r g t B V F a w)
  (agree:∀z∈t,178363≤(marks r (g z)).card)
  (ha₀:A₀<K1.p)(hb₀:B₀<K1.p)
  (lo:a+980≤B.natDegree)(hi:B.natDegree≤a+5433):
  ∃U,dZU A₀ B₀ g w t (B.natDegree-a) U:=by
 let h:=B.natDegree-a
 have hlo:980≤h:=by unfold h;omega
 have hhi:h≤5433:=by unfold h;omega
 obtain⟨Dpole,⟨Crt⟩,hnode,hres⟩:=mVV.fEf c (c:=h) (Nat.sub_le _ _)
 let word:I→ L:=fun i=>algebraMap K L (r i)
 refine⟨allowed Crt word,hlo,hhi,?_,?_⟩
 · have hbound:=baw.dZS.dZT.fuf (by omega:0<h)
    (by change h<2130706433;omega) Dpole Crt word 64489 178363 (131071+h)
    88021 28892 0 0 A₀ B₀ 4747
    (by decide) (by decide) (by decide) (by omega) (by omega)
   have hr:=uDI h hhi
   rw[hr] at hbound
   change bdZ A₀ B₀ h≤(finrank L (axa A₀ B₀ (allowed Crt word) h 0):ℤ)
   unfold bdZ axa allowed d20
   rw[Nat.sub_zero]
   linarith only[hbound,show 0≤((A₀:ℤ)+1)*(B₀+1) by positivity]
 intro i hi P hP z hz u v m hm
 have hdeg:(a7X (g z)).natDegree≤131071+h:=by
  rw[a7X,Polynomial.natDegree_map]
  have hh:=c.degree z hz
  unfold h
  omega
 have hit:∀j∈marks r (g z),(a7X (g z)).eval (d0b j)=word j:=by
  intro j hj
  have he:=(Finset.mem_filter.mp hj).2
  dsimp only[a7X,d0b,word]
  rw[Polynomial.eval_map_apply,he]
 obtain⟨ha,⟨hp,h₀⟩,h₁⟩:=hP
 apply mBD (τ:=47294+h) (a:=u) (b:=v) (v:=i) (r:=0) (l:=0) ha
  (by omega) (by omega) hp hdeg (marks r (g z)) (agree z hz) hit (hres z hz)
  hnode h₀ h₁ le_rfl le_rfl
 · omega
 · exact(Nat.sub_add_cancel hi.le).le
 · exact hm
open baw.baA abk.Geometry MvPolynomial
open dRo.dTh (dVZ bb9)
open ahk.Geo (kfg slots Ω)
open scoped Classical
variable{i m b:ℕ}{P:dZ1}{z:K}{d:Fin 5 →₀ ℕ}
theorem dZU.kgG(s:dZU A₀ B₀ g w t h U)(hi:i<d20 h)(hp:P∈axa A₀ B₀ U h i)
  (hz:z∈t)(ht:tailSize d=m)
  (hm:(47294+h)*f2r d+3*h*(m+a+b)≤ i)
  (hd:d∈(around (kfg g w z) (entry (mixed a b P))).support):False:=by
 have hx:i<6*bb9:=hi.trans (usC s.hi)
 have hh:6≤3*h:=by have:=s.lo;omega
 induction m generalizing a b d with
 | zero=>
  have hm':f2r d<bb9:=by
   have h₀:=Nat.mul_le_mul_right (f2r d) (by omega:6≤47294+h)
   omega
  exact kdY ht rfl hm' (s.adO i hi P hp z hz a b _ (by simpa using hm)) hd
 | succ m ih=>
  have hc:m+1<bb9:=by
   have h₀:=Nat.mul_le_mul_left (3*h) (by omega:m+1≤ m+1+a+b)
   have h₁:=Nat.mul_le_mul_right (m+1) hh
   omega
  unfold tailSize at ht
  by_cases hz₃:0<d 3
  · have hd':=kfJ hd hz₃ (by omega)
    rw[khB] at hd'
    refine ih ?_ ?_ hd'
    · simp[tailSize];omega
    · simp[f2r] at hm ⊢
      rw[show m+(a+1)=m+1+a by omega];exact hm
  · have hd':=kfJ hd (by omega:0<d 4) (by omega)
    rw[khk] at hd'
    refine ih ?_ ?_ hd'
    · simp[tailSize];omega
    · simp[f2r] at hm ⊢
      rw[show m+a+(b+1)=m+1+a+b by omega];exact hm
theorem dZU.kea(s:dZU A₀ B₀ g w t h U)(hi:i<d20 h)(hp:P∈axa A₀ B₀ U h i)
  (hz:z∈t):
  dZ2 (f2t (47294+h) (3*h)) (kfg g w z) (entry P) (i+1):=by
 intro d hd
 rw[f2C]
 by_contra! hc
 exact s.kgG (a:=0) (b:=0) hi hp hz rfl (by simpa using Nat.le_of_lt_succ hc) hd
end baw.avW.Free
end
noncomputable section
namespace baw.avW.Free
set_option backward.isDefEq.respectTransparency false
open baw.baA ahk.Geo
open dRp.dRn dRo.dRq
open dZX.dZY (dZ1)
open K1 (I K p)
open a6C (L)
open abk.a5m abk.a5m.Orbit
open Module Finset
open scoped Classical
variable{A B h i:ℕ}{U:Submodule L dZ1}
variable{g:a5j}{w:K}{t:Finset K}
def bfK(h A B:ℕ):ℤ:=
 A*(B:ℤ)*(780079934180017378*h-219987801041508516925) -
  ((A:ℤ)+B)*h*15246162770275635472367
theorem j4o(h A B:ℕ):
  bfK h (A+1) (B+1)≤bdZ A B h:=by
 have hc:Fintype.card I=262144:=Fintype.card_fin _
 unfold bfK bdZ balance
 rw[units,count,degree,aaP,rank,hc]
 push_cast
 linarith only[mul_le_mul_of_nonneg_left ajE
  (show 0≤((A:ℤ)+1+(B+1))*h by positivity)]
theorem uDJ(hh:0<h)(ha:0<A)(hb:0<B):
  ((57711357/100000000:ℚ)-162749920/(1000000*h) -
   (12814346/100000000)*(88021/A+88021/B))*(h*88021)*(A*B*15356474362984) ≤
    (bfK h A B:ℚ):=by
 unfold bfK
 push_cast
 field_simp
<;>ring_nf
<;>linarith only[show 0≤(A:ℚ)*B*h by positivity,show 0≤(A:ℚ)*B by positivity,
   show 0≤(A:ℚ)*h by positivity,show 0≤(B:ℚ)*h by positivity]
theorem dZU.grade(s:dZU (A-1) (B-1) g w t h U)(hi:i<d20 h):
  drop (A-1) (B-1) U h i≤finrank Ω (ahm.aAM g w t h A B i):=by
 obtain⟨p,hp,li⟩:=kch (A₀:=A-1) (B₀:=B-1) (U:=U) hi
 refine pt2 slots ![A-1,B-1] (f2w g w t) MonomialOrder.lex _ (entry ∘ p)
  (kc4 li) (fun j=>kc3 (hp j)) ?_
 rintro j _ ⟨z,hz,rfl⟩
 exact⟨kfg g w z,rfl,s.kea hi (hp j) hz⟩
theorem uDT:ahm.nk3:=by
 intro g w t h A B pk lo hi ha ha' hb hb'
 obtain⟨r,B₁,V,F,a,c,hc,he,_⟩:=pk
 obtain⟨U,s⟩:=uDN (A-1) (B-1) c hc (by exact(Nat.sub_le _ _).trans_lt ha')
  (by exact(Nat.sub_le _ _).trans_lt hb') (by omega) (by omega)
 rw[show B₁.natDegree-a=h by omega] at s
 have hx:=j4o h (A-1) (B-1)
 rw[Nat.sub_add_cancel ha,Nat.sub_add_cancel hb] at hx
 have he':=hx.trans s.rank
 rw[←kdt] at he'
 refine(uDJ (by omega:0<h) ha hb).trans ?_
 have he'':=Int.cast_le (R:=ℚ) |>.mpr he'
 rw[Int.cast_natCast,Nat.cast_sum] at he''
 exact he''.trans (sum_le_sum (fun i hi=>Nat.cast_le.mpr (s.grade (mem_range.mp hi))))
end baw.avW.Free
end
noncomputable section
namespace ahk.Geo.ahm
set_option backward.isDefEq.respectTransparency false
open baw baw.baA abk.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable{f q:MvPolynomial (Fin 2) Ω}
variable{m i j k n h d e:ℕ}{Δ Γ:Finset K}
variable{X₀:K→Fin 2→Ω}{z:K}{x:Fin 2→Ω}
variable{g:a5j}{w:K}
section
variable{a b u v r c:ℚ}
def ajs(c b x:ℚ):=min b x*(min b x-c*b)
theorem aB3.uDM(h₀:aB3 u c)(hb:0≤b)(r:ℚ):
  ajs c b r≤r*(r-c*b):=by
 unfold ajs
 rcases le_total r b with h|h
 · rw[min_eq_right h]
 rw[min_eq_left h]
 have hc:0≤b-c*b:=by nlinarith only[mul_le_mul_of_nonneg_right h₀.bm1.le hb]
 exact mul_le_mul h (by linarith) hc (hb.trans h)
theorem aB3.combine(h₀:aB3 u c)(hb:0≤b)(hv:0≤v)(hr:0≤r):
  ajs c b (v+r)≤ajs c b v+ajs c b r+2*v*r:=by
 have hx:min b (v+r)=min b (min b v+min b r):=by
  rcases le_total v b with a|a
  · rw[min_eq_right a]
    rcases le_total r b with h|h
    · rw[min_eq_right h]
    rw[min_eq_left h,min_eq_left (by linarith:b≤v+r),min_eq_left (by linarith:b≤v+b)]
  rw[min_eq_left a,min_eq_left (by linarith:b≤v+r),
   min_eq_left (le_add_of_nonneg_right (le_min hb hr))]
 have hm:ajs c b (v+r)=ajs c b (min b v+min b r):=by unfold ajs;rw[hx]
 rw[hm]
 refine(h₀.uDM hb _).trans ?_
 unfold ajs
 linarith only[mul_le_mul (min_le_right b v) (min_le_right b r) (le_min hb hr) hv]
theorem aB3.asH(h₀:aB3 u c)(hb:0≤b)(ha:0≤a)(hv:0≤v)
  (hl:a≤c*b):
  ajs c b (a*v)≤a^2*(v*(v-1)):=by
 refine(h₀.uDM hb _).trans ?_
 linarith only[mul_le_mul_of_nonneg_right hl (mul_nonneg ha hv)]
theorem aB3.agl(h₀:aB3 u c)(hb:0<b)(hk:a≤b)(hl:c*b<a)(n:ℕ):
  ajs c b (a*(n:ℚ))≤(if 0<n then a*(a-c*b) else 0) +
   b*(b-a)*((n:ℚ)*(n-1)):=by
 rcases Nat.eq_zero_or_pos n with rfl|hn
 · simp[ajs,min_eq_right hb.le]
 rw[ite_eq_left hn]
 rcases (show 1≤n from hn).eq_or_lt with h|h
 · rw[←h,Nat.cast_one,mul_one,ajs,min_eq_right hk]
   simp
 have ha:=(mul_pos h₀.pos hb).trans hl
 have ht:2≤(n:ℚ):=by exact_mod_cast h
 have hx:b≤a*n:=by
  linarith only[mul_le_mul_of_nonneg_right h₀.base hb.le,hl,
   mul_le_mul_of_nonneg_left ht ha.le,hb]
 rw[ajs,min_eq_left hx]
 have hh:2≤(n:ℚ)*(n-1):=by nlinarith
 have hv:0≤c*b:=(mul_pos h₀.pos hb).le
 have he:=mul_le_mul_of_nonneg_left hh (mul_nonneg hb.le (sub_nonneg.mpr hk))
 linarith only[he,mul_nonneg (sub_nonneg.mpr hk) (show 0≤b-a+c*b by linarith)]
theorem kfG(hb:0<b)(ha:0≤a)(c:ℚ)(n:ℕ):
  ajs c b (a*n)=ajs c b (min b a*n):=by
 rcases le_total a b with h|h
 · rw[min_eq_right h]
 rw[min_eq_left h]
 rcases Nat.eq_zero_or_pos n with rfl|hn
 · simp
 have hh:1≤(n:ℚ):=by exact_mod_cast hn
 have hn₁:=le_mul_of_one_le_right ha hh
 have hn₂:=le_mul_of_one_le_right hb.le hh
 unfold ajs
 rw[min_eq_left (h.trans hn₁),min_eq_left hn₂]
end
section
open MvPolynomial (mem_support_iff degreeOf_le_iff)
def ord(x:Fin 2→Ω)(f:W₂):=f2u (fun _=>1) (around x f)
theorem kgJ(hf:f≠0):f∈afE x i↔i≤ord x f:=by
 rw[aku,ord,←dZ2.f2s hf]
 unfold dZ2
 simp only[←Finsupp.degree_eq_weight_one]
 constructor
 · exact fun h a ha=>le_of_not_gt fun hh=>mem_support_iff.mp ha (h a hh)
 exact fun h a ha=>Classical.byContradiction fun hh=>ha.not_ge (h a (mem_support_iff.mpr hh))
theorem ord_pos(hf:f≠0):0<ord x f↔aeval x f=0:=by
 rw[←afF,kgJ hf]
 rfl
theorem ord_prod(hf:f≠0)(hq:q≠0)(x:Fin 2→Ω):
  ord x (f*q)= ord x f+ord x q:=by
 unfold ord
 rw[map_mul]
 exact f2v _ ((map_ne_zero_iff _ (f2o x)).mpr hf)
  ((map_ne_zero_iff _ (f2o x)).mpr hq)
theorem ord_pow(hf:f≠0)(x:Fin 2→Ω)(k:ℕ):
  ord x (f^k)=k*ord x f:=by
 induction k with
 | zero=>
  rw[pow_zero,zero_mul]
  exact Nat.eq_zero_of_not_pos fun h=>one_ne_zero
   ((map_one _).symm.trans ((ord_pos one_ne_zero).mp h))
 | succ k ih=>rw[pow_succ,ord_prod (pow_ne_zero _ hf) hf,ih,Nat.succ_mul]
def entry(f:W₂):G (Fin 2):=fun i=>degreeOf i f
theorem rectangle(f:W₂):f∈aqf Ω (entry f):=
 (MvPolynomial.mem_restrictSupport_iff Ω).mpr fun _ hv i=>degreeOf_le_iff.mp le_rfl _ hv
def length(f:W₂):ℚ:=degreeOf 0 f
def depth(f:W₂):ℚ:=degreeOf 1 f
def area(f:W₂):ℚ:=length f*depth f
theorem cross(hi:Set.InjOn X₀ (Δ:Set K))(hf:f≠0)(hh:q≠0)(hq:IsRelPrime f q):
  ∑z∈Δ,(ord (X₀ z) f:ℚ)*ord (X₀ z) q≤length f*depth q+depth f*length q:=by
 have hx:=uy6 (r:=fun z=>ord (X₀ z) f) (s:=fun z=>ord (X₀ z) q) hi hf hq (rectangle f) (rectangle q)
  (fun _ _=>(kgJ hf).mpr le_rfl)
  (fun _ _=>(kgJ hh).mpr le_rfl)
 simpa only[entry,length,depth] using hx
theorem uDK(hf:Prime f):∃i,pderiv i f≠0:=by
 by_contra! hv
 obtain⟨q,hq⟩:=unc (p:=bb9) hv
 exact not_irreducible_pow (by decide:bb9≠1) (hq.symm ▸ hf.irreducible:Irreducible (q^bb9))
theorem diagonal(hi:Set.InjOn X₀ (Δ:Set K))(hf:Prime f):
  ∑z∈Δ,(ord (X₀ z) f:ℚ)*((ord (X₀ z) f:ℚ)-1)≤2*area f:=by
 obtain⟨i,hi'⟩:=uDK hf
 have hn:¬ f∣pderiv i f:=fun h=>
  (kfc hi').not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain h hi')
 have he:pderiv i f∈aqf Ω (entry f):=by
  apply(MvPolynomial.mem_restrictSupport_iff Ω).mpr
  intro m hm j
  exact(show m j≤(m+Finsupp.single i 1:Fin 2 →₀ ℕ) j by simp).trans
   (degreeOf_le_iff.mp le_rfl _ (rqz hm))
 have hd (x:Fin 2→Ω):pderiv i f∈afE x (ord x f-1):=by
  rw[kgJ hi']
  unfold ord
  rw[←dZ2.f2s hi']
  exact((dZ2.f2s (x:=x) (w:=fun _=>1) hf.ne_zero).mpr le_rfl).partial i
 have hh:=uy6 hi hf.ne_zero (hf.irreducible.isRelPrime_iff_not_dvd.mpr hn) (rectangle f) he (r:=fun z=>ord (X₀ z) f)
  (s:=fun z=>ord (X₀ z) f-1) (fun _ _=>(kgJ hf.ne_zero).mpr le_rfl) (fun z _=>hd _)
 refine le_trans (sum_le_sum fun z hz=> ?_) (hh.trans_eq ?_)
 · exact mul_le_mul_of_nonneg_left (by
    rw[sub_le_iff_le_add]
    exact_mod_cast (show ord (X₀ z) f≤ord (X₀ z) f-1+1 by omega)) (Nat.cast_nonneg _)
 unfold area length depth entry
 ring
end
section
variable{a b u v r c:ℚ}
variable{μ:ℚ}
section
theorem kd9(f:W₂):0≤length f:=Nat.cast_nonneg _
theorem kcO(f:W₂):0≤depth f:=Nat.cast_nonneg _
theorem kbY(f:W₂):0≤area f:=mul_nonneg (kd9 f) (kcO f)
theorem length_mul(hf:f≠0)(hq:q≠0):length (f*q)=length f+length q:=by
 rw[length,MvPolynomial.degreeOf_mul_eq hf hq,Nat.cast_add];rfl
theorem kcN(hf:f≠0)(hq:q≠0):depth (f*q)=depth f+depth q:=by
 rw[depth,MvPolynomial.degreeOf_mul_eq hf hq,Nat.cast_add];rfl
theorem kfq(hf:f≠0)(k:ℕ):
  length (f^k)=k*length f∧depth (f^k)=k*depth f:=by
 induction k with
 | zero=>simp[length,depth]
 | succ k ih=>
  rw[pow_succ,length_mul (pow_ne_zero _ hf) hf,kcN (pow_ne_zero _ hf) hf,ih.1,ih.2]
  push_cast
  constructor<;>ring
def dQF(X₀:K→Fin 2→Ω)(Δ:Finset K)(μ:ℚ):=
 ∀f:W₂,Prime f→μ*depth f<1 →
  ∑z∈Δ,(if 0<ord (X₀ z) f then (1:ℚ) else 0) ≤
   cost (μ*depth f)*area f+(length f+depth f)
def score(X₀:K→Fin 2→Ω)(Δ:Finset K)(c b:ℚ)(f:W₂):=
 ∑z∈Δ,ajs c b (ord (X₀ z) f)
def aav(c b:ℚ)(f:W₂):=2*area f+(1-c)*b*(length f+depth f)
theorem uDR(h₀:aB3 u c)(hb:0≤b)(hf:IsUnit f):
  score X₀ Δ c b f≤aav c b f:=by
 have he (z:K):ord (X₀ z) f=0:=by
  apply Nat.eq_zero_of_not_pos
  rw[ord_pos hf.ne_zero]
  exact(hf.map (aeval (X₀ z))).ne_zero
 simp only[score,he,Nat.cast_zero,ajs,min_eq_right hb,zero_mul,sum_const_zero]
 exact add_nonneg (mul_nonneg (by norm_num) (kbY f)) (mul_nonneg
  (mul_nonneg (sub_nonneg.mpr h₀.bm1.le) hb) (add_nonneg (kd9 f) (kcO f)))
theorem uDQ(hi:Set.InjOn X₀ (Δ:Set K))(h₀:aB3 u c)
  (hb:0≤b)(hf:f≠0)(hq:q≠0)(hn:IsRelPrime f q)
  (h₁:score X₀ Δ c b f≤aav c b f)(h₂:score X₀ Δ c b q≤aav c b q):
  score X₀ Δ c b (f*q)≤aav c b (f*q):=by
 have hx:=cross hi hf hq hn
 have hu (z:K) (_:z∈Δ):
   ajs c b (ord (X₀ z) (f*q))≤ajs c b (ord (X₀ z) f) +
    ajs c b (ord (X₀ z) q)+2*((ord (X₀ z) f:ℚ)*ord (X₀ z) q):=by
  rw[ord_prod hf hq,Nat.cast_add,←mul_assoc]
  exact h₀.combine hb (Nat.cast_nonneg _) (Nat.cast_nonneg _)
 refine(sum_le_sum hu).trans ?_
 simp only[sum_add_distrib,←mul_sum]
 unfold score aav area at *
 rw[length_mul hf hq,kcN hf hq]
 linarith only[h₁,h₂,hx]
end
section
def dWr(c b a:ℚ)(f:W₂):=2*a^2*area f+(1-c)*b*a*(length f+depth f)
theorem uDE(h₀:aB3 u c)(hb:0<b)(ha:0≤a)(hk:a≤r)(f:W₂):
  dWr c b a f≤dWr c b r f:=by
 have:=kbY f
 have:=kd9 f
 have:=kcO f
 have:=sub_nonneg.mpr h₀.bm1.le
 unfold dWr
 gcongr
theorem uDF(hf:f≠0)(k:ℕ):
  dWr c b k f=aav c b (f^k):=by
 unfold dWr aav area
 rw[(kfq hf k).1,(kfq hf k).2]
 ring
theorem uDP(hi:Set.InjOn X₀ (Δ:Set K))(h₀:aB3 u c)
  (hb:0<b)(hc:dQF X₀ Δ μ)(hf:Prime f)
  (ha:0≤a)(hk:a≤b)(hd:μ*depth f*a≤u*b):
  (∑z∈Δ,ajs c b (a*(ord (X₀ z) f:ℚ)))≤dWr c b a f:=by
 have hL:=add_nonneg (kd9 f) (kcO f)
 have hD:=diagonal hi hf
 have hA:=kbY f
 rcases le_or_gt a (c*b) with hl|hl
 · refine(sum_le_sum (fun z (_:z∈Δ)=>h₀.asH hb.le ha
    (Nat.cast_nonneg (α:=ℚ) (ord (X₀ z) f)) hl)).trans ?_
   rw[←mul_sum]
   refine(mul_le_mul_of_nonneg_left hD (sq_nonneg a)).trans ?_
   unfold dWr
   linarith only[mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr h₀.bm1.le) hb.le) ha) hL]
 obtain⟨hu,he⟩:=h₀.power hb hk hl hd
 have hp:=hc _ hf hu
 have h₁ (z:K) (_:z∈Δ):=h₀.agl hb hk hl (ord (X₀ z) f)
 refine(sum_le_sum h₁).trans ?_
 rw[sum_add_distrib,←mul_sum]
 have hs: ∑z∈Δ,(if 0<ord (X₀ z) f then a*(a-c*b) else 0) =
   a*(a-c*b) * ∑z∈Δ,(if 0<ord (X₀ z) f then (1:ℚ) else 0):=by
  rw[mul_sum]
  simp
 rw[hs]
 refine(add_le_add (mul_le_mul_of_nonneg_left hp (mul_nonneg ha (sub_nonneg.mpr hl.le)))
  (mul_le_mul_of_nonneg_left hD (mul_nonneg hb.le (sub_nonneg.mpr hk)))).trans ?_
 unfold dWr
 linarith only[mul_le_mul_of_nonneg_right he hA,
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk ha) hL]
theorem uDO(hi:Set.InjOn X₀ (Δ:Set K))(h₀:aB3 u c)
  (hb:0<b)(hc:dQF X₀ Δ μ)(hf:Prime f)(hm:0≤μ)
  (hd:μ*depth (f^k)≤u*b):score X₀ Δ c b (f^k)≤aav c b (f^k):=by
 rw[←uDF hf.ne_zero]
 let a:=min b (k:ℚ)
 have ha:0≤a:=le_min hb.le (Nat.cast_nonneg _)
 have hk:a≤k:=min_le_right _ _
 rw[(kfq hf.ne_zero k).2,←mul_assoc,mul_right_comm] at hd
 have he:=(mul_le_mul_of_nonneg_left hk (mul_nonneg hm (kcO f))).trans hd
 refine le_trans ?_ (uDE h₀ hb ha hk f)
 refine le_trans (le_of_eq ?_) (uDP hi h₀ hb hc hf ha (min_le_left _ _) he)
 apply sum_congr rfl
 intro z _
 rw[ord_pow hf.ne_zero,Nat.cast_mul]
 exact kfG hb (Nat.cast_nonneg _) _ _
end
section
theorem kfR(hi:Set.InjOn X₀ (Δ:Set K))(h₀:aB3 u c)
  (hb:0<b)(hc:dQF X₀ Δ μ)(hm:0≤μ)
  (hf:f≠0)(hd:μ*depth f≤u*b):score X₀ Δ c b f≤aav c b f:=by
 induction f using UniqueFactorizationMonoid.induction_on_coprime with
 | h0=>exact(hf rfl).elim
 | h1 hx=>exact uDR h₀ hb.le hx
 | hpr i hp=>exact uDO hi h₀ hb hc hp hm hd
 | @hcp x y hq hx hy=>
  have h₁:=left_ne_zero_of_mul hf
  have h₂:=right_ne_zero_of_mul hf
  rw[kcN h₁ h₂,mul_add] at hd
  exact uDQ hi h₀ hb.le h₁ h₂ hq
   (hx h₁ (le_trans (le_add_of_nonneg_right (mul_nonneg hm (kcO y))) hd))
   (hy h₂ (le_trans (le_add_of_nonneg_left (mul_nonneg hm (kcO x))) hd))
theorem kfK(hi:Set.InjOn X₀ (Δ:Set K))(hc:dQF X₀ Δ μ)
  (hm:0≤μ)(hp:0< m)(hl:u<1)(hu:μ*d≤u*m)
  (hf:f≠0)(ha:degreeOf 0 f≤e)(hd:degreeOf 1 f≤d)
  (hq:∀z∈Δ,f∈afE (X₀ z) m):
  (Δ.card:ℚ)*m^2≤cost u*d*e+(e+(d:ℚ))*m:=by
 have hb:(0:ℚ)< m:=by exact_mod_cast hp
 obtain⟨c,h₀⟩:=band (nonneg_of_mul_nonneg_left
  ((mul_nonneg hm (Nat.cast_nonneg _)).trans hu) hb) hl
 have hh:length f≤(e:ℚ):=Nat.cast_le.mpr ha
 have hv:depth f≤(d:ℚ):=Nat.cast_le.mpr hd
 have hz:=kfR hi h₀ hb hc hm hf ((mul_le_mul_of_nonneg_left hv hm).trans hu)
 have he:score X₀ Δ c m f=Δ.card*((1-c)*(m:ℚ)^2):=by
  unfold score
  rw[←nsmul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro z hz
  simp only[ajs,min_eq_left (Nat.cast_le (α:=ℚ) |>.mpr ((kgJ hf).mp (hq z hz)))]
  ring
 rw[he] at hz
 have hr:area f≤(d:ℚ)*e:=by
  rw[mul_comm];exact mul_le_mul hh hv (kcO f) (Nat.cast_nonneg _)
 apply le_of_mul_le_mul_left _ (sub_pos.mpr h₀.bm1)
 unfold aav at hz
 linarith only[hz,hr,congrArg (fun t=>t*(d:ℚ)*e) h₀.ratio,
  mul_le_mul_of_nonneg_left (add_le_add hh hv) (mul_nonneg (sub_nonneg.mpr h₀.bm1.le) hb.le)]
end
section
open bd8.dTh (ge9 dTi myM)
def weight(h:ℕ):ℚ:=(9920+h)/((129/1000)*bb9:ℚ)
theorem aiG(h:ℕ):0≤weight h:=by unfold weight;positivity
theorem sd8(h d m:ℕ):radius h d m=weight h*d/m:=by
 rw[radius,weight,div_mul_eq_mul_div,div_div_eq_mul_div]
 ring
theorem uDL(lo:980≤h)(hi:h≤5433)(d:ℕ):
  dTi 178363 (131071+h) (d,0,0,0)≤ max 18720360 ((9920+h)*d):=by
 simpa using bd8.dTh.dTk (s:=(d,0,0,0)) (Nat.zero_le d) lo hi
theorem uDW(hl:weight h*d<1):
  1000*((9920+h)*d)<129*bb9:=by
 rw[weight,div_mul_eq_mul_div] at hl
 have hp:(0:ℚ)<bb9:=by norm_num[bb9]
 have hr:(1000:ℚ)*((9920+h)*d)<129*bb9:=by
  have hv:=(div_lt_iff₀ (by positivity)).mp hl
  norm_num[bb9] at hv ⊢
  linarith
 exact_mod_cast hr
theorem eps(lo:980≤h)(hi:h≤5433)(hl:weight h*d<1):
  1000*dTi 178363 (131071+h) (d,0,0,0)<129*bb9:=by
 have ha:=uDL lo hi d
 have hb:=uDW hl
 unfold bb9 at *
 omega
theorem uDG(hl:weight h*d<1):d<bb9:=by
 have hx:=uDW hl
 nlinarith
theorem uDH{D N:ℕ}(hn:0<N)(hd:N≤D)(hu:u<1)
  (he:(N:ℚ)=(1-u)*D):
  (((40000*D*(D+N)+N*N-1)/(N*N):ℕ):ℚ)≤10000*cost u:=by
 let A:=(40000*D*(D+N)+N*N-1)/(N*N)
 have ha:A*(N*N)≤40000*D*(D+N)+N*N:=
  le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _)
 have hb:(A:ℚ)*((N:ℚ)*N)≤40000*(D:ℚ)*(D+N)+N*N:=by exact_mod_cast ha
 have hc:(N:ℚ)*N≤(D:ℚ)*N:=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (Nat.cast_nonneg _)
 have hj:4*D^2+4001/1000*(D:ℚ)*N≤cost u*((N:ℚ)*N):=by
  rw[he,←sq,mul_pow,←mul_assoc]
  linarith only[mul_le_mul_of_nonneg_right (dOT hu) (sq_nonneg (D:ℚ))]
 have hx:(0:ℚ)<N:=Nat.cast_pos.mpr hn
 apply le_of_mul_le_mul_right _ (mul_pos hx hx)
 change (A:ℚ)*_≤_
 linarith only[hb,hc,hj,mul_nonneg (Nat.cast_nonneg (α:=ℚ) D) hx.le]
theorem nfS{D l:ℕ}(hx:1000*l<D)(hu:u<1)
  (hval:(1000:ℚ)*l≤u*D):
  let N:=D-1000*l
  (((40000*D*(D+N)+N*N-1)/(N*N):ℕ):ℚ)≤10000*cost u:=by
 have hp:(0:ℚ)<D:=by exact_mod_cast Nat.zero_lt_of_lt hx
 have he:(1000:ℚ)*l/D≤u:=(div_le_iff₀ hp).mpr hval
 apply le_trans _ (mul_le_mul_of_nonneg_left (cost_mono he hu) (by norm_num:(0:ℚ)≤10000))
 refine uDH (Nat.sub_pos_of_lt hx) (Nat.sub_le _ _) (he.trans_lt hu) ?_
 rw[Nat.cast_sub hx.le]
 push_cast
 field_simp
<;>ring
theorem uDU(lo:980≤h)(hi:h≤5433)(hl:weight h*d<1):
  (ge9 178363 (131071+h) (d,0,0,0):ℚ)≤10000*cost (weight h*d):=by
 have hx:=eps lo hi hl
 have hm:=mWJ (mul_nonneg (aiG h) (Nat.cast_nonneg d)) hl
 have hr:=uDL lo hi d
 rcases le_max_iff.mp hr with hd|hd
 · have hc:=(ghP.Curve.mWI hd).2
   exact(Nat.cast_le.mpr hc).trans (by push_cast;linarith only[hm])
 unfold ge9
 dsimp only
 rw[Nat.cast_max]
 refine max_le ?_ (nfS hx hl ?_)
 · push_cast
   linarith only[hm]
 · have hd':=Nat.cast_le (α:=ℚ) |>.mpr hd
   rw[weight]
   push_cast at hd' ⊢
   norm_num[bb9]
   linarith only[hd']
end
section
open MvPolynomial
local notation "Raw" => MvPolynomial (Fin 2) dVZ
local notation "Poly" => MvPolynomial (Fin 4) dVZ
def extract(l:Ω →ₗ[dVZ] dVZ)(F:W₂):Raw:=
 ∑m∈F.support,monomial m (l (F.coeff m))
theorem uqP(l:Ω →ₗ[dVZ] dVZ)(F:W₂)(m:Fin 2 →₀ ℕ):
  (extract l F).coeff m=l (F.coeff m):=by
 classical
 rw[extract,coeff_sum,Finset.sum_eq_single m,coeff_monomial,ite_eq_left rfl]
 · intro n _ h
   simp[coeff_monomial,h]
 · intro h
   simp[notMem_support_iff.mp h]
theorem uqN(l:Ω →ₗ[dVZ] dVZ)(F:W₂)(y:Fin 2→dVZ):
  eval (y) (extract l F)=l (aeval ((algebraMap dVZ Ω) ∘ y) F):=by
 rw[extract,map_sum,aeval_eq_eval,eval_eq,map_sum]
 apply Finset.sum_congr rfl
 intro m hm
 have hh:=map_smul l
  (∏i∈m.support,y i^m i) (F.coeff m)
 rw[Algebra.smul_def,smul_eq_mul,map_prod] at hh
 simp only[map_pow] at hh
 rw[eval_monomial,mul_comm (F.coeff m),mul_comm (l (F.coeff m))]
 exact hh.symm
def nf7:Fin 2→Fin 4:= ![3,0]
theorem uDV:Function.Injective nf7:=by
 intro i j h
 fin_cases i<;>fin_cases j<;>first | rfl | exact False.elim ((by decide:nf7 _≠nf7 _) h)
theorem descend(hf:f≠0):∃F:Poly,F≠0∧degreeOf 1 F=0 ∧
  degreeOf 2 F=0∧degreeOf 0 F≤degreeOf 1 f∧degreeOf 3 F≤degreeOf 0 f ∧
  ∀y:Fin 4→dVZ,aeval ((algebraMap dVZ Ω) ∘ y ∘ nf7) f=0 →
   eval y F=0:=by
 obtain⟨a,ha⟩:=support_nonempty.mpr hf
 obtain⟨l,hl⟩:=Module.Projective.exists_dual_ne_zero dVZ (MvPolynomial.mem_support_iff.mp ha)
 have hn:extract l f≠0:=by
  intro hz
  exact hl (by rw[←uqP,hz];rfl)
 have he (i:Fin 2):degreeOf (nf7 i) (rename nf7 (extract l f))≤degreeOf i f:=by
  rw[degreeOf_rename_of_injective uDV]
  apply degreeOf_le_iff.mpr
  intro b hb
  rw[MvPolynomial.mem_support_iff,uqP] at hb
  exact le_degreeOf_of_mem_support i (MvPolynomial.mem_support_iff.mpr
   (fun h=>hb (by rw[h,map_zero])))
 have ho (i:Fin 4) (hi:∀j,nf7 j≠i):
   degreeOf i (rename nf7 (extract l f))=0:=by
  by_contra hh
  obtain⟨j,_,hj⟩:=mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hh)
  exact hi j hj
 refine⟨rename nf7 (extract l f),(map_ne_zero_iff _ (rename_injective nf7 uDV)).mpr hn,
  ho 1 (by intro j;fin_cases j<;>decide),
  ho 2 (by intro j;fin_cases j<;>decide),he 1,he 0,?_⟩
 intro y hy
 rw[←aeval_eq_eval,aeval_rename,aeval_eq_eval,uqN,hy,map_zero]
end
section
def pair(g:a5j)(w z:K):Fin 2→Ω:= ![point g w z 3,point g w z 0]
theorem pair_injective(g:a5j)(w:K):Function.Injective (pair g w):=by
 intro a b h
 have hx:point g w a 3=point g w b 3:=congrFun h 0
 rw[arP,arP] at hx
 exact uhR (sub_left_inj.mp hx)
open MvPolynomial
theorem horizontal(hf:f≠0)(hd:degreeOf 1 f=0)
  (hs:∀z∈Δ,aeval (pair g w z) f=0):(Δ.card:ℚ)≤length f:=by
 let j:K→Fin 2→Ω:=fun z=> ![point g w z 3,0]
 have hi:Set.InjOn j (Δ:Set K):=by
  intro a _ b _ h
  have hx:point g w a 3=point g w b 3:=congrFun h 0
  rw[arP,arP] at hx
  exact uhR (sub_left_inj.mp hx)
 have hz (z:K) (hz:z∈Δ):aeval (j z) f=0:=by
  rw[←hs z hz,aeval_eq_eval,aeval_eq_eval,eval_eq',eval_eq']
  apply sum_congr rfl
  intro a ha
  have he:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 ha).trans hd.le)
  simp[Fin.prod_univ_two,he,pair,j]
 have hn:¬ MvPolynomial.X 1∣f:=by
  intro he
  have:=syc 1 he hf
  simp[hd] at this
 have ht:=cross hi (X_ne_zero 1) hf (prime_X.irreducible.isRelPrime_iff_not_dvd.mpr hn)
 have hl (z:K) (hz':z∈Δ):(1:ℚ) ≤
   (ord (j z) (MvPolynomial.X 1):ℚ)*ord (j z) f:=by
  have ha:1≤ord (j z) (MvPolynomial.X 1):=
   (ord_pos (X_ne_zero 1)).mpr (by rw[aeval_X];rfl)
  have hb:1≤ord (j z) f:=(ord_pos hf).mpr (hz z hz')
  exact_mod_cast (show 1≤ord (j z) (MvPolynomial.X 1)*ord (j z) f from Nat.mul_pos ha hb)
 simpa[length,depth,hd] using (sum_le_sum hl).trans ht
end
section
open ghP.Curve (Model Family gg1 value)
open bd8.dTh (ge9 dTi)
theorem d4w(lo:980≤h)(hi:h≤5433)(hl:weight h*d<1)
  (h₀:10000*Δ.card≤10000*d+10000*e+ge9 178363 (131071+h) (d,0,0,0)*d*e):
  (Δ.card:ℚ)≤cost (weight h*d)*(e*(d:ℚ))+(e+(d:ℚ)):=by
 have hn:10000*(Δ.card:ℚ)≤10000*d+10000*e +
   (ge9 178363 (131071+h) (d,0,0,0):ℚ)*d*e:=by exact_mod_cast h₀
 have hd:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (uDU lo hi hl)
  (Nat.cast_nonneg d)) (Nat.cast_nonneg e)
 linarith only[hd,hn]
theorem uDS(pk:Packet g w Γ h)(lo:980≤h)(hi:h≤5433)
  (hs:Δ⊆Γ)(hf:f≠0)(hl:weight h*depth f<1)
  (hv:∀z∈Δ,aeval (pair g w z) f=0):
  (Δ.card:ℚ)≤cost (weight h*depth f)*area f+(length f+depth f):=by
 rcases Nat.eq_zero_or_pos (degreeOf 1 f) with he|he
 · simpa[area,depth,he] using horizontal hf he hv
 obtain⟨r,B,V,Q,a,q,hq⟩:=pk.input lo hi
 let M:Model:=⟨r,h,w⟩
 let G:Family M Γ:=⟨g,fun z hz=>
  { bad:=⟨marks r (g z),q.akt z hz⟩
    ggZ:=by
     right
     have h₀:=q.degree z hz
     have h₁:=q.lower
     simp only[M]
     omega
    gg0:=fun i hi=>(Finset.mem_filter.mp hi).2 },q.inj⟩
 obtain⟨F,hn,h₁,h₂,hd,ha,hf⟩:=descend hf
 have hy (z:K):((algebraMap dVZ Ω) ∘ gg1 value M G z ∘ nf7)=pair g w z:=by
  funext i
  fin_cases i<;>rfl
 refine d4w (d:=degreeOf 1 f) (e:=degreeOf 0 f) lo hi hl ?_
 have hp:1000*dTi 178363 (131071+M.gfZ.toNat) (degreeOf 1 f,0,0,0)<129*bb9:=by
  simpa only[M,Int.toNat_natCast] using eps (d:=degreeOf 1 f) lo hi hl
 have ht:=ghP.Curve.nqa M G (by simp[M]) (by simp[M];omega) hs hn h₁ h₂ hd ha
  he (Nat.le_succ _) (uDG hl) hp le_rfl (fun z hz=>hf _ (by rw[hy];exact hv z hz))
 simpa only[M,Int.toNat_natCast] using ht
end
end
end ahk.Geo.ahm
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
noncomputable section
namespace ahk.Geo.ahm
set_option backward.isDefEq.respectTransparency false
section
open Finset
open scoped Classical
open ahk.Certificate
structure Cue where
 A:ℕ
 B:ℕ
 μ:ℕ
 α:ℕ
 β:ℕ
 c:ℕ
 t:ℕ
 step:ℕ
 num:ℕ
 alt:Bool:=false
def nlZ:ℕ:=1000000000000
def aka(hi:ℕ):=(9920+hi)*1000*nlZ/(129*bb9)+1
def uDX(hi:ℕ):=(9920+hi)*1000*nlZ/(134*bb9)+1
def Cue.slope(u:Cue)(hi:ℕ):=if u.alt then uDX hi else aka hi
def nlz(lo:ℕ):=(47294+lo)*nlZ/(3*lo)+1
def Cue.tangent(u:Cue)(lo hi:ℕ):Tangent:=
 ⟨u.μ,rat nlZ u.α,rat nlZ u.β,rat nlZ (u.slope hi),
  rat nlZ u.c,rat nlZ u.t,rat nlZ (nlz lo)⟩
def Cue.box(u:Cue)(r:atH)(a b:ℕ):baG:=⟨r.x,r.y,a,b,u.A,u.B⟩
def Cue.basic(u:Cue)(r:atH)(lo hi:ℕ):Bool:=
 decide (980≤lo∧hi≤5433∧0<r.y∧r.y≤r.x∧0<r.al∧0<r.bl ∧
  0<u.A∧0<u.B∧0<u.β∧6*r.y*r.ah<bb9 ∧
  r.ah*(r.y*u.A+28892+(2*r.y-1)*14446)<bb9∧r.bh*u.B<bb9)
def Cue.cubic(u:Cue)(hi:ℕ):Bool:=
 let aGe:=u.μ*u.β-nlZ
 decide (nlZ≤u.μ*u.β ∧
  1000*(u.c*bb9*nlZ+u.β*nlZ)+8001*bb9*nlZ^2 ≤
   1000*(2*aGe*u.t*bb9+u.μ*(u.slope hi)*u.β*bb9+u.α*nlZ*bb9) ∧
  1000*(aGe*u.t^2+4*(u.slope hi)*nlZ^2)≤8001*u.α*nlZ^2+2000*u.c*u.t*nlZ ∧
  u.c*u.t^2≤4*(u.slope hi)*u.α*nlZ ∧
  89*nlZ^2≤40*aGe*(u.α+u.slope hi) ∧
  u.β≤bb9*(u.α+u.slope hi) ∧
  (u.alt=true→u.slope hi≤u.α ∧
    10000001*nlZ^2≤4000000*aGe*(u.α+u.slope hi)))
def Cue.ajC(u:Cue)(r:atH)(hi:ℕ):Bool:=
 let d:=nk5 r.x r.y
 let k:=nk6 r.y r.ah r.bh
 let v:=nlZ-(aka hi)*d
 decide ((aka hi)*d<nlZ ∧
  ((4*nlZ^2+5*nlZ*v)*d+v^2)*k+(d+u.μ*bb9*r.bh)*v^2
   ≤ r.rate*10000000*v^2)
def Cue.pre(u:Cue)(r:atH)(lo hi:ℕ):Bool:=
 u.basic r lo hi && u.cubic hi && u.ajC r hi
def anK(r:atH)(a b:ℕ):Prop:=r.al≤a∧a≤r.ah∧r.bl≤b∧b≤r.bh
def Coherent(u:Cue)(r:atH)(lo hi:ℕ):Prop:=
 980≤lo∧hi≤5433∧0<r.y∧r.y≤r.x∧0<r.al∧0<r.bl∧0<u.A∧0<u.B ∧
 ∀a b h,anK r a b→lo≤h→h≤hi →
  ajh (u.tangent lo hi) (u.box r a b) h∧a*u.A<bb9∧6*r.y*a<bb9 ∧
  (let d:ℚ:=nk5 r.x r.y
   let k:ℚ:=nk6 r.y a b
   let t:=u.tangent lo hi
   rat nlZ (aka hi)*d<1 ∧
   t.μ*bb9*b+((cost (rat nlZ (aka hi)*d)*d+1)*k+d)≤Dual.val r.rate*aae.scale)
end
section
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}
section
def Shelf(d w:ℕ):=
 Σ z:Fin d,Σ v:Fin (min (d-z.val) (w-2*z.val)),Fin (d-z.val-v.val)
instance (d w:ℕ):Fintype (Shelf d w):=by unfold Shelf;infer_instance
def bbN(d w:ℕ):= ∑v∈range (min d w),(d-v)
def jets(d w:ℕ):= ∑z∈range d,bbN (d-z) (w-2*z)
theorem kf3(d w:ℕ):Fintype.card (Shelf d w)=jets d w:=by
 unfold Shelf jets bbN
 simp only[Fintype.card_sigma,Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun z=> ∑v:Fin (min (d-z) (w-2*z)),(d-z-v.val))]
 apply sum_congr rfl
 intro z _
 rw[Fin.sum_univ_eq_sum_range (fun v=>d-z-v)]
theorem d5d(d w:ℕ):
  2*bbN d w=min d w*(2*d+1-min d w):=by
 set n:=min d w
 have hh:bbN d w + ∑v∈range n,v=n*d:=by
  unfold bbN;rw[←sum_add_distrib]
  trans ∑_∈range n,d
  · exact sum_congr rfl fun v hv=>Nat.sub_add_cancel
     ((mem_range.mp hv).le.trans (min_le_left _ _))
  simp
 by_cases hn:n=0
 · simp[bbN,←show n=min d w from rfl,hn]
 have he:=sum_range_id_mul_two n
 have hx:2*d+1-min d w+(n-1)=2*d:=by omega
 change 2*bbN d w=n*(2*d+1-min d w)
 have:2*bbN d w+n*(n-1)=n*(2*d+1-min d w)+n*(n-1):=by
  rw[←mul_add,hx,←he];nlinarith
 exact Nat.add_right_cancel this
theorem d5b(d w:ℕ):
  jets (d+1) w=bbN (d+1) w+jets d (w-2):=by
 unfold jets
 rw[sum_range_succ',add_comm]
 simp only[Nat.sub_zero,Nat.mul_zero]
 congr 1
 exact sum_congr rfl fun z _=>by
  rw[show d+1-(z+1)=d-z by omega,show w-2*(z+1)=w-2-2*z by omega]
def three(d:ℕ):=d*(d+1)*(d+2)
def baq(d w:ℕ):=
 if 2*d≤w then three d
 else 3*((w+1)/2)*((w+2)/2)*(2*d+1-w)+three (w-d-1)
theorem szp(n:ℕ):three n=three (n-1)+3*n*(n+1):=by
 cases n with
 | zero=>rfl
 | succ n=>rw[Nat.add_sub_cancel];unfold three;ring
def szs(d w:ℕ):=3*((w+1)/2)*((w+2)/2)*(2*d+1-w)
theorem syu(d w:ℕ):szs (d+1) w =
  szs d (w-2)+3*w*(2*(d+1)+1-w):=by
 unfold szs
 by_cases h:w≤1
 · interval_cases w<;>simp<;>ring
 obtain⟨u,hu⟩:∃u,(w+1)/2=u+1:=⟨(w+1)/2-1,by omega⟩
 obtain⟨v,hv⟩:∃v,(w+2)/2=v+1:=⟨(w+2)/2-1,by omega⟩
 rw[hu,hv,show(w-2+1)/2=u by omega,show(w-2+2)/2=v by omega,
  show 2*d+1-(w-2)=2*(d+1)+1-w by omega,show w=u+v+1 by omega]
 ring
theorem bbD(d w:ℕ):baq d w=6*jets d w:=by
 induction d generalizing w with
 | zero=>simp[baq,three,jets]
 | succ d ih=>
  rw[d5b,Nat.mul_add,show 6*bbN (d+1) w=3*(2*bbN (d+1) w) by ring,
   d5d,←ih]
  unfold baq
  by_cases h:2*(d+1)≤w
  · rw[ite_eq_left h,ite_eq_left (show 2*d≤w-2 by omega),min_eq_left (by omega),
     show 2*(d+1)+1-(d+1)=d+2 by omega]
    unfold three;ring
  rw[ite_eq_right h]
  by_cases hd:d=0
  · subst d;interval_cases w<;>decide
  rw[ite_eq_right (show ¬2*d≤w-2 by omega)]
  change szs (d+1) w+three _=_+(szs d (w-2)+three _)
  rw[syu]
  by_cases hw:w≤d+1
  · rw[min_eq_right hw,show w-(d+1)-1=0 by omega,show w-2-d-1=0 by omega]
    ring
  rw[min_eq_left (by omega)]
  obtain⟨r,hr⟩:∃r,w=d+r+2:=⟨w-2-d,by omega⟩
  obtain⟨t,ht⟩:∃t,d=r+t:=⟨d-r,by omega⟩
  rw[show w-(d+1)-1=r by omega,show w-2-d-1=r-1 by omega,szp r,
   show 2*(d+1)+1-w=t+1 by omega,show 2*(d+1)+1-(d+1)=d+2 by omega,hr,ht]
  ring
end
section
def bau(x y A B i j:ℕ):=
 baq (88022-x*i-j) (28893-y*i-2*j)*(A-i)*(B-i)
def mass(q:baG)(i j:ℕ):ℚ:=bau q.x q.y q.A q.B i j
def kbO(q:baG)(i j:ℕ):=
 Shelf (88022-q.x*i-j) (28893-q.y*i-2*j)×Fin (q.a*(q.A-i))×Fin (q.b*(q.B-i))
instance (q:baG) (i j:ℕ):Fintype (kbO q i j):=by
 unfold kbO;infer_instance
def toShelf(q:baG)(i j:ℕ)(e: ↥({e | allowed q i j e}:Set kbU)):kbO q i j:=by
 have h:allowed q i j e.val:=e.property
 unfold allowed at h
 refine⟨⟨⟨e.val 2,by omega⟩,⟨e.val 1,by dsimp only;omega⟩,⟨e.val 0,by dsimp only;omega⟩⟩,
  ⟨e.val 3,?_⟩,⟨e.val 4,?_⟩⟩
 · rw[Nat.mul_sub];omega
 rw[Nat.mul_sub];omega
def ke1(q:baG)(i j:ℕ)(z:kbO q i j): ↥({e | allowed q i j e}:Set kbU):=by
 rcases z with ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
 refine⟨Finsupp.equivFunOnFinite.symm ![u,v,w,a,b],?_⟩
 change u+v+w+q.x*i+j≤88021∧v+2*w+q.y*i+2*j≤28892 ∧
  a+q.a*i<q.a*q.A∧b+q.b*i<q.b*q.B
 rw[Nat.mul_sub] at ha hb
 dsimp only at hv hu
 omega
def kf2(q:baG)(i j:ℕ):
  ↥({e | allowed q i j e}:Set kbU) ≃ kbO q i j where
 toFun:=toShelf q i j
 invFun:=ke1 q i j
 left_inv:=by
  intro e
  apply Subtype.ext
  ext k
  fin_cases k<;>rfl
 right_inv:=by
  rintro ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
  rfl
theorem d48(q:baG)(i j:ℕ):
  6*finrank Ω (bin q i j)=bau q.x q.y q.A q.B i j*q.a*q.b:=by
 let:=Fintype.ofEquiv _ (kf2 q i j).symm
 rw[bin,finrank_eq_card_basis (basisRestrictSupport Ω _),
  Fintype.card_congr (kf2 q i j)]
 unfold kbO
 rw[Fintype.card_prod,kf3,
  Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,bau,bbD]
 ring
theorem bcu(q:baG)(i j:ℕ):
  6*(finrank Ω (bin q i j):ℚ)=mass q i j*q.a*q.b:=by
 unfold mass
 exact_mod_cast d48 q i j
end
section
variable{k l:ℕ}
def first(m:ℕ→ℕ→ℚ)(i j:ℕ):=m i j-m (i+1) j
def second(m:ℕ→ℕ→ℚ)(i j:ℕ):=m i j-m i (j+1)
def bbm(m:ℕ→ℕ→ℚ)(i j:ℕ):=first m i j-first m i (j+1)
structure aAv(m:ℕ→ℕ→ℚ):Prop where
 nonneg:∀i j,0≤ m i j
 anti:∀{i j k l},i≤k→j≤l→m k l≤ m i j
 horizontal:∀{i j k l},i≤k→j≤l→first m k l≤first m i j
 vertical:∀{i j k l},i≤k→j≤l→second m k l≤ second m i j
theorem bco(q:baG)(hi:i≤k)(hj:j≤l):bin q k l≤bin q i j:=by
 intro Q hQ
 refine bbc.mpr ?_
 intro e he
 obtain⟨hx,hy,ha,hb⟩:=bbc.mp hQ _ he
 have hx':=Nat.mul_le_mul_left q.x hi
 have hy':=Nat.mul_le_mul_left q.y hi
 have ha':=Nat.mul_le_mul_left q.a hi
 have hb':=Nat.mul_le_mul_left q.b hi
 unfold allowed
 omega
theorem syt:
  MvPolynomial.X 2*Q∈bin q i j↔Q∈bin q i (j+1):=by
 rw[bbc,bbc,support_X_mul,forall_mem_map]
 apply forall_congr'
 intro e
 apply forall_congr'
 intro _
 change allowed q i j (Finsupp.single 2 1+e)↔_
 simp[allowed]
 omega
theorem bcz{U V U' V':System} [Module.Finite Ω U][Module.Finite Ω V]
  [Module.Finite Ω U'][Module.Finite Ω V']
  (hf:F≠0)(h:V≤U)(hu:∀Q,F*Q∈U↔Q∈U')
  (hv:∀Q,F*Q∈V↔Q∈V'):
  finrank Ω V+finrank Ω U'≤finrank Ω U+finrank Ω V':=by
 have he:V⊓times F U'=times F V':=by
  ext Q
  constructor
  · rintro ⟨hv',R',_,rfl⟩
    exact⟨_,(hv R').mp hv',rfl⟩
  rintro ⟨R',hR,rfl⟩
  have hp:=(hv R').mpr hR
  exact⟨hp,_,(hu R').mp (h hp),rfl⟩
 have hl:V⊔times F U'≤U:=by
  refine sup_le h ?_
  rintro _ ⟨R',hR,rfl⟩
  exact(hu R').mpr hR
 have hh:=Submodule.finrank_sup_add_finrank_inf_eq V (times F U')
 rw[he,bcx hf,bcx hf] at hh
 exact hh.symm.trans_le (Nat.add_le_add_right (Submodule.finrank_mono hl) _)
theorem syR{s t:ℕ}(ha:0<q.a)(hb:0<q.b)
  (hr:finrank Ω (bin q i j)+finrank Ω (bin q k l) ≤
   finrank Ω (bin q s t)+finrank Ω (bin q A B)):
  mass q i j+mass q k l≤ mass q s t+mass q A B:=by
 apply le_of_mul_le_mul_right _ (show 0<(q.b:ℚ) by exact_mod_cast hb)
 apply le_of_mul_le_mul_right _ (show 0<(q.a:ℚ) by exact_mod_cast ha)
 rw[mul_right_comm _ (q.b:ℚ),mul_right_comm _ (q.b:ℚ)]
 simp only[add_mul,←bcu,←mul_add]
 exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (by norm_num)
theorem nlS(p:baC P F d)(ha:0<bbf F)(hb:0<bbg F):
  aAv (mass (dRf F A B)):=by
 let q:=dRf F A B
 have sub_le_sub_iff_add_le_add (a b c d:ℚ):a-b≤c-d↔a+d≤c+b:=by
  constructor<;>intro<;>linarith
 refine⟨fun _ _=>Nat.cast_nonneg _,?_,?_,?_⟩
 · intro i j k l hi hj
   exact le_of_add_le_add_right (syR (q:=q) (k:=0) (l:=0) (A:=0) (B:=0) ha hb
    (Nat.add_le_add_right (Submodule.finrank_mono (bco q hi hj)) _))
 · intro i j k l hi hj
   rw[first,first,sub_le_sub_iff_add_le_add]
   exact syR ha hb (bcz p.prime.ne_zero (bco q hi hj)
    (fun _=>d8c p) (fun _=>d8c p))
 · intro i j k l hi hj
   rw[second,second,sub_le_sub_iff_add_le_add]
   exact syR ha hb (bcz (X_ne_zero 2) (bco q hi hj)
    (fun _=>syt) (fun _=>syt))
end
section
abbrev ahI:=ℕ→ℕ→ℚ
variable{m W:ahI}{k t:ℕ}
theorem bba(q:baG)(h:q.x*i+j≥88022∨q.y*i+2*j≥28893 ∨
  q.A≤ i∨q.B≤ i):mass q i j=0:=by
 unfold mass bau
 rcases h with h|h|h|h
 · rw[show 88022-q.x*i-j=0 by omega];simp[baq,three]
 · rw[show 28893-q.y*i-2*j=0 by omega]
   generalize 88022-q.x*i-j=l
   cases l<;>simp[baq,three]
 · simp[Nat.sub_eq_zero_of_le h]
 simp[Nat.sub_eq_zero_of_le h]
theorem syO(q:baG)(i:ℕ)(hj:14447≤j):first (mass q) i j=0:=by
 have hf (l:ℕ):mass q l j=0:=bba _ (Or.inr (Or.inl (by omega)))
 rw[first,hf,hf,sub_zero]
theorem aAv.syw(h:aAv m)(i j:ℕ):0≤bbm m i j:=
 sub_nonneg.mpr (h.horizontal le_rfl (Nat.le_succ _))
theorem bav(f:ℕ→ℚ)(k t:ℕ):
  ∑j∈range t,(f (k+j)-f (k+j+1))=f k-f (k+t):=by
 induction t with
 | zero=>simp
 | succ t ih=>
  rw[sum_range_succ,ih,show k+t.succ=k+t+1 by omega];ring
def aKV(m W:ahI)(n i:ℕ):=
 ∑j∈range 14447,if (n+1:ℚ)≤W i j then bbm m i j else 0
theorem syY(hg:aAv (mass q))(hw:Monotone (W i))
  (hk:k=14447∨(n+1:ℚ)≤W i k):first (mass q) i k≤aKV (mass q) W n i:=by
 have hp (j:ℕ):0≤ if (n+1:ℚ)≤W i j then bbm (mass q) i j else 0:=
  ite_nonneg (hg.syw ..) le_rfl
 by_cases hl:14447≤k
 · rw[syO q i hl]
   exact sum_nonneg (fun j _=>hp j)
 have hk':=hk.resolve_left (fun h=>hl h.ge)
 have he:14447=k+(14447-k):=(Nat.add_sub_of_le (by omega)).symm
 unfold aKV
 rw[he,sum_range_add]
 apply le_add_of_nonneg_of_le (sum_nonneg fun j _=>hp j)
 trans ∑j∈range (14447-k),bbm (mass q) i (k+j)
 · unfold bbm
   rw[bav,←he,syO q i le_rfl,sub_zero]
 apply sum_le_sum
 intro j _
 rw[ite_eq_left (hk'.trans (hw (Nat.le_add_right _ _)))]
theorem bcy{t:ℕ}{c w:ℚ}(hc:0≤c)(hw:0≤w):
  (∑n∈range t,if (n+1:ℚ)≤w then c else 0)≤w*c:=by
 by_cases h:(t:ℚ)≤w
 · exact(sum_le_sum (s:=range t) (g:=fun _=>c)
    (fun _ _=>by split<;>first | exact le_rfl | exact hc)).trans (by
     rw[sum_const,card_range,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right h hc)
 cases t with
 | zero=>simp;exact mul_nonneg hw hc
 | succ t=>
  rw[sum_range_succ,ite_eq_right (show ¬ (t+1:ℚ)≤w by simpa using h),add_zero]
  exact bcy hc hw
def mean(m W:ahI)(k:ℕ):= ∑i∈range k, ∑j∈range 14447,W i j*bbm m i j
theorem nyg(hg:aAv m)(hw:∀i<k, ∀j,0≤W i j):
  (∑n∈range t, ∑i∈range k,aKV m W n i)≤ mean m W k:=by
 unfold aKV mean
 rw[sum_comm]
 apply sum_le_sum
 intro i hi
 rw[sum_comm]
 exact sum_le_sum fun j _=>bcy (hg.syw ..) (hw _ (mem_range.mp hi) _)
end
end
section
open Finset
open scoped Classical
section
variable{m W V:ahI}{k l n i j a b:ℕ}
section
structure bbp(m:ahI) (n:ℕ):Prop extends aAv m where
 right:∀i j,n≤ i→m i j=0
 top:∀i j,14447≤j→m i j=0
def flag(a b:ℕ):ahI:=fun i j=>if a≤ i∧b≤j then 1 else 0
theorem szk(f:ℕ→ℚ)(a n:ℕ)(ht:∀i,n≤ i→f i=0):
  ∑i∈range n,(if a≤ i then f i-f (i+1) else 0)=f a:=by
 by_cases h:a≤n
 · rw[←Nat.add_sub_of_le h,sum_range_add]
   have hl: ∑i∈range a,(if a≤ i then f i-f (i+1) else 0)=0:=by
    exact sum_eq_zero fun i hi=>ite_eq_right (mem_range.mp hi).not_ge
   rw[hl,zero_add,←sub_zero (f a)]
   trans ∑i∈range (n-a),(f (a+i)-f (a+i+1))
   · exact sum_congr rfl fun i _=>ite_eq_left (Nat.le_add_right ..)
   rw[bav,Nat.add_sub_of_le h,ht n le_rfl]
 rw[ht _ (le_of_not_ge h)]
 exact sum_eq_zero fun i hi=>ite_eq_right (fun hx=>h (hx.trans (mem_range.mp hi).le))
theorem bbp.bby(p:bbp m n)(a b:ℕ):mean m (flag a b) n=m a b:=by
 unfold mean
 rw[←szk (fun i=>m i b) a n (fun i=>p.right i b)]
 apply sum_congr rfl
 intro i _
 by_cases h:a≤ i
 · rw[ite_eq_left h]
   change _=first m i b
   rw[←szk (first m i) b 14447 (fun j hj=>by rw[first,p.top i j hj,p.top (i+1) j hj,sub_zero])]
   apply sum_congr rfl
   intro j _
   simp[flag,h,bbm,ite_mul]
 simp[flag,h]
theorem aAv.syS(p:aAv m)(h:∀i<n, ∀j<14447,W i j≤V i j):
  mean m W n≤ mean m V n:=by
 exact sum_le_sum fun i hi=>sum_le_sum fun j hj=>mul_le_mul_of_nonneg_right
  (h i (mem_range.mp hi) j (mem_range.mp hj)) (p.syw i j)
theorem bbF(m W V:ahI)(n:ℕ):
  mean m (fun i j=>W i j+V i j) n=mean m W n+mean m V n:=by
 simp only[mean,add_mul,sum_add_distrib]
theorem bbH(m W:ahI)(c:ℚ)(n:ℕ):
  mean m (fun i j=>c*W i j) n=c*mean m W n:=by
 simp only[mean,mul_assoc,Finset.mul_sum]
theorem syT(m:ahI)(f:ℕ→ahI)(k n:ℕ):
  mean m (fun i j=> ∑a∈range k,f a i j) n= ∑a∈range k,mean m (f a) n:=by
 induction k with
 | zero=>simp[mean]
 | succ k ih=>
  simp only[sum_range_succ]
  rw[bbF,ih]
def aAd(n:ℕ)(f:ℕ→ℚ):= ∑i∈range n,f (i+1)
theorem aid(i n:ℕ)(hi:i≤n):
  ∑j∈range n,(if j+1≤ i then (1:ℚ) else 0)=i:=by
 rw[←Nat.add_sub_of_le hi,sum_range_add]
 have h: ∑j∈range i,(if j+1≤ i then (1:ℚ) else 0)= ∑_∈range i,(1:ℚ):=
  sum_congr rfl fun j hj=>ite_eq_left (mem_range.mp hj)
 rw[h,sum_const,card_range,nsmul_eq_mul,mul_one]
 apply add_eq_left.mpr
 exact sum_eq_zero fun j _=>ite_eq_right (by omega)
end
section
def bbT(n:ℕ):=n*(n-1)*(2*n-1)
def column(A B j:ℕ):=A*B*73576*bbT (14447-j)
theorem szc(n:ℕ): ∑i∈range n,6*(n-(i+1))^2=bbT n:=by
 induction n with
 | zero=>simp[bbT]
 | succ n ih=>
  rw[sum_range_succ']
  simp only[Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
  cases n with
  | zero=>rfl
  | succ n=>
   unfold bbT
   rw[Nat.add_sub_cancel,Nat.add_sub_cancel,show 2*(n+1+1)-1=2*n+3 by omega,
    show 2*(n+1)-1=2*n+1 by omega]
   ring
theorem syL(j:ℕ):
  baq (88022-j) (28893-2*j)=6*(14447-j)^2*73576:=by
 by_cases h:j≤14446
 · rw[baq,ite_eq_right (by omega),show(28893-2*j+1)/2=14447-j by omega,
    show(28893-2*j+2)/2=14447-j by omega,show 2*(88022-j)+1-(28893-2*j)=147152 by omega,
    show 28893-2*j-(88022-j)-1=0 by omega]
   unfold three;ring
 rw[show 28893-2*j=0 by omega,show 14447-j=0 by omega]
 cases 88022-j<;>simp[baq,three]
theorem syD(q:baG):
  mass q 0 0=6*(q.A:ℚ)*q.B*15356474362984:=by
 unfold mass bau
 simp only[Nat.mul_zero,Nat.sub_zero]
 rw[show baq 88022 28893=6*15356474362984 by decide]
 push_cast
 ring
theorem syC(q:baG)(k:ℕ):
  aAd (14447-k) (fun j=>mass q 0 (k+j))=column q.A q.B k:=by
 unfold aAd column
 rw[←szc,Finset.mul_sum,Nat.cast_sum]
 apply sum_congr rfl
 intro i _
 unfold mass bau
 simp only[Nat.mul_zero,Nat.sub_zero,syL]
 simp only[←Nat.sub_sub]
 push_cast
 ring
theorem bbx(q:baG):aAd 14447 (mass q 0)=column q.A q.B 0:=by
 simpa only[Nat.sub_zero,Nat.zero_add] using syC q 0
end
section
structure syp where
 c:ℚ
 u:ℚ
 v:ℚ
 t:ℚ
 z:ℚ
 y:ℕ
def syp.tail(r:syp)(i j:ℕ):=
 max (0:ℚ) (r.t*j-r.z*(28892-r.y*(i:ℚ)))
def syp.value(r:syp)(i j:ℕ):=r.c+r.u*i+r.v*j+r.tail i j
structure Stable(r:syp) (n:ℕ):Prop where
 c:0≤r.c
 d0U:0≤r.c+r.u*n
 v:0≤r.v
 t:0≤r.t
 z:0≤r.z
def syr(r:syp)(L:ℕ→ℕ)(n:ℕ):Prop:=
 ∀i≤n,L i=0∨r.t*(L i)≤r.z*(28892-r.y*(i:ℚ))
variable{r:syp}{L:ℕ→ℕ}
theorem Stable.mono(p:Stable r n)(i:ℕ):Monotone (r.value i):=by
 intro a b h
 have hh:(a:ℚ)≤b:=by exact_mod_cast h
 exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh p.v))
  (max_le_max le_rfl (szf (mul_le_mul_of_nonneg_left hh p.t)))
 where szf {a b c:ℚ} (h:a≤b):a-c≤b-c:=by linarith
theorem Stable.nonneg(p:Stable r n)(hi:i≤n)(j:ℕ):0≤r.value i j:=by
 refine add_nonneg (add_nonneg ?_ (mul_nonneg p.v (Nat.cast_nonneg _))) (le_max_left ..)
 rcases le_total 0 r.u with h|h
 · exact add_nonneg p.c (mul_nonneg h (Nat.cast_nonneg _))
 exact p.d0U.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_left (by exact_mod_cast hi) h))
theorem Stable.aNK(p:Stable r n)(h:syr r L n)(hj:j≤14447):
  r.tail 0 j≤r.t*(∑b∈range (14447-L 0),flag 0 (L 0+(b+1)) i j):=by
 have he: ∑b∈range (14447-L 0),flag 0 (L 0+(b+1)) i j=((j-L 0:ℕ):ℚ):=by
  rw[←aid (j-L 0) (14447-L 0) (by omega)]
  apply sum_congr rfl
  intro b _
  have hb:L 0+(b+1)≤j↔b+1≤j-L 0:=by omega
  simp[flag,hb]
 rw[he,syp.tail,Nat.cast_zero,mul_zero,sub_zero]
 apply max_le (mul_nonneg p.t (Nat.cast_nonneg _))
 have he':r.t*L 0≤r.z*28892:=by
  rcases h 0 (Nat.zero_le _) with hl|hl
  · rw[hl,Nat.cast_zero,mul_zero];exact mul_nonneg p.z (by norm_num)
  simpa using hl
 have hj':(j:ℚ)≤L 0+((j-L 0:ℕ):ℚ):=by exact_mod_cast (show j≤L 0+(j-L 0) by omega)
 linarith only[he',mul_le_mul_of_nonneg_left hj' p.t]
theorem Stable.advance(p:Stable r n)(h:syr r L n)
  (hi:i+1≤n)(j:ℕ):
  r.tail (i+1) j≤r.tail i j+r.z*r.y*flag (i+1) (L (i+1)) (i+1) j:=by
 have hz:=mul_nonneg p.z (Nat.cast_nonneg (α:=ℚ) r.y)
 unfold syp.tail flag
 split
 next=>
  rw[mul_one,Nat.cast_add,Nat.cast_one]
  apply max_le (add_nonneg (le_max_left ..) hz)
  linarith only[le_max_right (0:ℚ) (r.t*j-r.z*(28892-r.y*(i:ℚ)))]
 next hh=>
  rw[mul_zero,add_zero]
  have hl:j<L (i+1):=by omega
  have hd:=(h (i+1) hi).resolve_left (by omega)
  have hm:=mul_le_mul_of_nonneg_left (show(j:ℚ)≤L (i+1) by exact_mod_cast hl.le) p.t
  exact max_le (le_max_left ..) ((sub_nonpos.mpr (hm.trans hd)).trans (le_max_left ..))
theorem Stable.tails(p:Stable r n)(h:syr r L n)
  (hi:i≤n)(j:ℕ):
  r.tail i j≤r.tail 0 j+r.z*r.y*(∑a∈range i,flag (a+1) (L (a+1)) i j):=by
 induction i with
 | zero=>simp
 | succ i ih=>
  rw[sum_range_succ,mul_add,←add_assoc]
  refine(p.advance h hi j).trans (add_le_add ?_ le_rfl)
  have he:(∑a∈range i,flag (a+1) (L (a+1)) (i+1) j) =
    ∑a∈range i,flag (a+1) (L (a+1)) i j:=by
   exact sum_congr rfl fun a ha=>by
    have:=mem_range.mp ha
    simp[flag,show a+1≤ i by omega,show a+1≤ i+1 by omega]
  rw[he]
  exact ih (by omega)
end
section
variable{r:syp}{L:ℕ→ℕ}
def counter(r:syp)(n:ℕ)(L:ℕ→ℕ):ahI:=fun i j=>
 r.c*flag 0 0 i j +
 r.u*(∑a∈range n,flag (a+1) 0 i j) +
 r.v*(∑b∈range 14447,flag 0 (b+1) i j) +
 (r.t*(∑b∈range (14447-L 0),flag 0 (L 0+(b+1)) i j) +
  r.z*r.y*(∑a∈range n,flag (a+1) (L (a+1)) i j))
def d4M(r:syp)(m:ahI)(n:ℕ)(L:ℕ→ℕ):=
 r.c*m 0 0 +
 r.u*aAd n (fun i=>m i 0) +
 r.v*aAd 14447 (m 0) +
 (r.t*aAd (14447-L 0) (fun j=>m 0 (L 0+j)) +
  r.z*r.y*aAd n (fun i=>m i (L i)))
private theorem szo(i j m:ℕ)(hj:j≤ m):
  ∑b∈range m,flag 0 (b+1) i j=j:=by
 simpa only[flag,Nat.zero_le,true_and] using aid j m hj
theorem Stable.szq(p:Stable r n)(h:syr r L n)
  (hi:i≤n)(hj:j≤14447):r.value i j≤counter r n L i j:=by
 have he: ∑a∈range n,flag (a+1) 0 i j=i:=by
  simpa[flag] using aid _ _ hi
 have hf: ∑b∈range 14447,flag 0 (b+1) i j=j:=by
  exact szo i j _ hj
 unfold counter syp.value
 rw[he,hf,show flag 0 0 i j=1 by simp[flag],mul_one]
 refine add_le_add le_rfl ((p.tails h hi j).trans (add_le_add (p.aNK h hj)
  (mul_le_mul_of_nonneg_left ?_ (mul_nonneg p.z (Nat.cast_nonneg _)))))
 exact sum_le_sum_of_subset_of_nonneg (range_mono hi) fun a _ _=>by simp[flag];split<;>norm_num
theorem bbz(p:bbp m n)(a b:ℕ→ℕ)(k:ℕ):
  mean m (fun i j=> ∑t∈range k,flag (a t) (b t) i j) n =
  ∑t∈range k,m (a t) (b t):=by
 rw[syT m (fun t=>flag (a t) (b t))]
 exact sum_congr rfl (fun t _=>p.bby ..)
theorem Stable.szr(p:Stable r n)(h:syr r L n)
  (g:bbp m n):mean m r.value n≤d4M r m n L:=by
 refine(g.syS (fun i hi j hj=>p.szq h hi.le hj.le)).trans_eq ?_
 unfold counter d4M aAd
 simp only[bbF,bbH,bbz g,g.bby]
end
end
section
open ahk.Certificate
variable{r:atH}{u:Cue}{lo hi h i j a b:ℕ}
def nlH:=2*nlZ^2
structure c2O where
 c:ℕ
 u:ℕ
 v:ℕ
 t:ℕ
 z:ℕ
 y:ℕ
def Cue.dcw(u:Cue)(r:atH)(lo hi:ℕ):c2O:=
 let x:=r.x
 let y:=r.y
 let e:=nlz lo
 let d:=2*x*y-y^2
 let α:=u.slope hi+u.α
 let z:=e*(α*(d-x)+u.β*(2*y-1))
 let c:=2*e*(α*(y*88021+(x-y)*28892)+u.β*(y*u.B+28893))
 let b:=2*e*(α*d+2*u.β*y)
 let v₀:=nlH-2*e*(α*(2*x-y)+2*u.β)
 let v:=max v₀ (2*z)
 ⟨c,b,v,1,0,y⟩
def c2O.afq(d:c2O):syp:=
 ⟨d.c,(nlH:ℚ)-d.u,d.v,d.t,d.z,d.y⟩
def c2O.stop(d:c2O)(i:ℕ):=d.z*(28892-d.y*i)/d.t
def c2O.good(d:c2O)(q:baG)(p k:ℕ):Bool:=
 let n:=p*k
 decide (0<d.t∧3≤p∧p%2=1∧d.u*n≤d.c+nlH*n ∧
  (88022≤q.x*n∨28893≤q.y*n∨q.A≤n∨q.B≤n))
def ink(q:baG):ℕ→ℕ→ℕ:=bau q.x q.y q.A q.B
def syF(q:baG)(p l:ℕ)(up:Bool):ℕ:=
 if up then 2*((p-1)*ink q l 0+(p+1)*ink q (l+p) 0)
 else 4*p*ink q (l+(p+1)/2) 0
def syy(q:baG)(p l a b:ℕ):ℕ:=
 (p-2)*ink q l a+(p+2)*ink q (l+p) b+p*(ink q l b+ink q (l+p) a)
def c2O.flat(d:c2O)(q:baG)(p k:ℕ):=
 bbK k fun i=>syF q p (p*i) (decide (d.u≤nlH))
def c2O.diag(d:c2O)(q:baG)(p k:ℕ):=
 bbK k fun i=>
  let l:=p*i
  let j:=d.stop (l+p)
  syy q p l (if j=0 then 0 else d.stop l-1) (j-1)
def wall(q:baG):=6*q.A*q.B*15356474362984
def c2O.units(d:c2O)(q:baG)(p k:ℕ):=
 4*d.c*wall q+nlH*d.flat q p k +
 4*d.v*column q.A q.B 0+4*d.t*column q.A q.B (d.stop 0) +
 d.z*d.y*d.diag q p k-d.u*d.flat q p k
def nlF(lo A B cap wall:ℕ):Bool:=
 let w:=4*nlH*88021*wall
 decide (3*100000000*lo*A*B*cap+w*(16274992000*A*B+12814346*88021*lo*(A+B))
  < w*(57711357*lo*A*B))
def Cue.test(u:Cue)(r:atH)(lo hi:ℕ):Bool:=
 let q:=u.box r r.al r.bl
 let d:=u.dcw r lo hi
 u.pre r lo hi && d.good q u.step u.num &&
  nlF lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q)
def nlL(r:atH):Bool:=
 decide (251*Dual.unit≤r.rate) ||
 decide (r.x=4∧r.y=1∧r.bh≤30 ∧
  342500*(2130706433*r.bh+30100)≤r.rate*10000000) ||
 decide (3≤r.y∧0<ngn r.x r.y ∧
  402820*(2130706433*r.bh+30100)≤r.rate*10000000)
def nlD(v:a9d)(w:ℕ→ Cue)(lo hi i:ℕ):Bool:=
 let r:=v.row i
 nlL r || (w i).test r lo hi
end
section
variable{m W V:ahI}{k l n i j a b:ℕ}
variable{f:ℕ→ℚ}{l p:ℕ}
section
def syo(f:ℕ→ℚ):=Antitone (fun i=>f i-f (i+1))
theorem syo.lower(h:syo f)(i j:ℕ):
  f i+((i:ℚ)-j)*(f i-f (i+1))≤f j:=by
 rcases le_total i j with h₁|h₁
 · have hh: ∑s∈range (j-i),(f (i+s)-f (i+s+1)) ≤
     ∑_∈range (j-i),(f i-f (i+1)):=
    sum_le_sum fun s _=>h (Nat.le_add_right ..)
   rw[bav,Nat.add_sub_of_le h₁,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub h₁] at hh
   linarith only[hh]
 have hh: ∑_∈range (i-j),(f i-f (i+1)) ≤
   ∑s∈range (i-j),(f (j+s)-f (j+s+1)):=
  sum_le_sum fun s hs=>h (show j+s≤ i from by have:=mem_range.mp hs;omega)
 rw[bav,Nat.add_sub_of_le h₁,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub h₁] at hh
 linarith only[hh]
theorem syo.bGl(h:syo f)(ha:Antitone f)(hk:k≤p)
  (hh:((p:ℚ)-k)*i+(k:ℚ)*j≤(p:ℚ)*l):
  (p:ℚ)*f l≤((p:ℚ)-k)*f i+(k:ℚ)*f j:=by
 have ht:=sub_nonneg.mpr (show(k:ℚ)≤p by exact_mod_cast hk)
 have h₁:=mul_le_mul_of_nonneg_left (h.lower l i) ht
 have h₂:=mul_le_mul_of_nonneg_left (h.lower l j) (Nat.cast_nonneg (α:=ℚ) k)
 have h₃:=mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (ha (Nat.le_succ l)))
 linarith only[h₁,h₂,h₃]
theorem aAv.szx(g:aAv m)(j:ℕ):syo (fun i=>m i j):=
 fun _ _ hi=>g.horizontal hi le_rfl
theorem aAv.szy(g:aAv m)(i:ℕ):syo (m i):=
 fun _ _ hj=>g.vertical le_rfl hj
theorem aAv.cross(g:aAv m)(l p:ℕ)(h:b≤a):
  0≤ m l b+m (l+p) a-m l a-m (l+p) b:=by
 have hh: ∑k∈range p,(m (l+k) a-m (l+k+1) a) ≤
   ∑k∈range p,(m (l+k) b-m (l+k+1) b):=
  sum_le_sum fun _ _=>g.horizontal le_rfl h
 rw[bav (fun i=>m i a),bav (fun i=>m i b)] at hh
 linarith only[hh]
theorem aAv.skX(g:aAv m)(l:ℕ)(hk:k≤p)(j:ℕ):
  (p:ℚ)*m (l+k) j≤((p:ℚ)-k)*m l j+(k:ℚ)*m (l+p) j:=by
 apply(g.szx j).bGl (fun i k hi=>g.anti hi le_rfl) hk
 push_cast;exact le_of_eq (by ring)
theorem aAv.diagonal(g:aAv m)(hp:0<p)(hk:k≤p)
  (l:ℕ)(hab:b≤a)(hj:((p:ℚ)-k)*a+(k:ℚ)*b≤(p:ℚ)*j):
  4*(p:ℚ)*m (l+k) j≤4*((p:ℚ)-k)*m l a+4*(k:ℚ)*m (l+p) b +
   p*(m l b+m (l+p) a-m l a-m (l+p) b):=by
 have h₁:=g.skX l hk j
 have h₂ (i:ℕ):=(g.szy i).bGl (fun a b ha=>g.anti le_rfl ha) hk hj
 have ht:=sub_nonneg.mpr (show(k:ℚ)≤p by exact_mod_cast hk)
 have he:=mul_nonneg (sq_nonneg ((p:ℚ)-2*k)) (g.cross l p hab)
 apply le_of_mul_le_mul_left _ (show 0<(p:ℚ) by exact_mod_cast hp)
 linarith only[he,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℚ) p),
  mul_le_mul_of_nonneg_left (h₂ l) ht,mul_le_mul_of_nonneg_left (h₂ (l+p)) (Nat.cast_nonneg (α:=ℚ) k)]
end
section
theorem szj(p:ℕ):2*(∑i∈range p,((i+1:ℕ):ℚ))=(p:ℚ)*(p+1):=by
 induction p with
 | zero=>simp
 | succ p ih=>
  rw[sum_range_succ]
  push_cast at ih ⊢
  linarith only[ih]
def segment(f:ℕ→ℚ)(l p:ℕ):= ∑i∈range p,f (l+(i+1))
theorem slM(hp:0<p){a b c:ℚ}
  (hs:∀k,1≤k→k≤p→4*(p:ℚ)*f (l+k) ≤
    4*((p:ℚ)-k)*a+4*(k:ℚ)*b+p*c):
  4*segment f l p≤2*(((p:ℚ)-1)*a+(p+1)*b)+p*c:=by
 have h:=sum_le_sum (s:=range p) fun i hi=>hs (i+1) (Nat.succ_pos _) (mem_range.mp hi)
 simp only[←Finset.mul_sum,sum_add_distrib,←Finset.sum_mul,sum_sub_distrib,
  sum_const,card_range,nsmul_eq_mul] at h
 apply le_of_mul_le_mul_left _ (show(0:ℚ)<p by exact_mod_cast hp)
 unfold segment
 linarith only[h,congrArg (· * a) (szj p),congrArg (· * b) (szj p)]
theorem bbB(g:aAv m)(hp:0<p)(l:ℕ):
  4*segment (fun i=>m i 0) l p ≤
   2*(((p:ℚ)-1)*m l 0+(p+1)*m (l+p) 0):=by
 refine(slM (a:=m l 0) (b:=m (l+p) 0) (c:=0) hp ?_).trans_eq (by ring)
 intro k _ hk
 linarith only[g.skX l hk 0]
theorem syQ(h:syo f)(hp:p%2=1)(l:ℕ):
  4*p*f (l+(p+1)/2)≤4*segment f l p:=by
 let c:=l+(p+1)/2
 have hs:=sum_le_sum (s:=range p) fun i _=>h.lower c (l+(i+1))
 simp only[sum_add_distrib,←Finset.sum_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hs
 have ht:(∑i∈range p,((l+(i+1):ℕ):ℚ))=(p:ℚ)*c:=by
  have he:2*c=2*l+(p+1):=by unfold c;omega
  have he':2*(c:ℚ)=2*l+(p+1):=by exact_mod_cast he
  simp only[Nat.cast_add l,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  linarith only[szj p,congrArg (· * (p:ℚ)) he']
 rw[ht,sub_self,zero_mul,add_zero] at hs
 change 4*(p:ℚ)*f c≤_
 unfold segment
 linarith only[hs]
theorem syA(g:aAv m)(hp:0<p)(hab:b≤a){L:ℕ→ℕ}
  (hj:∀k,1≤k→k≤p→((p:ℚ)-k)*a+(k:ℚ)*b≤(p:ℚ)*L (l+k)):
  4*segment (fun i=>m i (L i)) l p ≤
   ((p:ℚ)-2)*m l a+(p+2)*m (l+p) b+p*(m l b+m (l+p) a):=by
 refine(slM (a:=m l a) (b:=m (l+p) b)
  (c:=m l b+m (l+p) a-m l a-m (l+p) b) hp ?_).trans_eq (by ring)
 intro k hk hk'
 exact g.diagonal hp hk' l hab (hj k hk hk')
theorem bbM(f:ℕ→ℚ)(p n:ℕ):
  ∑j∈range n,segment f (p*j) p=aAd (p*n) f:=by
 induction n with
 | zero=>simp[aAd]
 | succ n ih=>
  rw[sum_range_succ,ih,Nat.mul_succ,aAd,aAd,sum_range_add]
  simp only[segment,Nat.add_assoc]
end
end
section
open ahk.Certificate
variable{r:atH}{u:Cue}{lo hi h i j a b:ℕ}
variable{d:c2O}{q:baG}{l p k n:ℕ}
section
theorem c2O.aAn(h:d.good q p n=true):Stable d.afq (p*n):=by
 obtain⟨_,_,_,he,_⟩:=of_decide_eq_true h
 refine⟨Nat.cast_nonneg _,?_,Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _⟩
 have h':=Nat.cast_le (α:=ℚ) |>.mpr he
 simp only[afq,Nat.cast_mul,Nat.cast_add] at h' ⊢
 linarith only[h']
theorem c2O.szd(d:c2O):Antitone d.stop:=by
 intro i j h
 exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
  (Nat.mul_le_mul_left d.y h) _))
theorem c2O.sze(h:d.stop i≠0):d.y*i≤28892:=by
 by_contra! hh
 exact h (by simp[stop,Nat.sub_eq_zero_of_le hh.le])
theorem c2O.syP(hi:d.y*i≤28892):
  (d.t:ℚ)*d.stop i≤d.z*(28892-d.y*(i:ℚ)):=by
 have h:d.t*d.stop i≤d.z*(28892-d.y*i):=Nat.mul_div_le _ _
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr h
 rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hi,Nat.cast_mul,Nat.cast_ofNat] at hh
 exact hh
theorem c2O.fP6(d:c2O)(n:ℕ):syr d.afq d.stop n:=by
 intro i _
 by_cases h:d.stop i=0
 · exact .inl h
 exact .inr (syP (sze h))
theorem c2O.sy1(ht:0<d.t)(hi:d.y*i≤28892):
  d.z*(28892-d.y*(i:ℚ))≤(d.t:ℚ)*(d.stop i+1):=by
 have h:d.z*(28892-d.y*i)<(d.stop i+1)*d.t:=
  (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr h.le
 rw[Nat.cast_mul,Nat.cast_sub hi,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add,
  Nat.cast_one,mul_comm (d.stop i+1:ℚ)] at hh
 exact hh
theorem c2O.bGl(ht:0<d.t)(l:ℕ)(hk:k≤p):
  ((p:ℚ)-k)*((if d.stop (l+p)=0 then 0 else d.stop l-1:ℕ):ℚ) +
  (k:ℚ)*((d.stop (l+p)-1:ℕ):ℚ)≤(p:ℚ)*d.stop (l+k):=by
 by_cases h:d.stop (l+p)=0
 · simp[h];positivity
 have hp:=sze h
 have hl:=(Nat.mul_le_mul_left d.y (Nat.le_add_right l p)).trans hp
 have hs:=(Nat.mul_le_mul_left d.y (Nat.add_le_add_left hk l)).trans hp
 have ha:1≤d.stop (l+p):=Nat.pos_of_ne_zero h
 have hb:=ha.trans (d.szd (Nat.le_add_right l p))
 rw[ite_eq_right h,Nat.cast_sub hb,Nat.cast_sub ha,Nat.cast_one]
 have he:=sub_nonneg.mpr (show(k:ℚ)≤p by exact_mod_cast hk)
 have h₁:=mul_le_mul_of_nonneg_left (syP hl) he
 have h₂:=mul_le_mul_of_nonneg_left (syP hp) (Nat.cast_nonneg (α:=ℚ) k)
 have h₃:=mul_le_mul_of_nonneg_left (sy1 ht hs) (Nat.cast_nonneg (α:=ℚ) p)
 apply le_of_mul_le_mul_left _ (show 0<(d.t:ℚ) by exact_mod_cast ht)
 rw[Nat.cast_add l p] at h₂
 rw[Nat.cast_add l k] at h₃
 linarith only[h₁,h₂,h₃]
end
section
theorem c2O.nlX(h:d.good q p n=true)(g:aAv (mass q)):
  bbp (mass q) (p*n):=by
 obtain⟨_,_,_,_,hz⟩:=of_decide_eq_true h
 refine⟨g,?_,fun i j hj=>bba _ (Or.inr (Or.inl (by omega)))⟩
 intro i j hi
 have he:mass q (p*n) 0=0:=bba _ (by simpa using hz)
 exact le_antisymm ((g.anti hi (Nat.zero_le j)).trans_eq he) (g.nonneg ..)
theorem c2O.bbB(h:d.good q p n=true)(g:aAv (mass q))(l:ℕ):
  d.afq.u*(4*segment (fun i=>mass q i 0) l p) ≤
   d.afq.u*syF q p l (decide (d.u≤nlH)):=by
 obtain⟨_,hp,hp',_,_⟩:=of_decide_eq_true h
 by_cases hd:d.u≤nlH
 · have hs:0≤d.afq.u:=sub_nonneg.mpr (by exact_mod_cast hd)
   apply mul_le_mul_of_nonneg_left _ hs
   have hh:=ahm.bbB g (by omega:0<p) l
   simp only[syF,decide_eq_true hd,ite_true,Nat.cast_mul,Nat.cast_add,Nat.cast_sub
    (show 1≤p by omega),Nat.cast_one,Nat.cast_ofNat]
   exact hh
 have hs:d.afq.u≤0:=sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge hd))
 apply mul_le_mul_of_nonpos_left _ hs
 have hh:=syQ (g.szx 0) hp' l
 simp only[syF,decide_eq_false hd,Bool.false_eq_true,ite_false,Nat.cast_mul,Nat.cast_ofNat]
 exact hh
theorem c2O.stV(h:d.good q p n=true)(g:aAv (mass q)):
  d.afq.u*(4*aAd (p*n) (fun i=>mass q i 0))≤d.afq.u*d.flat q p n:=by
 have hh:=sum_le_sum (s:=range n) fun i _=>bbB h g (p*i)
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,bbM] at hh
 rw[flat,bbL,Nat.cast_sum]
 exact hh
theorem c2O.syz(h:d.good q p n=true)(g:aAv (mass q))(l:ℕ):
  4*segment (fun i=>mass q i (d.stop i)) l p ≤
   syy q p l (if d.stop (l+p)=0 then 0 else d.stop l-1) (d.stop (l+p)-1):=by
 obtain⟨ht,hp,_,_,_⟩:=of_decide_eq_true h
 have hl:d.stop (l+p)-1≤ if d.stop (l+p)=0 then 0 else d.stop l-1:=by
  have he:=d.szd (Nat.le_add_right l p)
  split<;>omega
 have hh:=syA (L:=d.stop) (l:=l) g (by omega:0<p) hl
  (fun k _ hk=>bGl ht l hk)
 rw[syy]
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 2≤p by omega),Nat.cast_ofNat]
 exact hh
theorem c2O.diag_sum(h:d.good q p n=true)(g:aAv (mass q)):
  4*aAd (p*n) (fun i=>mass q i (d.stop i))≤d.diag q p n:=by
 rw[diag,bbL,Nat.cast_sum,←bbM,Finset.mul_sum]
 exact sum_le_sum fun i _=>syz h g (p*i)
end
section
theorem nlU(a b:ℕ):(a:ℚ)-b≤((a-b:ℕ):ℚ):=by
 rcases le_total a b with h|h
 · exact(sub_nonpos.mpr (Nat.cast_le.mpr h)).trans (Nat.cast_nonneg _)
 rw[Nat.cast_sub h]
theorem c2O.nlT(h:d.good q p n=true)(g:aAv (mass q)):
  4*mean (mass q) d.afq.value (p*n)≤d.units q p n:=by
 have hm:=(aAn h).szr (d.fP6 _) (nlX h g)
 have hi:=stV h g
 have hj:=mul_le_mul_of_nonneg_left (diag_sum h g)
  (show(0:ℚ)≤d.z*(d.y:ℚ) by positivity)
 unfold units
 apply le_trans _ (nlU _ _)
 refine(mul_le_mul_of_nonneg_left hm (by norm_num:(0:ℚ)≤4)).trans ?_
 rw[d4M,syD,bbx,syC]
 unfold wall
 simp only[afq,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hi ⊢
 linarith only[hi,hj]
end
section
def Cue.origin(u:Cue)(r:atH)(lo hi:ℕ):=
 2*nlz lo*((u.slope hi+u.α)*(r.y*88021+(r.x-r.y)*28892)+u.β*(r.y*u.B+28893))
def Cue.azV(u:Cue)(r:atH)(lo hi:ℕ):=
 2*nlz lo*((u.slope hi+u.α)*(2*r.x*r.y-r.y^2)+2*u.β*r.y)
def Cue.vert(u:Cue)(r:atH)(lo hi:ℕ):=
 2*nlz lo*((u.slope hi+u.α)*(2*r.x-r.y)+2*u.β)
def Cue.aau(u:Cue)(r:atH)(lo hi:ℕ):=
 nlz lo*((u.slope hi+u.α)*(2*r.x*r.y-r.y^2-r.x)+u.β*(2*r.y-1))
theorem nlx{x y:ℕ}(hy:0<y)(hxy:y≤x):y^2+x≤2*x*y:=by
 nlinarith only[Nat.mul_le_mul_right y hxy,Nat.mul_le_mul_left x hy]
theorem Cue.line(u:Cue)(lo hi a b i j τ:ℕ)(hy:0<r.y)(hxy:r.y≤r.x):
  (nlH:ℚ)*aDf (u.tangent lo hi) (u.box r a b) i j τ =
   u.origin r lo hi+((nlH:ℚ)-u.azV r lo hi)*i +
   ((nlH:ℚ)-u.vert r lo hi)*j+2*u.aau r lo hi*((τ:ℚ)-j):=by
 have h₀:=nlx hy hxy
 have h₁:r.y^2≤2*r.x*r.y:=by omega
 have h₂:r.x≤2*r.x*r.y-r.y^2:=by omega
 have h₃:r.y≤2*r.x:=by omega
 have h₄:1≤2*r.y:=by omega
 unfold origin azV vert aau nlH
 simp only[tangent,aDf,box,rat,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_sub h₁,
  Nat.cast_sub h₂,Nat.cast_sub h₃,Nat.cast_sub h₄,Nat.cast_sub hxy,Nat.cast_one,Nat.cast_ofNat]
 have hs:(nlZ:ℚ)≠0:=by norm_num[nlZ]
 field_simp
 ring
end
section
theorem nlW(a b c z y i j τ:ℕ)(hj:j≤τ):
  let v:=max (nlH-c) (2*z)
  let d:c2O:=⟨a,b,v,1,0,y⟩
  (a:ℚ)+((nlH:ℚ)-b)*i+((nlH:ℚ)-c)*j+(2*(z:ℚ))*((τ:ℚ)-j)
    ≤ d.afq.value i τ:=by
 intro v d
 have ha:(nlH:ℚ)-c≤v:=
  (nlU _ _).trans (by exact_mod_cast (le_max_left (nlH-c) (2*z)))
 have hb:2*(z:ℚ)≤v:=by exact_mod_cast (le_max_right (nlH-c) (2*z))
 have hc:(j:ℚ)≤τ:=by exact_mod_cast hj
 have htail:0≤d.afq.tail i τ:=le_max_left ..
 have hv:((nlH:ℚ)-c)*j+2*(z:ℚ)*((τ:ℚ)-j)≤v*(τ:ℚ):=by
  linarith only[mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℚ) j),
   mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hc)]
 change _≤(a:ℚ)+((nlH:ℚ)-b)*i+(v:ℚ)*τ+d.afq.tail i τ
 linarith only[hv,htail]
theorem Cue.arh(u:Cue)(lo hi a b i j τ:ℕ)(hj:j≤τ)(hy:0<r.y)(hxy:r.y≤r.x):
  (nlH:ℚ)*aDf (u.tangent lo hi) (u.box r a b) i j τ ≤
   (u.dcw r lo hi).afq.value i τ:=by
 rw[u.line lo hi a b i j τ hy hxy]
 exact nlW (u.origin r lo hi) (u.azV r lo hi) (u.vert r lo hi)
  (u.aau r lo hi) r.y i j τ hj
end
section
def density(h a b:ℕ):ℚ:=
 57711357/100000000-162749920/(1000000*h) -
  (12814346/100000000)*(88021/a+88021/b)
theorem nlJ{A B c w:ℕ}(hl:0<lo)(ha:0<A)(hb:0<B)
  (hc:nlF lo A B c w=true):
  3*(c:ℚ)<4*nlH*88021*(w:ℚ)*density lo A B:=by
 have hx:=Nat.cast_lt (α:=ℚ) |>.mpr (of_decide_eq_true hc)
 push_cast at hx
 unfold density
 have hl':0<(lo:ℚ):=by exact_mod_cast hl
 have ha':0<(A:ℚ):=by exact_mod_cast ha
 have hb':0<(B:ℚ):=by exact_mod_cast hb
 field_simp
 linarith only[hx]
theorem nlK{A B:ℕ}(hl:0<lo)(ha:0<A)(hb:0<B)
  (hh:lo≤h)(ha':A≤a)(hb':B≤b):density lo A B≤density h a b:=by
 refine sub_le_sub (sub_le_sub le_rfl ?_) (mul_le_mul_of_nonneg_left
  (add_le_add ?_ ?_) (by norm_num))
 · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by norm_num))
 · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast ha')
 exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hb')
theorem nlI:0<(nlH:ℚ):=by norm_num[nlH,nlZ]
theorem c2O.aBj{a b:ℕ}
  (he:d.good q p n=true)(hg:aAv (mass q))
  (hl:0<lo)(ha:0<a)(hb:0<b)
  (hc:nlF lo a b (d.units q p n) (wall q)=true)
  (htt:lo≤h)(ha':a≤q.a*q.A)(hb':b≤q.b*q.B):
  mean (mass q) (fun i j=>(3*h:ℚ)/nlH*d.afq.value i j) (p*n) <
   density h (q.a*q.A) (q.b*q.B)*h*88021*wall q:=by
 have hh:=nlJ hl ha hb hc
 have hm:=d.nlT he hg
 have ht:=nlK hl ha hb htt ha' hb'
 have hw:=mul_le_mul_of_nonneg_left ht
  (show 0≤(4:ℚ)*nlH*88021*wall q by positivity)
 have hf:3*mean (mass q) d.afq.value (p*n) <
   (nlH:ℚ)*88021*wall q*density h (q.a*q.A) (q.b*q.B):=by
  linarith only[hh,hm,hw]
 rw[bbH,div_mul_eq_mul_div]
 apply(div_lt_iff₀ nlI).mpr
 linarith only[mul_lt_mul_of_pos_left hf (show 0<(h:ℚ) by exact_mod_cast hl.trans_le htt)]
end
end
end
section
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}
variable{m W:ahI}{k:ℕ}
theorem Law.syZ(p:Law F J N D G)(l:baC P F d)
  (hu:U≤bin (dRf F A B) 0 0)
  (hg:aAv (mass (dRf F A B)))(hw:Monotone (W i))
  (ho:∀Q∈bbj U F i, ¬F∣Q→(n+1:ℚ)≤W i ((vertical F Q).natDegree)):
  6*((finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1))) ≤
   aKV (mass (dRf F A B)) W n i*bbf F*bbg F:=by
 obtain⟨k,hk,hg'⟩:∃k,(k=14447∨(n+1:ℚ)≤W i k) ∧
   ∀Q∈bbj U F i, ¬F∣Q→k≤(vertical F Q).natDegree:=by
  by_cases hx:∃k,(n+1:ℚ)≤W i k
  · exact⟨Nat.find hx,Or.inr (Nat.find_spec hx),fun Q hQ hn=>Nat.find_min' hx (ho Q hQ hn)⟩
  exact⟨14447,Or.inl rfl,fun Q hQ hn=>(hx ⟨_,ho Q hQ hn⟩).elim⟩
 let q:=dRf F A B
 have hh:6*((finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1))) ≤
   6*(finrank Ω (bin q i k):ℚ)-6*(finrank Ω (bin q (i+1) k):ℚ):=by
  have h:=Nat.cast_le (α:=ℚ) |>.mpr (p.szi l hu hg')
  rw[Nat.cast_add,Nat.cast_add] at h
  change _≤6*(finrank Ω (bin (dRf F A B) i k):ℚ)-6*(finrank Ω (bin (dRf F A B) (i+1) k):ℚ)
  linarith only[h]
 rw[bcu,bcu,←sub_mul,←sub_mul] at hh
 exact hh.trans (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (syY hg hw hk) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
theorem Law.syX(p:Law F J N D G)(l:baC P F d)
  (hu:U≤bin (dRf F A B) 0 0)
  (hg:aAv (mass (dRf F A B)))(hw:∀i<k,Monotone (W i))
  (ht:mass (dRf F A B) k 0=0)
  (ho:∀i<k, ∀Q∈bbj U F i, ¬F∣Q→(n+1:ℚ)≤W i ((vertical F Q).natDegree)):
  6*(finrank Ω U:ℚ)≤(∑i∈range k,aKV (mass (dRf F A B)) W n i)*bbf F*bbg F:=by
 have hr:=sum_le_sum (s:=range k) (fun i hi=>p.syZ l hu hg
  (hw i (mem_range.mp hi)) (ho i (mem_range.mp hi)))
 have h₁:=bcu (dRf F A B) k 0
 rw[ht,zero_mul,zero_mul] at h₁
 have hn:=Nat.cast_le (α:=ℚ) |>.mpr (Submodule.finrank_mono (d4V l hu k))
 have hz:(finrank Ω (bbj U F k):ℚ)=0:=
  le_antisymm (by linarith only[h₁,hn]) (Nat.cast_nonneg _)
 let f (j:ℕ):=(finrank Ω (bbj U F j):ℚ)
 have hb:=bav f 0 k
 have hzx27:f k=0:=hz
 have hf:f 0=(finrank Ω U:ℚ):=by unfold f;rw[d4W]
 simp only[zero_add,hzx27,hf,sub_zero] at hb
 rw[←Finset.mul_sum,←Finset.sum_mul,←Finset.sum_mul] at hr
 rw[←hb]
 exact hr
theorem Law.integrate(p:Law F J N D G)(l:baC P F d)
  (ha:0<bbf F)(hb:0<bbg F){V:ℕ→ System}
  (hu:∀n,V n≤bin (dRf F A B) 0 0)
  (hw:∀i<k,Monotone (W i))(hw':∀i<k, ∀j,0≤W i j)
  (ht:mass (dRf F A B) k 0=0)
  (ho:∀n, ∀i<k, ∀Q∈bbj (V n) F i, ¬F∣Q →
   (n+1:ℚ)≤W i ((vertical F Q).natDegree))(t:ℕ):
  6*(∑n∈range t,(finrank Ω (V n):ℚ))≤ mean (mass (dRf F A B)) W k*bbf F*bbg F:=by
 have hg:=nlS (A:=A) (B:=B) l ha hb
 rw[Finset.mul_sum]
 refine(sum_le_sum (s:=range t) (fun n _=>p.syX l (hu n) hg hw ht (ho n))).trans ?_
 rw[←Finset.sum_mul,←Finset.sum_mul]
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
  (nyg hg hw') (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
end
section
open Finset
open scoped Classical
open ahk.Certificate
variable{r:atH}{u:Cue}{lo hi h i j a b:ℕ}
open baw baw.baA baw.avW abk.Geometry Flow baE Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{P:Ideal R}{F J D N:R}{G:Root F}{H:Raw}{A B n:ℕ}
variable{g:a5j}{s:K}{t Γ:Finset K}{q:baG}{d:c2O}
theorem nlP(ha:0<q.a*q.A)(hb:0<q.b*q.B)(n:ℕ):
  aAM g s t h (q.a*q.A) (q.b*q.B) n≤bin q 0 0:=by
 intro Q hQ
 apply bbc.mpr
 intro e he
 have hb':=nl1 slots ![q.a*q.A-1,q.b*q.B-1] (f2w g s t)
  (f2t (47294+h) (3*h)) (n+1) hQ
 rw[ba8,MvPolynomial.mem_restrictSupport_iff] at hb'
 obtain⟨hx,hy,hs⟩:=hb' he
 have hs₀:e 3≤q.a*q.A-1:=hs 0
 have hs₁:e 4≤q.b*q.B-1:=hs 1
 simp only[allowed,Nat.mul_zero,Nat.add_zero]
 exact⟨hx,hy,by omega,by omega⟩
def nlO(g:a5j)(s:K)(t:Finset K)(h:ℕ)(q:baG):=
 ∑n∈range (d20 h),(finrank Ω (aAM g s t h (q.a*q.A) (q.b*q.B) n):ℚ)
theorem nlQ(sp:nk3)(pk:Packet g s t h)(hl:980≤h)(hh:h≤5433)
  (ha:0<q.a*q.A)(ha':q.a*q.A<bb9)
  (hb:0<q.b*q.B)(hb':q.b*q.B<bb9):
  density h (q.a*q.A) (q.b*q.B)*h*88021*wall q*q.a*q.b≤6*nlO g s t h q:=by
 have he:=sp pk hl hh ha ha' hb hb'
 change density h (q.a*q.A) (q.b*q.B)*(h*88021)*(((q.a*q.A:ℕ):ℚ)*((q.b*q.B:ℕ):ℚ)*15356474362984)
  ≤ nlO g s t h q at he
 refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (by norm_num:(0:ℚ)≤6))
 unfold wall
 simp only[Nat.cast_mul,Nat.cast_ofNat]
 ring
def load(d:c2O)(h:ℕ):ahI:=fun i j=>(3*h:ℚ)/nlH*d.afq.value i j
theorem Law.nlR(p:Law F J N D G)(l:baC P F 1)
  (ha:0<bbf F)(hb:0<bbg F)(hA:0<A)(hB:0<B)
  (hd:d.good (dRf F A B) u.step u.num=true)
  (hu:∀n i, ∀Q∈bbj (aAM g s t h (bbf F*A) (bbg F*B) n) F i,
    ¬ F∣Q→(n+1:ℚ)≤load d h i ((vertical F Q).natDegree)):
  6*nlO g s t h (dRf F A B) ≤
   mean (mass (dRf F A B)) (load d h) (u.step*u.num)*bbf F*bbg F:=by
 have he:=c2O.aAn hd
 have hh:=c2O.nlX hd (nlS l ha hb)
 have hn:(0:ℚ)≤(3*h:ℚ)/nlH:=div_nonneg (by positivity) nlI.le
 exact p.integrate l ha hb (nlP (q:=dRf F A B) (Nat.mul_pos ha hA) (Nat.mul_pos hb hB))
  (fun i _ j k hj=>mul_le_mul_of_nonneg_left (he.mono i hj) hn)
  (fun i hi j=>mul_nonneg hn (he.nonneg hi.le j))
  (hh.right _ 0 le_rfl) (fun n i _=>hu n i) (d20 h)
end
end ahk.Geo.ahm
end
end
section
namespace ahk.Certificate.a9e
namespace f8Q
def V:ℚ:=92151602049024/682029720077824
def A:ℚ:=3120000/88024
def B:ℚ:=276800/88024
def H:ℚ:=20*A*B*V
def scale:ℚ:=1000000000000000
def p:ℚ:=2130706433
def start:ℚ:=215/100000
def mid:ℚ:=9/1000
def last:ℚ:=45/100000
def mdH:ℚ:=1673/10000
structure Frame where
 mass:ℚ
 slope:ℚ
 gate:ℚ
 stop:ℚ
 upper:ℚ
def nU6(M E:ℕ)(i j:Bin):Frame:=
 ⟨value (M-1),E/1000,value (j.gap+215100),value i.stop,i.hi/200⟩
namespace Frame
variable(d:Frame)
def cut:=d.gate-1/1000000
def aax(x:ℚ):=mdH/(d.mass-d.gate+mdH*(d.gate-x))
def points:=H*d.slope^3/(last*start*mid*d.cut)/scale
def avr:=H*d.slope^2*710000000/(d.cut-last)/scale
def j:=max d.points (2*d.avr)
def coeff:=max 371882391 (6700000*d.slope)
def qsZ:=d.j*(d.mass-d.gate)/d.mass
def aK5:=max (d.coeff*H*d.slope/scale/(d.gate-d.stop))
  ((95/100-d.qsZ)*(d.mass-d.stop)/(d.mass-d.gate))
def qs5:=d.aK5*(d.mass-d.gate)/(d.mass-d.stop)
def pay:=d.qsZ+d.qs5
def four(b:ℚ):ℚ:=(392000*(p*b+30100)+296000000000)/scale
def trim:=max (617/1000) (max (four 5-2373/1000*d.pay) (four 4-2055/1000*d.pay))
def left:=d.upper*4*B*V*d.slope^2/(mid-start)
def right:=d.upper*4*A*V*d.slope^2/(mid-start)
def qs6:=H*d.slope^3*d.aax start/((mid-start)*(d.cut-start))
def lines:=H*d.slope^3*d.aax last/((start-last)*(mid-last)*(d.cut-last))
def rate:=max 14175 (16/10000*(d.qs6/p)^2*scale/p)
def extra:=max 0 (14860000000-(mid-start)*scale/(4*B*V*d.slope^2))*d.left
def qs0:=(29300000*d.right+d.rate*d.qs6+d.extra)/scale
def nYh:ℚ:=if d.slope=14875/1000 then 965/1000 else 940/1000
def aav:=d.j*d.aax 0+d.aK5*d.aax d.stop+d.trim+d.qs0+(d.nYh+33/1000)
def safe(cost:ℕ):Prop:=
 0<d.slope∧d.slope≤20∧mid<d.stop∧d.stop<d.cut∧d.gate<d.mass ∧
 95/100≤d.pay∧d.left≤3160590∧d.right≤35650000 ∧
 d.qs6≤11*p∧61/10*d.lines≤33/1000*scale ∧
 (cost:ℚ)/10000000000000000+d.aav<26494/100
instance (cost:ℕ):Decidable (d.safe cost):=by unfold safe;infer_instance
end Frame
end f8Q
end ahk.Certificate.a9e
namespace ahk.Certificate.a9e.f8Q
def dLS(M E:ℕ)(cost:Bin→ℕ)(l:List Bin):=
 l.all fun i=>l.all fun j=>
  if i.lo=j.lo∨i.hi=j.lo then decide ((nU6 M E i j).safe (cost i)) else true
theorem dLS.safe{M E:ℕ}{cost:Bin→ℕ}{l:List Bin}
  (ok:dLS M E cost l=true){i j:Bin}(hi:i∈l)(hj:j∈l)
  (aih:i=j∨i.hi=j.lo):
  (nU6 M E i j).safe (cost i):=by
 have h:=List.all_eq_true.mp (List.all_eq_true.mp ok i hi) j hj
 have he:i.lo=j.lo∨i.hi=j.lo:=aih.imp (fun h=>congrArg Bin.lo h) id
 simpa only[ite_eq_left he,decide_eq_true_eq] using h
def aQ9:ℕ→ List Bin
 | 0=>[]
 | 1=>j1N::j11
 | 2=>j2s::j2E
 | 3=>j21::j3f
 | 4=>j3G::f9B
 | _=>[]
def qs1(i:Bin):ℕ:=
 if i.lo=0 then 1900709614484941729 else
 if i.lo=1900 then 2168009658641072340 else
 if i.lo=3000 then 2348088376808221344 else
 if i.lo=3900 then 2474769109274653100 else
 if i.lo=4500 then 2523553097143623508 else
 if i.lo=4830 then 2536225156429050356 else
 if i.lo=5080 then 2525828433547881501 else
 if i.lo=5250 then 2528975425424893941 else
 if i.lo=5380 then 2537978417285935867 else
 if i.lo=5480 then 2527179010991181037 else
 if i.lo=5570 then 2535504213290731965 else
 if i.lo=5650 then 2541378875190387715 else
 if i.lo=5720 then 2536999002616422410 else
 if i.lo=5780 then 2540229188360534195 else
 if i.lo=5830 then 2537846459044870200 else
 if i.lo=5870 then 2540265583043564607 else
 if i.lo=5910 then 2536495532948798543 else
 if i.lo=5940 then 2539480068860953227 else
 if i.lo=5970 then 2538644362130120267 else
 if i.lo=5987 then 2538917025011845084 else
 if i.lo=6004 then 2539625695865883193 else
 if i.lo=6021 then 2541709898774819058 else
 if i.lo=6038 then 2542690319871076157 else
 if i.lo=6055 then 2543160376664974468 else
 if i.lo=6072 then 2544458793957595582 else
 if i.lo=6089 then 2545490922815341072 else
 if i.lo=6106 then 2535776277309535697 else
 if i.lo=6123 then 2536749302658292205 else
 if i.lo=6140 then 2538375293998572271 else
 if i.lo=6160 then 2540252535330562591 else
 if i.lo=6190 then 2542445057048082906 else
 if i.lo=6220 then 2542906685854269299 else
 if i.lo=6250 then 2543366398643218044 else
 if i.lo=6280 then 2542465305802457542 else
 if i.lo=6300 then 2541092694863517938 else
 if i.lo=6320 then 2542244693885320835 else
 if i.lo=6340 then 2543343713344814969 else
 if i.lo=6360 then 2542718662789393170 else
 if i.lo=6380 then 2543747434222878610 else
 if i.lo=6400 then 2543615490662789342 else
 if i.lo=6420 then 2544515802008730100 else
 if i.lo=6440 then 2544549120216460983 else
 if i.lo=6460 then 2544873746549516054 else
 if i.lo=6480 then 2545171479492927022 else
 if i.lo=6500 then 2539513336338939446 else
 if i.lo=6520 then 2540331708791365913 else
 if i.lo=6545 then 2539365769773241971 else
 if i.lo=6570 then 2535900137478704832 else
 if i.lo=6600 then 2534656616180969696 else
 if i.lo=6630 then 2532401925997209347 else
 if i.lo=6660 then 2522038118514146323 else
 if i.lo=6700 then 2530490924737926858 else
 if i.lo=6760 then 2535007496399450179 else
 if i.lo=6820 then 2538511770858357517 else
 if i.lo=6880 then 2540654475976279180 else
 if i.lo=6920 then 2541305668315316956 else
 if i.lo=6960 then 2545048875893549552 else
 if i.lo=7000 then 2487610185011470853 else
 if i.lo=7100 then 2496479402448435613 else
 if i.lo=7250 then 2462472673897816042 else
 if i.lo=7500 then 2364225381958846645 else
 if i.lo=7800 then 1724058945992075257 else
 0
theorem gam:dLS 11912438 15959 qs1 (aQ9 0)=true :=Kq
def qs2(i:Bin):ℕ:=
 if i.lo=0 then 1909110305197872769 else
 if i.lo=2500 then 2156042963403686527 else
 if i.lo=3700 then 2310320847954496948 else
 if i.lo=4500 then 2372091339420444358 else
 if i.lo=5000 then 2403947454323119289 else
 if i.lo=5400 then 2402474646962995505 else
 if i.lo=5700 then 2405879433240781472 else
 if i.lo=6000 then 2398495011855641820 else
 if i.lo=6300 then 2397525970506952728 else
 if i.lo=6600 then 2319787218238301920 else
 if i.lo=6900 then 2245029817749626123 else
 if i.lo=7200 then 2009665261617661813 else
 if i.lo=7500 then 1481617363927935696 else
 0
theorem f9w:dLS 12176043 16374 qs2 (aQ9 1)=true :=Kq
def qs3(i:Bin):ℕ:=
 if i.lo=0 then 1842627100059691351 else
 if i.lo=2500 then 2078455215687879894 else
 if i.lo=3700 then 2248651101061952839 else
 if i.lo=4500 then 2297966204331004447 else
 if i.lo=5000 then 2278185559406416464 else
 if i.lo=5400 then 2294855251742144287 else
 if i.lo=5700 then 2254719401002332061 else
 if i.lo=6000 then 2211716989204689778 else
 if i.lo=6300 then 2160905767785586607 else
 if i.lo=6600 then 1930326770017870040 else
 if i.lo=6900 then 1553420301631764880 else
 0
theorem f9x:dLS 12559854 17484 qs3 (aQ9 2)=true :=Kq
def qs4(i:Bin):ℕ:=
 if i.lo=0 then 1943336112980918697 else
 if i.lo=2500 then 2189487287297946772 else
 if i.lo=3700 then 2321950490927330345 else
 if i.lo=4500 then 2397170595186930660 else
 if i.lo=5000 then 2451560019122768708 else
 if i.lo=5400 then 2430324965106989970 else
 if i.lo=5700 then 2430143891890804236 else
 if i.lo=6000 then 2436938466125136041 else
 if i.lo=6300 then 2427119539348004027 else
 if i.lo=6600 then 2362088696274946081 else
 if i.lo=6900 then 2290424131457790329 else
 if i.lo=7200 then 2171220079227773515 else
 if i.lo=7500 then 1434321727370460064 else
 0
theorem f9y:dLS 12113000 16095 qs4 (aQ9 3)=true :=Kq
def m69(_:Bin):ℕ:=2537474575885438349
theorem f9z:dLS 13706000 10751 m69 (aQ9 4)=true :=Kq
def agx(k:ℕ):Bin→ℕ:=
 match k with
 | 0=>qs1
 | 1=>qs2
 | 2=>qs3
 | 3=>qs4
 | _=>m69
end ahk.Certificate.a9e.f8Q
namespace ahk.Certificate.a9e
open Finset ahk.Dual
namespace a9c
def coord(j:ℕ)(r:Entry):ℚ:=match j with
 | 0=>r.g
 | 1=>r.h
 | 2=>r.H
 | _=>r.J
namespace Lot
def pay(a:Lot)(r:Entry):=coord a.anp r*max 0 (value a.stop-r.t)
def agx(a:Lot):=
 a.weight*(if a.steps=0 then (a.denom+99999999)/100000000 else 100000000)
variable{ι:Type*}{I:Finset ι}{r:ι→Entry}{a:Lot}
def Full(a:Lot)(I:Finset ι)(r:ι→Entry):Prop:=
 (∀i∈I,0≤a.pay (r i))∧(∑i∈I,a.pay (r i))≤budget a.denom
/-- Strict rounding lets us charge at most m units, even at equality in the moment bound. -/
theorem split(ha:a.Full I r)(u:ι→ℕ)
  (h:∀i∈I,0<u i→(u i:ℚ)*budget a.denom<((a.steps:ℚ)+1)*a.pay (r i)):
  ∑i∈I,u i≤a.steps:=by
 by_contra! bad
 obtain⟨i,hi,hi'⟩:∃i∈I,0<u i:=by
  by_contra! hz
  rw[sum_eq_zero (fun j hj=>Nat.eq_zero_of_le_zero (hz j hj))] at bad
  omega
 have lt:(∑i∈I,(u i:ℚ)*budget a.denom) <
   ∑i∈I,((a.steps:ℚ)+1)*a.pay (r i):=by
  apply sum_lt_sum _ ⟨i,hi,h i hi hi'⟩
  intro j hj
  by_cases hu:0<u j
  · exact(h j hj hu).le
  rw[show u j=0 by omega,Nat.cast_zero,zero_mul]
  exact mul_nonneg (by positivity) (ha.1 j hj)
 rw[←sum_mul,←Nat.cast_sum,←mul_sum] at lt
 have hu:(a.steps:ℚ)+1≤(∑i∈I,u i:ℕ):=by exact_mod_cast bad
 apply lt.not_ge
 exact le_trans (mul_le_mul_of_nonneg_left ha.2 (by positivity))
  (mul_le_mul_of_nonneg_right hu (by unfold budget;positivity))
def units(a:Lot)(r:Entry):ℕ:=
 min a.steps (⌈(((a.steps:ℚ)+1)*a.pay r/budget a.denom)⌉₊ - 1)
def collect(a:Lot)(r:Entry):ℚ:=
 if a.steps=0 then value a.weight*a.pay r else value a.weight*a.units r/a.steps
theorem nkh(hd:0<a.denom){i:Entry}{n:ℕ}(hn:n≤a.steps)
  (h:(n:ℚ)*budget a.denom<((a.steps:ℚ)+1)*a.pay i):n≤a.units i:=by
 unfold units
 refine le_min hn (Nat.le_sub_one_of_lt ?_)
 exact Nat.lt_ceil.mpr ((lt_div_iff₀ (by unfold budget;positivity:0<budget a.denom)).mpr h)
theorem total(ha:a.Full I r)(hd:0<a.denom):
  ∑i∈I,a.collect (r i)≤budget a.agx:=by
 unfold collect agx
 by_cases h:a.steps=0
 · simp only[h,ite_true,←mul_sum]
   refine le_trans (mul_le_mul_of_nonneg_left ha.2 (Dual.gcn _)) ?_
   have hceil:a.denom≤(a.denom+99999999)/100000000*100000000:=by omega
   have hq:=Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left a.weight hceil)
   unfold value rat budget
   push_cast at hq ⊢
   linarith only[hq]
 simp only[h,ite_false,←sum_div,←mul_sum,←Nat.cast_sum]
 have hu: ∑i∈I,a.units (r i)≤a.steps:=by
  apply split ha
  intro i _ hi
  have hlt:a.units (r i) < ⌈(((a.steps:ℚ)+1)*a.pay (r i)/budget a.denom)⌉₊ := by
   unfold units at *
   omega
  exact(lt_div_iff₀ (by unfold budget;positivity:0<budget a.denom)).mp (Nat.lt_ceil.mp hlt)
 apply(div_le_iff₀ (by positivity:(0:ℚ)<a.steps)).mpr
 have hq:=Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left a.weight hu)
 unfold value rat budget
 push_cast at hq ⊢
 linarith only[hq]
end Lot
end a9c
end ahk.Certificate.a9e
namespace ahk.Certificate.a9e.a9c
section
open Finset ahk.Dual
namespace Scheme
variable{ι:Type*}{I:Finset ι}{r:ι→Entry}{s:Scheme}
def agx(s:Scheme)(upper:ℕ):=
 s.main*upper*500000+(s.fE9.map Lot.agx).sum
def charge(s:Scheme)(r:Entry):=
 value s.main*r.Q+(s.fE9.map (fun a=>a.collect r)).sum
def valid(s:Scheme)(upper limit:ℕ):Bool:=
 decide (s.agx upper=limit) && s.fE9.all (fun a=>decide (0<a.denom))
def Covers(s:Scheme)(I:Finset ι)(r:ι→Entry):Prop:=
 (∀a∈s.fE9,a.Full I r)∧ ∀i∈I,(r i).N≤ s.charge (r i)
theorem qs7{l:List Lot}
  (h:∀a∈l,a.Full I r)(hd:∀a∈l,0<a.denom):
  ∑i∈I,(l.map (fun a=>a.collect (r i))).sum≤budget (l.map Lot.agx).sum:=by
 induction l with
 | nil=>simp[budget]
 | cons a l ih=>
  simp only[List.map_cons,List.sum_cons,sum_add_distrib]
  rw[show budget (a.agx+(l.map Lot.agx).sum) =
   budget a.agx+budget (l.map Lot.agx).sum by unfold budget;push_cast;ring]
  exact add_le_add (Lot.total (h a (by simp)) (hd a (by simp)))
   (ih (fun x hx=>h x (List.mem_cons_of_mem _ hx)) (fun x hx=>hd x (List.mem_cons_of_mem _ hx)))
theorem total{upper limit:ℕ}(hs:s.valid upper limit=true)(hc:s.Covers I r)
  (hq:(∑i∈I,(r i).Q)≤rat 200 upper):
  ∑i∈I,(r i).N≤budget limit:=by
 simp only[valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
 rw[←hs.1,agx]
 apply le_trans (sum_le_sum hc.2)
 unfold charge
 rw[sum_add_distrib,←mul_sum]
 refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hq (Dual.gcn s.main))
  (qs7 hc.1 hs.2)) ?_
 unfold budget value rat
 push_cast
 exact le_of_eq (by ring)
theorem below{i j:Bin}{limit M E:ℕ}(hs:s.valid i.hi limit=true)
  (hc:s.Covers I r)(hq:(∑a∈I,(r a).Q)≤rat 200 i.hi)
  (hf:(f8Q.nU6 M E i j).safe limit)
  {card:ℕ}(he:(card:ℚ)/f8Q.scale ≤
    (∑a∈I,(r a).N)+(f8Q.nU6 M E i j).aav):
  card<264940000000000000:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,hb⟩:=hf
 have hu:=total hs hc hq
 apply(Nat.cast_lt (α:=ℚ)).mp
 unfold budget at hu
 unfold f8Q.scale at he
 push_cast
 linarith only[he,hu,hb]
end Scheme
end
section
open f8Q
def qsU(b:Bin):Scheme:=
 if b.lo=0 then pPZ else
 if b.lo=1900 then pP0 else
 if b.lo=3000 then pQb else
 if b.lo=3900 then pQm else
 if b.lo=4500 then pQx else
 if b.lo=4830 then pQI else
 if b.lo=5080 then pQT else
 if b.lo=5250 then pQW else
 if b.lo=5380 then pQX else
 if b.lo=5480 then pQY else
 if b.lo=5570 then pP1 else
 if b.lo=5650 then pP2 else
 if b.lo=5720 then pP3 else
 if b.lo=5780 then pP4 else
 if b.lo=5830 then pP5 else
 if b.lo=5870 then pP6 else
 if b.lo=5910 then pP7 else
 if b.lo=5940 then pP8 else
 if b.lo=5970 then pP9 else
 if b.lo=5987 then pQa else
 if b.lo=6004 then pQc else
 if b.lo=6021 then pQd else
 if b.lo=6038 then pQe else
 if b.lo=6055 then pQf else
 if b.lo=6072 then pQg else
 if b.lo=6089 then pQh else
 if b.lo=6106 then pQi else
 if b.lo=6123 then pQj else
 if b.lo=6140 then pQk else
 if b.lo=6160 then pQl else
 if b.lo=6190 then pQn else
 if b.lo=6220 then pQo else
 if b.lo=6250 then pQp else
 if b.lo=6280 then pQq else
 if b.lo=6300 then pQr else
 if b.lo=6320 then pQs else
 if b.lo=6340 then pQt else
 if b.lo=6360 then pQu else
 if b.lo=6380 then pQv else
 if b.lo=6400 then pQw else
 if b.lo=6420 then pQy else
 if b.lo=6440 then pQz else
 if b.lo=6460 then pQA else
 if b.lo=6480 then pQB else
 if b.lo=6500 then pQC else
 if b.lo=6520 then pQD else
 if b.lo=6545 then pQE else
 if b.lo=6570 then pQF else
 if b.lo=6600 then pQG else
 if b.lo=6630 then pQH else
 if b.lo=6660 then pQJ else
 if b.lo=6700 then pQK else
 if b.lo=6760 then pQL else
 if b.lo=6820 then pQM else
 if b.lo=6880 then pQN else
 if b.lo=6920 then pQO else
 if b.lo=6960 then pQP else
 if b.lo=7000 then pQQ else
 if b.lo=7100 then pQR else
 if b.lo=7250 then pQS else
 if b.lo=7500 then pQU else
 if b.lo=7800 then pQV else
 ⟨0,[]⟩
def qsV(b:Bin):Scheme:=
 if b.lo=0 then pQZ else
 if b.lo=2500 then pQ0 else
 if b.lo=3700 then pQ4 else
 if b.lo=4500 then pQ5 else
 if b.lo=5000 then pQ6 else
 if b.lo=5400 then pQ7 else
 if b.lo=5700 then pQ8 else
 if b.lo=6000 then pQ9 else
 if b.lo=6300 then pRa else
 if b.lo=6600 then pRb else
 if b.lo=6900 then pQ1 else
 if b.lo=7200 then pQ2 else
 if b.lo=7500 then pQ3 else
 ⟨0,[]⟩
def qsW(b:Bin):Scheme:=
 if b.lo=0 then pRc else
 if b.lo=2500 then pRd else
 if b.lo=3700 then pRf else
 if b.lo=4500 then pRg else
 if b.lo=5000 then pRh else
 if b.lo=5400 then pRi else
 if b.lo=5700 then pRj else
 if b.lo=6000 then pRk else
 if b.lo=6300 then pRl else
 if b.lo=6600 then pRm else
 if b.lo=6900 then pRe else
 ⟨0,[]⟩
def qsX(b:Bin):Scheme:=
 if b.lo=0 then pRn else
 if b.lo=2500 then pRo else
 if b.lo=3700 then pRs else
 if b.lo=4500 then pRt else
 if b.lo=5000 then pRu else
 if b.lo=5400 then pRv else
 if b.lo=5700 then pRw else
 if b.lo=6000 then pRx else
 if b.lo=6300 then pRy else
 if b.lo=6600 then pRz else
 if b.lo=6900 then pRp else
 if b.lo=7200 then pRq else
 if b.lo=7500 then pRr else
 ⟨0,[]⟩
def qsY(_:Bin):Scheme:=pRA
def ajC(k:ℕ):=
 match k with
 | 0=>qsU
 | 1=>qsV
 | 2=>qsW
 | 3=>qsX
 | _=>qsY
def ready(k:ℕ):=(aQ9 k).all fun b=>(ajC k b).valid b.hi (agx k b)
theorem ceX(k:ℕ)(hk:k≤4)(i:Bin)(hi:i∈aQ9 k):
  (ajC k i).valid i.hi (agx k i)=true:=by
 have h:ready k=true:=by interval_cases k<;>decide+kernel
 exact List.all_eq_true.mp h i hi
end
section
open Finset ahk.Dual
section
/-- Each motion grid bounds *all* moments in the corresponding direction. -/
theorem Lot.nmn{ι:Type*}{I:Finset ι}{r:ι→Entry}{a:Lot}{T₀ TE:ℚ}
  {n:ℕ}{w ℓ:ℕ→ℚ}
  (aSW:aAv I (fun i=>coord a.anp (r i)) (fun i=>(r i).t) T₀ TE n w ℓ)
  (times:kBv I (fun i=>coord a.anp (r i)) (fun i=>(r i).t) T₀ TE)
  (cap:∀j≤n,w j*max 0 (value a.stop-ℓ j)≤budget a.denom):
  a.Full I r:=by
 refine⟨fun i hi=>mul_nonneg (times.nonneg i hi) (le_max_left ..),?_⟩
 exact aSW.moment times (by unfold budget;positivity) cap
namespace Quote
structure gih(x:Quote) (r:Entry):Prop where
 nonneg:0≤r.N
 hLi:r.t≤value x.time
 child:value x.q*r.N≤r.Q
 slope:∀j,value (x.rate j)*r.N≤coord j r
 base:∀j,value (x.one j)≤coord j r
 count:value x.size*r.N≤1
variable{x:Quote}{r:Entry}{a:Lot}
theorem nkk(u:x.gih r):value (a.stop-x.time)≤ max 0 (value a.stop-r.t):=by
 rcases le_total x.time a.stop with h|h
 · rw[value,rat_sub h]
   exact(sub_le_sub_left u.hLi _).trans (le_max_right ..)
 rw[Nat.sub_eq_zero_of_le h]
 simpa[value,rat] using (le_max_left (0:ℚ) (value a.stop-r.t))
theorem nkh(u:x.gih r)(hd:0<a.denom):x.steps a≤a.units r:=by
 by_cases hn:x.steps a=0
 · rw[hn];exact Nat.zero_le _
 have ht:x.steps a*a.denom<x.one a.anp*((a.steps+1)*(a.stop-x.time)):=by
  have hm:=Nat.mul_le_mul_right a.denom (min_le_right a.steps
   ((x.one a.anp*((a.steps+1)*(a.stop-x.time))-1)/a.denom))
  have hl:=hm.trans (Nat.div_mul_le_self _ _)
  change x.steps a*a.denom≤_ at hl
  have hp:0<x.steps a*a.denom:=Nat.mul_pos (Nat.pos_of_ne_zero hn) hd
  omega
 apply Lot.nkh (n:=x.steps a) hd (min_le_left ..)
 have hh:value (x.one a.anp)*value (a.stop-x.time)≤a.pay r:=
  mul_le_mul (u.base _) (nkk u) (Dual.gcn _) ((Dual.gcn _).trans (u.base _))
 apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hh (by positivity:0≤(a.steps:ℚ)+1))
 have hq:=(Nat.cast_lt (α:=ℚ)).mpr ht
 unfold budget value rat
 push_cast [Nat.cast_sub] at hq ⊢
 linarith only[hq]
theorem agv(u:x.gih r):
  budget (a.weight*(a.stop-x.time)/100000000*x.rate a.anp)*r.N ≤
   value a.weight*a.pay r:=by
 have hw:=(Nat.cast_le (α:=ℚ)).mpr (Nat.div_mul_le_self (a.weight*(a.stop-x.time)) 100000000)
 have hb:budget (a.weight*(a.stop-x.time)/100000000*x.rate a.anp) ≤
   value a.weight*(value (x.rate a.anp)*value (a.stop-x.time)):=by
  have ha:=mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α:=ℚ) (x.rate a.anp))
  unfold value rat budget
  push_cast at ha ⊢
  linarith only[ha]
 have hx:0≤coord a.anp r:=(Dual.gcn _).trans (u.base _)
 apply le_trans (mul_le_mul_of_nonneg_right hb u.nonneg)
 rw[mul_assoc,mul_right_comm _ (value (a.stop-x.time))]
 exact mul_le_mul_of_nonneg_left (mul_le_mul (u.slope _) (nkk u) (Dual.gcn _) hx) (Dual.gcn _)
end Quote
end
section
namespace Quote
variable{x:Quote}{r:Entry}{a:Lot}{s:Scheme}
theorem lower(u:x.gih r)(hd:0<a.denom):
  budget (x.j4o a)*r.N≤a.collect r:=by
 unfold j4o Lot.collect
 by_cases h:a.steps=0
 · simp only[h,ite_true]
   exact agv u
 simp only[h,ite_false]
 apply(le_div_iff₀ (by positivity:(0:ℚ)<a.steps)).mpr
 have hw:=(Nat.cast_le (α:=ℚ)).mpr (Nat.div_mul_le_self (x.size*a.weight*x.steps a) a.steps)
 have hl:budget (x.size*a.weight*x.steps a/a.steps)*r.N*a.steps ≤
   (value x.size*r.N)*(value a.weight*x.steps a):=by
  have hy:=mul_le_mul_of_nonneg_right hw u.nonneg
  unfold value rat budget
  push_cast at hy ⊢
  linarith only[hy]
 apply hl.trans
 apply le_trans (mul_le_mul_of_nonneg_right u.count (mul_nonneg (Dual.gcn _) (Nat.cast_nonneg _)))
 rw[one_mul]
 exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (nkh u hd)) (Dual.gcn _)
theorem all(u:x.gih r){l:List Lot}(hd:∀a∈l,0<a.denom):
  budget (l.map x.j4o).sum*r.N≤(l.map (fun a=>a.collect r)).sum:=by
 induction l with
 | nil=>simp[budget]
 | cons a l ih=>
  rw[List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
  rw[show budget (x.j4o a+(l.map x.j4o).sum) =
   budget (x.j4o a)+budget (l.map x.j4o).sum by unfold budget;push_cast;ring,add_mul]
  exact add_le_add (lower u (hd a (by simp))) (ih (fun i hi=>hd i (List.mem_cons_of_mem _ hi)))
theorem charge(u:x.gih r){upper limit:ℕ}(hs:s.valid upper limit=true)
  (hc:10000000000000000≤x.score s):r.N≤ s.charge r:=by
 simp only[Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
 have hb:1≤budget (x.score s):=by
  unfold budget
  exact(one_le_div (by norm_num:(0:ℚ)<10000000000000000)).mpr (by exact_mod_cast hc)
 have hp:budget (x.score s)=value s.main*value x.q+budget (s.fE9.map x.j4o).sum:=by
  unfold score budget value rat;push_cast;ring
 rw[hp] at hb
 apply le_trans (le_mul_of_one_le_left u.nonneg hb)
 rw[add_mul,mul_assoc]
 exact add_le_add (mul_le_mul_of_nonneg_left u.child (Dual.gcn _)) (all u hs.2)
end Quote
theorem complete{ι:Type*}{I:Finset ι}{r:ι→Entry}
  {i j:Bin}{k M E card:ℕ}(hk:k≤4)(hi:i∈f8Q.aQ9 k)
  (hf:(f8Q.nU6 M E i j).safe (f8Q.agx k i))
  (hq:(∑a∈I,(r a).Q)≤rat 200 i.hi)
  (hgrid:∀a∈(ajC k i).fE9,a.Full I r)
  (hrow:∀a∈I, ∃x:Quote,x.gih (r a)∧10000000000000000≤x.score (ajC k i))
  (he:(card:ℚ)/f8Q.scale≤(∑a∈I,(r a).N)+(f8Q.nU6 M E i j).aav):
  card<264940000000000000:=by
 have hv:=ceX k hk i hi
 refine Scheme.below hv ⟨hgrid,?_⟩ hq hf he
 intro a ha
 obtain⟨_,u,c⟩:=hrow a ha
 exact Quote.charge u hv c
end
end
end ahk.Certificate.a9e.a9c
noncomputable section
namespace ahk.Certificate.a9e.a9c
set_option backward.isDefEq.respectTransparency false
open baw baw.baA baw.avW abk.Geometry Finset Module
open ahk.Geo ahk.Dual
open scoped Classical
variable{M C G:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}{L:aeP (value M)}
variable{k f:ℕ}{i j:Bin}
/-- A family of child components at the divisor cutoff. The upper time
    limit still belongs to the original motion window. -/
structure Children(N:Net Ω (Fin 5)) (C:ℕ) (i j:Bin) where
 nodes:Finset (Ideal R)
 dim:Ideal R→ℕ
 hEc:Ideal R→ℚ
 separate:∀a∈nodes, ∀b∈nodes,a≤b→a=b
 valid:∀a∈nodes,Child a (dim a)
 d5e:∀a∈nodes,hHr N C a (dim a) (value 215000) (value j.gap) (value 170000) (hEc a)
 nonneg:∀a∈nodes,0≤hEc a
 stop:∀a∈nodes,hEc a≤value (i.stop-215000)
def Children.due(c:Children N C i j)(p:Projection)(E:ℚ):=
 ∑a∈c.nodes,p.cfa E (value 170000) (c.hEc a) a (c.dim a)
theorem Children.both(c:Children N C i j)
  (s:idp N G C E L f (f8Q.aQ9 k) i j):
  max (c.due hHf E) (c.due idy E)<rat 200 i.hi:=by
 apply max_lt
 · exact s.hFQ.cfa (Or.inl rfl) s.hFy.left s.hFy.weights s.hFy.scale
    c.separate c.valid c.d5e c.nonneg c.stop
 exact s.hFQ.cfa (Or.inr rfl) s.hFy.right s.hFy.weights s.hFy.scale
  c.separate c.valid c.d5e c.nonneg c.stop
def nh2{ι:Type}(I:Finset ι)(r:ι→Entry)(a:Lot):=
 ∃(n:ℕ) (w ℓ:ℕ→ℚ) (lo hi:ℚ),
  aAv I (fun b=>coord a.anp (r b)) (fun b=>(r b).t) lo hi n w ℓ ∧
  kBv I (fun b=>coord a.anp (r b)) (fun b=>(r b).t) lo hi ∧
  ∀b≤n,w b*max 0 (value a.stop-ℓ b)≤budget a.denom
/-- The remaining geometric and numerical input for the selected pair of windows. -/
structure dRW(N:Net Ω (Fin 5)) (C M slope k:ℕ) (E:ℚ) (i j:Bin) (card:ℕ) where
 children:Children N C i j
 roots:Finset (Ideal R)
 row:Ideal R→Entry
 amv:(∑a∈roots,(row a).Q)≤children.due hHf E
 aSW:∀a∈(ajC k i).fE9,nh2 roots row a
 nYk:∀a∈roots, ∃x:Quote,x.gih (row a)∧10000000000000000≤x.score (ajC k i)
 ajE:(card:ℚ)/f8Q.scale≤(∑a∈roots,(row a).N)+(f8Q.nU6 M slope i j).aav
theorem dRW.bound{slope card:ℕ}(a:dRW N C M slope k E i j card)(hk:k≤4)
  (s:idp N G C E L f (f8Q.aQ9 k) i j)
  (hf:(f8Q.nU6 M slope i j).safe (f8Q.agx k i)):
  card<264940000000000000:=by
 have hq:=(max_lt_iff.mp (a.children.both s)).1
 refine complete hk s.hFQ.row hf (a.amv.trans hq.le) ?_ a.nYk a.ajE
 intro b hb
 obtain⟨n,w,ℓ,lo,hi,hg,hm,hc⟩:=a.aSW b hb
 exact Lot.nmn hg hm hc
end ahk.Certificate.a9e.a9c
end
end
section
set_option backward.isDefEq.respectTransparency false
namespace ahk.Certificate.a9e.a9c
section
open Finset ahk.Dual
variable{n d a b:ℕ}{x y:ℚ}{e:Dual.Entry}
/-- An upper bound for a coordinate and its lower price per point give an
    inverse population estimate. A zero denominator simply gives no estimate. -/
theorem aCA(hx:0≤x)(h:value n*x≤y)(h':y≤value d):
  value (aos n d)*x≤1:=by
 by_cases hd:d=0
 · simp[hd,aos,value,rat]
 have hd':0<value d:=val_pos (Nat.pos_of_ne_zero hd)
 have he:value (aos n d)*value d≤value n:=by
  have hi:=(Nat.cast_le (α:=ℚ)).mpr (Nat.div_mul_le_self (n*100000000) d)
  unfold value rat aos
  push_cast at hi ⊢
  linarith only[hi]
 apply le_of_mul_le_mul_right _ hd'
 rw[one_mul,mul_right_comm]
 exact(mul_le_mul_of_nonneg_right he hx).trans (h.trans h')
theorem m9m(h:value a*x≤1)(k:value b*x≤1):
  value (max a b)*x≤1:=by
 rcases le_total a b with hab|hba
 · rw[max_eq_right hab];exact k
 rw[max_eq_left hba];exact h
namespace bGG
structure Covers(p:bGG) (e:Dual.Entry):Prop where
 nonneg:0≤e.N
 hLi:e.t≤value p.time
 child:value p.q*e.N≤e.Q
 base:value p.g*e.N≤e.g
 left:value p.h*e.N≤e.h
 direct:value p.direct*e.N≤e.H
 reverse:value p.other*e.N≤e.J
 jet:value p.jet≤e.g
 height:value p.front≤e.h
 fee:e.N≤value p.fee
 first:value p.g*e.N≤value p.first
 second:value p.h*e.N≤value p.second
variable{p:bGG}{hi:ℕ}
theorem Covers.gx6(z:p.Covers e)(he:e.Q≤rat 200 hi):(p.quote hi).gih e:=by
 refine⟨z.nonneg,z.hLi,z.child,?_,?_,?_⟩
 · rintro (_|_|_|i)
   · exact z.base
   · exact z.left
   · exact z.direct
   · exact z.reverse
 · rintro (_|_|_|i)
   · exact z.jet
   · exact z.height
   · change value 0≤e.H;rw[show value 0=0 by norm_num[value,rat]];exact(mul_nonneg (gcn _) z.nonneg).trans z.direct
   · change value 0≤e.J;rw[show value 0=0 by norm_num[value,rat]];exact(mul_nonneg (gcn _) z.nonneg).trans z.reverse
 · have hs:value 100000000*e.N≤e.N:=by norm_num[value,rat]
   have hq:e.Q≤value (hi*500000):=he.trans_eq (by unfold value rat;push_cast;ring)
   exact m9m (m9m (aCA z.nonneg hs z.fee)
   (aCA z.nonneg z.child hq)) (m9m
    (aCA z.nonneg le_rfl z.first) (aCA z.nonneg le_rfl z.second))
end bGG
end
section
open ahk.Dual
section
end
section
variable{m:avX}{s:Script}{p:Part}{n i k:ℕ}{e:Entry}{P:ℕ→ Prop}
structure Part.aMy(p:Part) (m:avX) (k:ℕ) (P:ℕ→ Prop) (e:Entry):Prop where
 order:p.i≤p.j
 stop:p.j≤ m.n
 before:value (m.tick p.i)≤e.t
 after:e.t≤value (m.tick p.j)
 path:P p.tag
 aN9:9≤k→value p.lo≤e.G
 far:9≤k→e.G≤value p.hi
structure qqH(m:avX) (k:ℕ) (P:ℕ→ Prop) (e:Entry):Prop where
 split:∀a,3<k→k<9→ P a→(m.dQN a).l≠0 →
  P (m.dQN a).l∨P (m.dQN a).r
 cap:∀p:Part,p.aMy m k P e→9≤k→e.G≤value ((m.aEe p).cap k)
 axis:∀p:Part,p.aMy m k P e→3<k→k<9 →
  (m.dQN p.tag).possible (m.aEe p)=true
 dSc:∀(p:Part) (v y:ℕ),p.aMy m k P e →
  m.a7W p k v y=true→(m.ticket p k v y).Covers e
theorem qqH.high(h:qqH m k P e)(hp:p.aMy m k P e)(hk:9≤k):
  e.G≤value (m.top p k):=by
 unfold avX.top
 rcases le_total p.hi ((m.aEe p).cap k) with hl|hr
 · rw[min_eq_left hl];exact hp.far hk
 rw[min_eq_right hr];exact h.cap p hp hk
theorem qqH.nVA(h:qqH m k P e)(hp:p.aMy m k P e):
  m.aA8 p k=false:=by
 unfold avX.aA8
 split_ifs with h₁ h₂
 · rfl
 · simp only[h.axis p hp (by omega) h₂,Bool.not_true]
 have he:=val_le.mp ((hp.aN9 (by omega)).trans (h.high hp (by omega)))
 exact decide_eq_false (Nat.not_lt.mpr he)
theorem qqH.branch{t:ℕ}(h:qqH m k P e)(hp:p.aMy m k P e)
  (ok:t=1∨9≤k∨3<k∧(m.dQN p.tag).l≠0):
  (m.child p k t false).aMy m k P e∨(m.child p k t true).aMy m k P e:=by
 have ha:=hp.order
 have hb:=hp.stop
 have h₀:p.i≤(p.i+p.j)/2:=by omega
 have h₁:(p.i+p.j)/2≤p.j:=by omega
 by_cases ht:t=1
 · subst t
   rcases le_total e.t (value (m.tick ((p.i+p.j)/2))) with hl|hr
   · exact Or.inl ⟨h₀,h₁.trans hb,hp.before,hl,hp.path,hp.aN9,hp.far⟩
   exact Or.inr ⟨h₁,hp.stop,hr,hp.after,hp.path,hp.aN9,hp.far⟩
 by_cases hk:k<9
 · have hx:3<k∧(m.dQN p.tag).l≠0:=
    (ok.resolve_left ht).resolve_left (not_le.mpr hk)
   simp only[avX.child,if_neg ht,if_pos hk,Bool.true_eq_false,if_true,if_false]
   rcases h.split p.tag hx.1 hk hp.path hx.2 with hl|hr
   · exact Or.inl ⟨hp.order,hp.stop,hp.before,hp.after,hl,hp.aN9,hp.far⟩
   exact Or.inr ⟨hp.order,hp.stop,hp.before,hp.after,hr,hp.aN9,hp.far⟩
 simp only[avX.child,if_neg ht,if_neg hk,Bool.true_eq_false,if_true,if_false]
 rcases le_total e.G (value ((p.lo+m.top p k)/2)) with hl|hr
 · exact Or.inl ⟨hp.order,hp.stop,hp.before,hp.after,hp.path,hp.aN9,fun _=>hl⟩
 exact Or.inr ⟨hp.order,hp.stop,hp.before,hp.after,hp.path,fun _=>hr,h.high hp⟩
def anK(m:avX)(e:Entry):= ∃a:bGG,a.Covers e∧m.j4o a=true
theorem Script.sound(h:qqH m s.kind P e)(hp:p.aMy m s.kind P e)
  (hc:s.check m n p i=true):anK m e:=by
 induction n generalizing p i with
 | zero=>simp[check] at hc
 | succ n ih=>
  rw[check] at hc
  split at hc
  · simp only[avX.leaf,h.nVA hp,Bool.false_or,Bool.and_eq_true] at hc
    exact⟨_,h.dSc p _ _ hp hc.1,hc.2⟩
  simp only[Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases h.branch hp hc.1.1 with hl|hr
  · exact ih hl hc.1.2
  exact ih hr hc.2
end
section
theorem pPX.mem{m:avX}{s:Script}{l:List Script}(h:pPX m l)
  (hs:s∈l):s.fits m=true:=by
 induction h with
 | nil=>simp at hs
 | step a _ ih=>
  rcases List.mem_cons.mp hs with h|h
  · subst s;exact a
  exact ih h
def f8P.igA(p:f8P)(e:Entry):Prop:=
 p.free.Covers e∨ ∃s∈p.scripts, ∃P:ℕ→ Prop,qqH p.ag9 s.kind P e ∧
  (p.ag9.hHU s).aMy p.ag9 s.kind P e
theorem dQJ.covered{p:f8P}{e:Entry}(h:dQJ p)(he:p.igA e):
  anK p.ag9 e:=by
 rcases he with u|⟨s,hs,P,hp,hq⟩
 · exact⟨p.free,u,h.free⟩
 exact Script.sound hp hq (h.rows.mem hs)
end
end
end ahk.Certificate.a9e.a9c
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c
open ahk.Dual
section
variable{e:Entry}{w:Span}{k l u cap top q:ℕ}{p:af2}{a:Bounds}
/-- Common constraints for the five possible families of components. -/
structure Component(p:af2) (w:Span) (e:Entry):Prop where
 points:0≤e.N
 af6:e.N≤265
 hLi:e.t≤val w.time
 pay:e.Q≤rat 200 p.hi
 control:val p.tax.s*e.Q≤e.H
 degree:0≤e.G
 height:0≤e.H
 other:0≤e.J
 abu:e.G/2≤e.J
theorem Component.left(c:Component p w e):0≤e.g∧0≤e.h:=by
 unfold Entry.g Entry.h
 constructor<;>split<;>first | exact c.degree | exact c.height | exact le_rfl
theorem Component.under(c:Component p w e)(hr:val q*e.N≤e.Q):
  val (times p.tax.s q)*e.N≤e.H:=by
 apply le_trans (mul_le_mul_of_nonneg_right (gcj _ _) c.points)
 rw[mul_assoc]
 exact(mul_le_mul_of_nonneg_left hr (gcn _)).trans c.control
theorem Component.share(c:Component p w e)(hr:val q*e.N≤e.Q)(n:ℕ):
  val («over» (times n q) (p.hi*500000))*e.N ≤ val n := by
 have hx:e.Q≤val (p.hi*500000):=c.pay.trans_eq (by unfold val rat unit;push_cast;ring)
 have hy:=mul_le_mul_of_nonneg_left (hr.trans hx) (gcn n)
 rcases Nat.eq_zero_or_pos (p.hi*500000) with h|h
 · rw [h];simpa [«over»] using gcn n
 apply le_of_mul_le_mul_right _ (val_pos h)
 rw[mul_right_comm]
 apply le_trans (mul_le_mul_of_nonneg_right ((gbW _ _).trans (gcj _ _)) c.points)
 rw[mul_assoc]
 exact hy
theorem maximum{n m:ℕ}{b:ℚ}(hz:0≤e.N)
  (h:val n*e.N≤b)(h':val m*e.N≤b):val (max n m)*e.N≤b:=by
 rw[val_max,max_mul_of_nonneg _ _ hz]
 exact max_le h h'
structure Curve(p:af2) (w:Span) (e:Entry) (k l u cap top q:ℕ):Prop where
 child:val q*e.N≤e.Q
 g:val l≤e.G
 h:e.H≤val cap
 lLj:e.N≤val top
 under:e.G/2+val u*e.N≤e.H
 jet:k≠9∧k≠11→e.g=e.G∧e.G≤val (if k=10 then w.g else w.G)
 front:k≠9→e.h=e.H∧e.H≤val (if k=10 then w.h else if k=11 then w.J else w.H)
theorem Curve.base(f:Curve p w e k l u cap top q)(c:Component p w e):
  val (khF l u cap top)*e.N≤e.G:=by
 apply maximum c.points
 · exact(mul_le_mul_of_nonneg_left f.lLj (gcn _)).trans ((gbW ..).trans f.g)
 have hl:val u*e.N≤val (cap-l/2):=by
  rw[gco]
  apply le_max_of_le_right
  linarith only[f.under,f.h,f.g,m63 l]
 rcases Nat.eq_zero_or_pos (cap-l/2) with he|he
 · rw [he];simpa [«over»] using c.degree
 have hh:=((gbW _ (cap-l/2)).trans (gcj l u)).trans
  (mul_le_mul_of_nonneg_right f.g (gcn _))
 apply le_of_mul_le_mul_right _ (val_pos he)
 rw[mul_right_comm]
 apply le_trans (mul_le_mul_of_nonneg_right hh c.points)
 rw[mul_assoc]
 exact mul_le_mul_of_nonneg_left hl c.degree
theorem Curve.covers(f:Curve p w e k l u cap top q)(c:Component p w e):
  (p.direct w k l u cap top q).Covers e:=by
 have hb:=f.base c
 have hh:val (max (khF l u cap top/2+u) (times p.tax.s q))*e.N≤e.H:=by
  apply maximum c.points _ (c.under f.child)
  rw[val_add,add_mul]
  have hl:=mul_le_mul_of_nonneg_right (m63 (khF l u cap top)) c.points
  linarith only[hl,hb,f.under]
 have hb':=mul_le_mul_of_nonneg_right (m63 (khF l u cap top)) c.points
 have hx:val l/2≤e.H:=by
  linarith only[f.under,f.g,mul_nonneg (gcn u) c.points]
 refine⟨c.points,c.hLi,f.child,?_,?_,hh,?_,?_,?_,?_,?_,?_⟩
 · change val (if k≠9∧k≠11 then khF l u cap top else 0)*e.N≤e.g
   split
   · exact hb.trans_eq (f.jet (by assumption)).1.symm
   simpa using c.left.1
 · change val (if k=9 then 0 else _)*e.N≤e.h
   split
   · simpa using c.left.2
   exact hh.trans_eq (f.front (by assumption)).1.symm
 · change val (khF l u cap top/2)*e.N≤e.J
   linarith only[hb',hb,c.abu]
 · change val (if (k≠9∧k≠11)∧0<khF l u cap top then l else 0)≤e.g
   split
   · rename_i h
     exact f.g.trans_eq (f.jet h.1).1.symm
   simpa using c.left.1
 · simp only[af2.direct]
   split
   · rename_i h
     exact((m63 _).trans hx).trans_eq (f.front h.1).1.symm
   exact val_zero.le.trans c.left.2
 · change e.N≤val (265*unit)
   rw[gcq];norm_num;exact c.af6
 · simp only[af2.direct]
   split
   · exact hb.trans (f.jet (by assumption)).2
   simp only[show value 0=0 from val_zero,zero_mul]
   exact gcn _
 · simp only[af2.direct]
   split
   · simp only[show value 0=0 from val_zero,zero_mul]
     exact gcn _
   exact hh.trans (f.front (by assumption)).2
structure r5z(p:af2) (w:Span) (e:Entry) (a:Bounds) (q:ℕ):Prop where
 aDc:val q*e.N≤e.Q
 limit:e.N≤val a.fee
 degree:val a.G≤e.G
 height:val a.H≤e.H
 other:val a.J≤e.J
 base:val a.g*e.N≤e.G
 front:val a.h*e.N≤e.H
 reverse:val a.j*e.N≤e.J
 jet:2≤a.mode→e.g=e.G∧e.G≤val (if a.mode=2 then w.g else w.G)
 left:a.mode≠0→e.h=e.H∧e.H≤val (if a.mode=2 then w.h else if a.mode=1 then w.J else w.H)
def ratio (p : af2) (n b q : ℕ) := max b («over» (times n q) (p.hi*500000))
def gdg(p:af2)(w:Span)(a:Bounds)(q:ℕ):bGG:=
 let g:=ratio p a.G a.g q
 let h:=max (ratio p a.H a.h q) (times p.tax.s q)
 let j:=ratio p a.J a.j q
 ⟨w.time,q,if 2≤a.mode then g else 0,if a.mode=0 then 0 else h,h,j,
  if 2≤a.mode then a.G else 0,if a.mode=0 then 0 else a.H,a.fee,
  if a.mode=2 then w.g else w.G,if a.mode=2 then w.h else if a.mode=1 then w.J else w.H⟩
theorem r5z.face(f:r5z p w e a q)(c:Component p w e):
  (gdg p w a q).Covers e:=by
 have hb:val (ratio p a.G a.g q)*e.N≤e.G:=
  maximum c.points f.base ((c.share f.aDc a.G).trans f.degree)
 have hh:val (max (ratio p a.H a.h q) (times p.tax.s q))*e.N≤e.H:=
  maximum c.points (maximum c.points f.front ((c.share f.aDc a.H).trans f.height))
   (c.under f.aDc)
 have hj:val (ratio p a.J a.j q)*e.N≤e.J:=
  maximum c.points f.reverse ((c.share f.aDc a.J).trans f.other)
 refine⟨c.points,c.hLi,f.aDc,?_,?_,hh,hj,?_,?_,f.limit,?_,?_⟩
 · change val (if 2≤a.mode then ratio p a.G a.g q else 0)*e.N≤e.g
   split
   · exact hb.trans_eq (f.jet (by assumption)).1.symm
   simpa using c.left.1
 · change val (if a.mode=0 then 0 else _)*e.N≤e.h
   split
   · simpa using c.left.2
   exact hh.trans_eq (f.left (by assumption)).1.symm
 · change val (if 2≤a.mode then a.G else 0)≤e.g
   split
   · exact f.degree.trans_eq (f.jet (by assumption)).1.symm
   simpa using c.left.1
 · change val (if a.mode=0 then 0 else a.H)≤e.h
   split
   · simpa using c.left.2
   exact f.height.trans_eq (f.left (by assumption)).1.symm
 · simp only[gdg]
   split
   · exact hb.trans (f.jet (by assumption)).2
   simp only[show value 0=0 from val_zero,zero_mul]
   exact gcn _
 · simp only[gdg]
   split
   · simp only[show value 0=0 from val_zero,zero_mul]
     exact gcn _
   exact hh.trans (f.left (by assumption)).2
theorem r5z.covers{i rt:ℕ}(f:r5z p w e a (p.ga8 w a i rt).q)
  (c:Component p w e):(p.ga8 w a i rt).Covers e:=f.face c
end
section
variable{e:Entry}{w:Span}{k l u cap top q:ℕ}{p:af2}{a:Bounds}
variable{m:avX}{s:Script}{P:ℕ→ Prop}{b:f8P}
structure r5A where
 charge:ℕ
 cap:ℕ
 top:ℕ
 q:ℕ
def gbT(p:af2)(w:Span)(k l d v y:ℕ):r5A:=
 let f:=p.tax
 if k≤11 then
  ⟨«over» (f.gbK k*gb1 (f.L₀*gbM d)) (gbM d),
   if k=9 then w.C else if k=10 then min w.C w.h else if k=11 then w.J else w.H,
   if k=9 then 417619641 else 265*unit,p.project w.r (gbM d) w.C⟩
 else
  let h:=w.H-l/2
  let n:=gb1 (f.L₂*d)
  let u := if k=12 then «over» (f.high*n) (ga2 d) else if k=13 then
   «over» unit (gch f.g₁ (gch d d)+gch f.g₂ (gch h h)+gch f.g₃ (gch d h))
   else 0
  let top:=if k=14∧0<n then min (265*unit)
   (gch f.d₁ (gch d (w.J-l/2))+gch f.d₂ y) else 265*unit
  let q:=p.project w.r (if k=12 then af2.gbw d w.r else af2.inv d w.r v) w.H
  ⟨u,w.H,top,q⟩
theorem r5B(p:af2)(w:Span)(k l d v y:ℕ):
  let x:=gbT p w k l d v y
  p.nVs w k l d v y=p.direct w k l x.charge x.cap x.top x.q:=by
 by_cases h:k≤11<;>simp only[gbT,af2.nVs,h,if_true,if_false]
structure gaS(p:af2) (w:Span) (e:Entry) (k:ℕ):Prop where
 child:val (p.pay w.r 0)*e.N≤e.Q
 proper:k=1 →
  val («over» unit (max 6000000 (gch p.tax.proper (w.C+35*unit)))) * e.N ≤ e.H
 second : k=2 → val («over» unit 3030000)*e.N ≤ e.J
 small:k≠1→k≠2 →
  let x:=max w.G w.J+38*unit
  val («over» unit (gch p.tax.curve (gch x x))) * e.N ≤ e.H ∧
  e.h=e.H∧e.H≤val w.J
theorem gaS.covers(f:gaS p w e k)(c:Component p w e):
  (p.fixed k w).Covers e:=by
 have hz:val 0*e.N=0:=by simp
 have hv:e.N≤val (265*unit):=by rw[gcq];norm_num;exact c.af6
 have he:=c.left
 have h₀:=hz.le.trans he.1
 have h₁:=hz.le.trans he.2
 have b:=val_zero.le.trans he.1
 have d:=val_zero.le.trans he.2
 have n:val 0*e.N≤val 0:=hz.le.trans val_zero.ge
 unfold af2.fixed
 dsimp only
 split
 next h=>exact⟨c.points,c.hLi,f.child,h₀,h₁,f.proper h,hz.le.trans c.other,b,d,hv,n,n⟩
 next h=>
  split
  next h'=>exact⟨c.points,c.hLi,f.child,h₀,h₁,hz.le.trans c.height,f.second h',b,d,hv,n,n⟩
  next h'=>
   obtain⟨hm,ha,hb⟩:=f.small h h'
   exact⟨c.points,c.hLi,f.child,h₀,hm.trans_eq ha.symm,hm,hz.le.trans c.other,b,d,hv,n,hm.trans hb⟩
def gaQ(m:avX)(u:Part)(k v y:ℕ)(e:Entry):=
 let w:=m.aEe u
 let p:=m.law
 if k≤3 then gaS p w e k
 else if k<9 then
  let a:=m.dQN u.tag
  r5z p w e a (p.ga8 w a (v%16) (v/16)).q
 else
  let x:=gbT p w k u.lo (m.top u k) v y
  Curve p w e k u.lo x.charge x.cap x.top x.q
theorem gaQ.covers{v y:ℕ}{z:Part}(h:gaQ m z k v y e)
  (c:Component m.law (m.aEe z) e):(m.ticket z k v y).Covers e:=by
 simp only[gaQ] at h
 unfold avX.ticket
 split_ifs at h ⊢
 · exact h.covers c
 · exact h.covers c
 rw[r5B]
 exact h.covers c
structure nVm(m:avX) (s:Script) (e:Entry) (P:ℕ→ Prop):Prop where
 start:(m.hHU s).aMy m s.kind P e
 split:∀a,3<s.kind→s.kind<9→ P a→(m.dQN a).l≠0 →
  P (m.dQN a).l∨P (m.dQN a).r
 cap:∀p:Part,p.aMy m s.kind P e→9≤ s.kind→e.G≤value ((m.aEe p).cap s.kind)
 axis:∀p:Part,p.aMy m s.kind P e→3<s.kind→s.kind<9 →
  (m.dQN p.tag).possible (m.aEe p)=true
 component:∀p:Part,p.aMy m s.kind P e→ Component m.law (m.aEe p) e
 rate:∀(p:Part) (v y:ℕ),p.aMy m s.kind P e →
  m.a7W p s.kind v y=true→ gaQ m p s.kind v y e
theorem nVm.gb4(u:nVm m s e P):qqH m s.kind P e:=
 ⟨u.split,u.cap,u.axis,fun x v y hx hy=>
  (u.rate x v y hx hy).covers (u.component x hx)⟩
def f8P.f8N(p:f8P)(e:Entry):=
 (0≤e.N∧e.N≤265∧e.t≤val p.stop∧value p.free.q*e.N≤e.Q ∧
  0≤e.g∧0≤e.h∧0≤e.H∧0≤e.J) ∨
 ∃s∈p.scripts, ∃P,nVm p.ag9 s e P
theorem f8P.f8N.classified(z:b.f8N e):b.igA e:=by
 rcases z with ⟨hn,hm,ht,hq,hg,hh,hH,hJ⟩|⟨v,hv,P,hP⟩
 · have hz:val 0*e.N=0:=by simp
   have hv:e.N≤val (265*unit):=by rw[gcq];norm_num;exact hm
   have hh':val 0*e.N≤val 0:=hz.le.trans val_zero.ge
   exact Or.inl ⟨hn,ht,hq,hz.le.trans hg,hz.le.trans hh,hz.le.trans hH,hz.le.trans hJ,
    val_zero.le.trans hg,val_zero.le.trans hh,hv,hh',hh'⟩
 exact Or.inr ⟨v,hv,P,hP.gb4,hP.start⟩
end
end ahk.Certificate.a9e.a9c
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.a9c
open ahk.Dual
section
def af2.phase(p:af2):Phase:=
 let f:=p.tax
 ⟨f.C,f.L,f.L₀,f.L₂,f.base,f.s,0,0,f.axis,f.ajE,f.proper,f.curve⟩
def gaV(e:Entry)(r:ℚ):Prop:=
 val 900000<e.t∧0<r∧r≤e.t-val 215000
def af2.limit(p:af2)(r:ℚ):=
 let y:=r+val 170000
 y^2*p.goal/max (p.fuK/100:ℚ) (10*p.slope*y+p.rel/100)
def af2.dHd(p:af2)(s r:ℚ):=min (p.limit r) (max (p.phase.ga9 r) s)
def af2.gaW(p:af2)(e:Entry)(f:ℚ→ℚ):=
 ∀r,gaV e r→p.dHd (f r) r*e.N≤e.Q
def af2.gaY(p:af2)(e:Entry)(d:ℚ→ℚ):=
 ∀c≥e.H,p.gaW e (fun r=>p.phase.direct r (val 101000000*d r) c)
variable{w:Span}{p:af2}{e:Entry}{q d c r:ℕ}{f:ℚ→ℚ}
theorem Span.akE(hw:val w.start≤e.t)(hr:0<w.r):gaV e (val w.r):=by
 have lt:900000<w.start:=by
  unfold r at hr
  split at hr<;>omega
 refine⟨(lt_of_not_ge (mt val_le.mp (not_le.mpr lt))).trans_le hw,val_pos hr,?_⟩
 unfold r
 rw[if_neg (not_le.mpr lt)]
 rw[gco,max_eq_right (sub_nonneg.mpr (val_le.mpr (by omega:215000≤w.start)))]
 exact sub_le_sub hw le_rfl
theorem gbi(a b:ℕ):((a/b:ℕ):ℚ)≤(a:ℚ)/b:=by
 by_cases hb:b=0
 · simp[hb]
 apply(le_div_iff₀ (by exact_mod_cast (Nat.pos_of_ne_zero hb):(0:ℚ)<b)).mpr
 exact_mod_cast Nat.div_mul_le_self a b
theorem af2.gbG(p:af2)(r:ℕ):val (p.eta r)≤p.limit (val r):=by
 let y:=r+170000
 let a:=y*y*p.goal
 let b:=max (p.fuK*1000000) (10*p.slope*y+1000000*p.rel)
 change ((a/b:ℕ):ℚ)/100000000≤_
 apply le_trans (div_le_div_of_nonneg_right (gbi a b) (by norm_num:(0:ℚ)≤100000000))
 have h:(b:ℚ)=max (p.fuK/100:ℚ) (10*p.slope*val y+p.rel/100)*100000000:=by
  unfold b
  rw[max_mul_of_nonneg _ _ (by norm_num:(0:ℚ)≤100000000)]
  unfold val rat unit
  push_cast
  congr 1<;>ring
 rw[h]
 unfold limit
 rw[←val_add]
 change (a:ℚ)/_/100000000≤val y^2*p.goal/_
 unfold a y val rat unit
 push_cast
 exact le_of_eq (by ring)
theorem af2.gaW.local(h:p.gaW e f)(hp:0<p.tax.C)
  (hn:0≤e.N)(hq:0≤e.Q)
  (left:val w.start≤e.t)
  (gbp:gaV e (val w.r)→val q≤f (val w.r)):
  val (p.pay w.r q)*e.N≤e.Q:=by
 rcases Nat.eq_zero_or_pos w.r with he|hr
 · simp[af2.pay,he,hq]
 have a:=Span.akE left hr
 apply le_trans _ (h _ a)
 apply mul_le_mul_of_nonneg_right _ hn
 unfold af2.pay af2.dHd
 rw[if_neg hr.ne',val_min,val_max]
 exact min_le_min (af2.gbG p w.r)
  (max_le_max (Phase.gba (P:=p.phase) hp hr) (gbp a))
theorem af2.gaY.aav(u:p.gaY e f)(hp:0<p.tax.C)
  (hn:0≤e.N)(hq:0≤e.Q)(left:val w.start≤e.t)
  (hc:0<c)(hh:e.H≤val c)
  (hd:gaV e (val w.r)→0<f (val w.r)∧f (val w.r)≤val d):
  val (p.project w.r d c)*e.N≤e.Q:=by
 apply(u _ hh).local hp hn hq left
 intro ha
 obtain⟨hl,hr⟩:=hd ha
 exact p.phase.gbe w.r (mul_pos (val_pos Dp) hl)
  ((mul_le_mul_of_nonneg_left hr (gcn _)).trans (gbE _ _)) hc
end
section
def Span.range(w:Span):aj0:=⟨w.start,w.time,w.G,w.J,w.g,w.h,w.C⟩
structure Span.gaT(w:Span) (z:Entry):Prop where
 left:val w.start≤z.t
 right:z.t≤val w.time
 G:z.sG≤val w.G
 H:z.sH≤val (if z.family= .front then w.J else w.H)
 J:z.sJ≤val w.J
 g:z.g≤val w.g
 h:z.h≤val w.h
 front:z.H≤val w.C
 back:z.J≤val w.C
def kinds:List ℕ:=[1,2,3,4,5,6,7,9,10,11,12,13,14]
def f8P.gak(p:f8P):Bool:=
 let m:=p.ag9
 decide (m.tick 0=215000∧m.tick m.n=p.stop∧900000<p.stop∧0< m.law.tax.C) &&
 kinds.all (fun k=>p.scripts.any fun s=>decide (s.kind=k))
structure f8O(b:f8P) (e:Entry):Prop where
 start:val 215000≤e.t
 stop:e.t≤val b.stop
 count:0≤e.N
 af6:e.N≤265
 aDc:0≤e.Q
 pay:e.Q≤rat 200 b.ag9.law.hi
 control:val b.ag9.law.tax.s*e.Q≤e.H
 degree:0≤e.G
 height:0≤e.H
 other:0≤e.J
 low:e.G/2≤e.H
 abu:e.G/2≤e.J
 plain:b.ag9.law.gaW e (fun _=>0)
 rows:∀j≤b.ag9.n,e.t≤val (b.ag9.tick j) →
  let w:=b.ag9.row j
  e.sG≤val w.G∧e.sH≤val (if e.family= .front then w.J else w.H)∧e.sJ≤val w.J∧e.g≤val w.g ∧
  e.h≤val w.h∧e.H≤val w.C∧e.J≤val w.C
variable{b:f8P}{e:Entry}{s:Script}{k:ℕ}{x:Part}{P:ℕ→ Prop}
theorem f8P.gb5(h:b.gak=true):
  b.ag9.tick 0=215000∧b.ag9.tick b.ag9.n=b.stop ∧
  900000<b.stop∧0<b.ag9.law.tax.C:=by
 exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
theorem f8P.script(h:b.gak=true)(hk:k∈kinds):∃s∈b.scripts,s.kind=k:=by
 obtain⟨s,hs,he⟩:=List.any_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 k hk)
 exact⟨s,hs,of_decide_eq_true he⟩
theorem f8O.aEe(h:f8O b e)(u:x.aMy b.ag9 k P e):
  (b.ag9.aEe x).gaT e:=by
 obtain⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩:=h.rows _ u.stop u.after
 exact⟨u.before,u.after,a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩
theorem f8O.component(h:f8O b e)(u:x.aMy b.ag9 k P e):
  Component b.ag9.law (b.ag9.aEe x) e:=
 ⟨h.count,h.af6,u.after,h.pay,h.control,h.degree,h.height,h.other,h.abu⟩
theorem f8O.last(h:f8O b e)(a:b.gak=true)(t:e.t=val b.stop):
  b.f8N e:=by
 let w:Span:=⟨b.stop,b.stop,0,0,0,0,0,0⟩
 have u:=a
 obtain⟨_,_,hl,hp⟩:=f8P.gb5 u
 have hq:=h.plain.local (w:=w) (q:=0) hp h.count h.aDc t.ge (fun _=>val_zero.le)
 have hr:w.r=b.stop-215000:=if_neg (not_le.mpr hl)
 rw[hr] at hq
 have hg:0≤e.g:=by unfold Entry.g;split<;>first | exact h.degree | exact le_rfl
 have hh:0≤e.h:=by unfold Entry.h;split<;>first | exact h.height | exact le_rfl
 refine Or.inl ⟨h.count,h.af6,h.stop,?_,hg,hh,h.height,h.other⟩
 simp only[f8P.free]
 exact hq
def gaR(p:af2)(e:Entry)(k:ℕ):Prop:=
 (k=1→ ∀x≥e.H,e.N≤p.phase.gb6 x*e.H) ∧
 (k=2→e.N≤val 3030000*e.J) ∧
 (k≠1→k≠2→(e.family= .front∨e.family= .full) ∧
  ∀x≥e.sG,e.sH≤x→e.N≤p.phase.gbc x*e.H)
theorem f8O.fixed(h:f8O b e)(a:b.gak=true)
  (u:x.aMy b.ag9 k P e)(f:gaR b.ag9.law e k):
  gaS b.ag9.law (b.ag9.aEe x) e k:=by
 let w:=(b.ag9.aEe x).range
 have hw:(b.ag9.aEe x).gaT e:=h.aEe u
 have hp:=(f8P.gb5 a).2.2.2
 refine⟨h.plain.local (w:=b.ag9.aEe x) hp h.count h.aDc u.before (fun _=>val_zero.le),?_,?_,?_⟩
 · intro hk
   exact gbu h.height ((f.1 hk _ hw.front).trans
    (mul_le_mul_of_nonneg_right (b.ag9.law.phase.gb7 w) h.height))
 · intro hk
   exact gbu h.other (f.2.1 hk)
 intro h₁ h₂
 obtain⟨hf,he⟩:=f.2.2 h₁ h₂
 have hg:=hw.G.trans (val_le.mpr (le_max_left w.G w.H))
 have hfront:e.sH≤val w.H:=by
  apply hw.H.trans
  apply val_le.mpr
  change _≤(b.ag9.aEe x).J
  split
  · exact le_rfl
  exact le_max_left _ _
 have hh:=hfront.trans (val_le.mpr (le_max_right w.G w.H))
 have hsmall:=(he _ hg hh).trans
  (mul_le_mul_of_nonneg_right (b.ag9.law.phase.gbd w) h.height)
 refine⟨gbu h.height hsmall,?_,?_⟩
 · rcases hf with u|u<;>simp[Entry.h,u,Family.gcm]
 have hs:=hfront
 rcases hf with v|v<;>simpa[Entry.sH,v,Family.gce,w,Span.range] using hs
theorem f8O.minor(h:f8O b e)(a:b.gak=true)
  (hk:k∈kinds)(hu:k≤3)(f:gaR b.ag9.law e k):b.f8N e:=by
 obtain⟨s,hs,rfl⟩:=f8P.script a hk
 obtain⟨h₀,ht,_⟩:=f8P.gb5 a
 refine Or.inr ⟨s,hs,fun _=>True,?_,?_,?_,?_,?_,?_⟩
 · exact⟨Nat.zero_le _,le_rfl,(congrArg val h₀).le.trans h.start,
    h.stop.trans (congrArg val ht).ge,trivial,fun l=>by omega,fun l=>by omega⟩
 · intro i hi;omega
 · intro t _ ht;omega
 · intro t _ ht;omega
 · exact fun _ v=>h.component v
 intro t v y hw _
 simp only[gaQ,if_pos hu]
 exact h.fixed a hw f
theorem f8O.small(h:f8O b e)(a:b.gak=true)
  (f:Small b.ag9.law.phase e):b.f8N e:=by
 cases f with
 | front hf he=>exact h.minor (k:=1) a Dp Dp ⟨fun _=>he,by simp,by simp⟩
 | back hf he=>exact h.minor (k:=2) a Dp Dp ⟨by simp,fun _=>he,by simp⟩
 | proper hf he=>exact h.minor (k:=3) a Dp Dp ⟨by simp,by simp,fun _ _=>⟨hf,he⟩⟩
end
section
variable{b:f8P}{e:Entry}{p:af2}{w:Span}{g h l v y r:ℕ}
def Tax.gbQ(f:Tax)(k:ℕ)(x:ℚ):=f.gbK k*a5d (f.L₀*gbL x)/gbL x
def Tax.gbq(f:Tax)(x:ℚ):=f.high*a5d (f.L₂*x)/ga1 x
def Tax.gbl(f:Tax)(x z:ℚ):=
 val f.g₁*x^2+val f.g₂*z^2+val f.g₃*(x*z)
def Tax.gbm(f:Tax)(g h:ℕ):=
 gch f.g₁ (gch g g)+gch f.g₂ (gch h h)+gch f.g₃ (gch g h)
theorem Tax.gbR(f:Tax)(k g:ℕ):
  val («over» (f.gbK k*gb1 (f.L₀*gbM g)) (gbM g)) ≤ f.gbQ k (val g) := by
 unfold gbQ
 apply(le_div_iff₀ (gbO _)).mpr
 apply le_trans (mul_le_mul_of_nonneg_left (gbN g) (gcn _))
 apply le_trans (gbW _ _)
 rw[gcp]
 apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
 apply gb2
 rw[gcp]
 exact mul_le_mul_of_nonneg_left (gbN g) (Nat.cast_nonneg _)
theorem Tax.gbr(f:Tax)(g:ℕ):
  val («over» (f.high*gb1 (f.L₂*g)) (ga2 g)) ≤ f.gbq (val g) := by
 have hh:0<ga1 (val g):=by
  apply lt_of_lt_of_le _ (le_max_right _ _)
  have:=gcn 1330000000
  positivity
 unfold gbq
 apply(le_div_iff₀ hh).mpr
 apply le_trans (mul_le_mul_of_nonneg_left (ga3 g) (gcn _))
 apply le_trans (gbW _ _)
 rw[gcp]
 exact mul_le_mul_of_nonneg_left (gb2 (gcp _ _).ge) (Nat.cast_nonneg _)
theorem Tax.gbn(f:Tax)(g h:ℕ):
  f.gbl (val g) (val h)≤val (f.gbm g h):=by
 unfold gbl gbm
 rw[val_add,val_add,sq,sq]
 exact add_le_add (add_le_add (timesUp₂ _ _ _) (timesUp₂ _ _ _)) (timesUp₂ _ _ _)
theorem Tax.gbo(f:Tax)(g h:ℕ)(hc:0<f.g₁)(hg:0<val g):
  val («over» unit (f.gbm g h)) ≤ 1 / f.gbl (val g) (val h) := by
 have hh:0<f.gbl (val g) (val h):=by
  unfold gbl
  have h₀:=val_pos hc
  have h₁:=gcn f.g₂
  have h₂:=gcn f.g₃
  have h₃:=gcn h
  positivity
 apply(le_div_iff₀ hh).mpr
 apply le_trans (mul_le_mul_of_nonneg_left (f.gbn g h) (gcn _))
 exact(gbW _ _).trans_eq val_unit
def af2.gaZ(p:af2)(e:Entry):=
 ∀x≥e.G, ∀z≥e.J-e.G/2,0<a5d (p.tax.L₂*x) →
  ∀y≥0,(x^2*z/a5d (p.tax.L₂*x))^3≤y^4 →
   e.N≤val p.tax.d₁*x*z+val p.tax.d₂*y
theorem af2.gaZ.af6(h₀:p.gaZ e)(hn:e.N≤265)
  (hg:e.G≤val g)(hh:e.J-e.G/2≤val h)
  (hu:0<p.phase.gbZ g→(p.phase.argument g h)^3*unit≤y^4):
  e.N≤val (if 0<gb1 (p.tax.L₂*g) then min (265*unit)
   (gch p.tax.d₁ (gch g h)+gch p.tax.d₂ y) else 265*unit):=by
 have hl:e.N≤val (265*unit):=by rw[gcq];norm_num;exact hn
 split
 next hp=>
  rw[val_min,val_add]
  refine le_min hl ?_
  have hx:=(val_pos hp).trans_le (p.phase.gb0 _)
  have hy:=gb3 (hu hp)
  have ht:(val g^2*val h/a5d (p.phase.L₂*val g))^3≤val y^4:=
   (pow_le_pow_left₀ (div_nonneg (mul_nonneg (sq_nonneg _) (gcn _)) hx.le)
    (p.phase.ga4 _ _ hp) _).trans hy
  apply le_trans (h₀ _ hg _ hh hx _ (gcn y) ht)
  rw[mul_assoc]
  exact add_le_add (timesUp₂ _ _ _) (gbE _ _)
 exact hl
def offset (v : ℕ) := (unit+v+1)/2
def gbv(x r:ℚ):ℚ:=
 if 16≤5*x*r then val 315000000*x else jetDegree x
theorem gbA{x:ℚ}(h:0<x)(r:ℚ):0<gbv x r:=by
 unfold gbv
 split
 · exact mul_pos (val_pos Dp) h
 exact gbC h
theorem gbz{x:ℚ}(h:0≤x)(r:ℚ):63/20*x≤gbv x r:=by
 unfold gbv
 split<;>norm_num[jetDegree,val,Certificate.rat,unit]<;>linarith only[h]
theorem gby{x:ℚ}(h:0≤x)(r:ℚ):x≤gbv x r*θ:=by
 have h₀:=gbz h r
 norm_num[θ]
 linarith only[h,h₀]
theorem gbx(g r:ℕ):gbv (val g) (val r)≤val (af2.gbw g r):=by
 have h:16≤5*val g*val r↔16*unit*unit≤5*g*r:=by
  rw[←Nat.cast_le (α:=ℚ)]
  norm_num[val,Certificate.rat,unit]
  constructor<;>intro hh<;>linarith only[hh]
 unfold gbv af2.gbw
 simp only[h]
 split
 · exact gbE _ _
 exact gbB g
def gbs(x r z:ℚ):=
 let t:=val 182300000*x
 max (max (gbv x r) (2/r)) (max (t+1/r) (t/z+z/r))
theorem gbU(v:ℕ):1+val v≤2*val (offset v):=by
 have hle:unit+v≤2*offset v:=by unfold offset;omega
 have hq:=val_le.mpr hle
 rw[gcp,val_add,val_unit] at hq
 norm_num at hq
 exact hq
theorem gbt(g v:ℕ)(hr:0<r):
  gbs (val g) (val r) (val (offset v))≤val (af2.inv g r v):=by
 have hz:0<offset v:=by unfold offset unit;omega
 have ht:=gbE 182300000 g
 have a:=gbf (2*unit) hr
 rw[gcq] at a
 norm_num at a
 have b:=gbf unit hr
 rw[val_unit] at b
 unfold gbs af2.inv
 rw[if_neg hr.ne',val_max,val_max,val_max,val_add,val_add]
 exact max_le_max (max_le_max (gbx g r) a)
  (max_le_max (add_le_add ht b) (add_le_add
   ((div_le_div_of_nonneg_right ht (gcn _)).trans (gbf _ hz)) (gbf _ hr)))
def af2.gaU(p:af2)(e:Entry):=
 ∀x≥e.G, ∀z≥1,1+val 119700000*x≤(2*z-1)^2 →
  p.gaY e (fun r=>gbs x r z)
theorem af2.gaU.aav(u:p.gaU e)
  (hp:0<p.tax.C)(hn:0≤e.N)(hq:0≤e.Q)(hw:val w.start≤e.t)
  (hc:0<w.H)(hh:e.H≤val w.H)(hg:e.G≤val g)(hx:0<val g)
  (hv:(unit+gch 119700000 g)*unit≤v^2):
  val (p.project w.r (af2.inv g w.r v) w.H)*e.N≤e.Q:=by
 have hs:1+val 119700000*val g≤val v^2:=
  Step.gbD (a:=⟨g,v,0⟩) (decide_eq_true hv)
 have h₀:=gbU v
 have h₁:1≤val v:=by
  have hh:=mul_nonneg (gcn 119700000) hx.le
  nlinarith only[hh,hs,gcn v]
 have h₂:1≤val (offset v):=by linarith only[h₀,h₁]
 have h₃:=hs.trans (pow_le_pow_left₀ (gcn v)
  (show val v≤2*val (offset v)-1 by linarith only[h₀]) 2)
 apply(u _ hg _ h₂ h₃).aav hp hn hq hw hc hh
 intro ha
 have hr:0<w.r:=Nat.pos_of_ne_zero fun h=>ha.2.1.ne' (by rw[h,val_zero])
 refine⟨?_,gbt g v hr⟩
 exact(gbA hx _).trans_le ((le_max_left _ _).trans (le_max_left _ _))
end
section
variable{b:f8P}{e:Entry}{p:af2}{w:Span}{g h l v y r k:ℕ}
variable{t:Part}{P:ℕ→ Prop}
def face(k:ℕ):Dual.Family:=if k=9 then .base else if k=10 then .weak else
 if k=11 then .front else .full
structure Profile(p:af2) (e:Entry) (k:ℕ):Prop where
 first:9≤k
 last:k≤14
 kind:e.family=face k
 minDegree:val 15000000≤e.G
 low:k≤11→ ∀x≥e.G,e.G/2+p.tax.gbQ k x*e.N≤e.H
 cheap:k=9→e.N≤val 417619641
 plane:k=12→ ∀x≥e.G,e.G/2+p.tax.gbq x*e.N≤e.H
 graph:k=13→0<p.tax.g₁ ∧
  ∀x≥e.G, ∀z≥e.H-e.G/2,e.G/2+(1/p.tax.gbl x z)*e.N≤e.H
 dormant:k=14→p.gaZ e
 gbP:k≤11→ ∀x≥e.G,p.gaY e (fun _=>gbL x)
 gbY:k=12→ ∀x≥e.G,p.gaY e (gbv x)
 aaS:13≤k→p.gaU e
theorem Profile.jet(u:Profile p e k)(a:w.gaT e)(ha:k≠9∧k≠11):
  e.g=e.G∧e.G≤val (if k=10 then w.g else w.G):=by
 by_cases hb:k=10
 · have hk:e.family= .weak:=u.kind.trans (by rw[hb];rfl)
   have he:e.g=e.G:=by simp[Entry.g,hk,Family.gcl]
   rw[if_pos hb]
   exact⟨he,he.ge.trans a.g⟩
 have hk:e.family= .full:=u.kind.trans (by simp[face,ha.1,ha.2,hb])
 have he:e.sG=e.G:=by simp[Entry.sG,hk,Family.gcc]
 rw[if_neg hb]
 exact⟨by simp[Entry.g,hk,Family.gcl],he.ge.trans a.G⟩
theorem Profile.front(u:Profile p e k)(a:w.gaT e)(ha:k≠9):
  e.h=e.H∧e.H≤val (if k=10 then w.h else if k=11 then w.J else w.H):=by
 by_cases hb:k=10
 · have hk:e.family= .weak:=u.kind.trans (by rw[hb];rfl)
   have he:e.h=e.H:=by simp[Entry.h,hk,Family.gcm]
   rw[if_pos hb]
   exact⟨he,he.ge.trans a.h⟩
 rw[if_neg hb]
 have aux:e.h=e.H∧e.sH=e.H:=by
  have ht:=u.kind
  unfold face at ht
  rw[if_neg ha,if_neg hb] at ht
  split at ht<;>simp[Entry.h,Entry.sH,ht,Family.gcm,Family.gce]
 have hh:=aux.2.ge.trans a.H
 rw[u.kind] at hh
 by_cases hc:k=11 <;>
  simpa[face,ha,hb,hc] using And.intro aux.1 hh
theorem Profile.back(u:Profile p e k)(a:w.gaT e)(ha:12≤k):
  e.J≤val w.J:=by
 have hk:e.family= .full:=u.kind.trans (by
  simp only[face];split_ifs<;>first | rfl | omega)
 have he:e.sJ=e.J:=by simp[Entry.sJ,hk,Family.gcf]
 exact he.ge.trans a.J
theorem Profile.cap(u:Profile p e k)(a:w.gaT e)(lo:e.G/2≤e.H):
  e.G≤val (w.cap k):=by
 have twice {d:ℕ} (hh:e.H≤val d):e.G≤val (2*d):=by
  rw[gcp];norm_num;linarith only[lo,hh]
 unfold Span.cap
 split
 · exact twice a.front
 next h=>
  have hh:=(u.front a h).2
  have hv:=u.jet a
  split
  next ht=>simpa only[if_pos ht] using (hv ⟨h,by omega⟩).2
  next ht=>
   rw[if_neg ht] at hh
   split
   next hc=>
    rw[if_pos hc] at hh
    exact twice hh
   next hc=>
    rw[if_neg hc] at hh
    rw[val_min]
    exact le_min (by simpa only[if_neg ht] using (hv ⟨h,hc⟩).2) (twice hh)
theorem Profile.aKV(u:Profile p e k)(a:w.gaT e)(hn:0≤e.N)(hq:0≤e.Q)
  (lo:e.G/2≤e.H)(hp:0<p.tax.C)(hg:e.G≤val g)
  (a7W:p.roots w k l g v y=true):
  val (gbT p w k l g v y).q*e.N≤e.Q:=by
 have ht:0<e.G:=(val_pos (by decide:0<15000000)).trans_le u.minDegree
 have hc:0<e.H:=(half_pos ht).trans_le lo
 have pos {n:ℕ} (he:e.H≤val n):0<n:=
  Nat.pos_of_ne_zero fun h=>(hc.trans_le he).ne' (by rw[h,val_zero])
 have hx:0<val g:=ht.trans_le hg
 unfold gbT
 dsimp only
 split
 next hw=>
  apply(u.gbP hw _ hg).aav hp hn hq a.left (pos a.front) a.front
  exact fun _=>⟨gbO _,gbN g⟩
 next hw=>
  have hh:=(u.front a (by omega)).2
  rw[if_neg (by omega:k≠10),if_neg (by omega:k≠11)] at hh
  by_cases he:k=12
  · simp only[if_pos he]
    apply(u.gbY he _ hg).aav hp hn hq a.left (pos hh) hh
    exact fun _=>⟨gbA hx _,gbx g _⟩
  have hr:13≤k:=by omega
  simp only[af2.roots,decide_eq_true_eq] at a7W
  simp only[if_neg he]
  exact(u.aaS hr).aav hp hn hq a.left (pos hh) hh hg hx (a7W.1 hr)
theorem Profile.height(u:Profile p e k)(a:w.gaT e):
  e.H≤val (gbT p w k l g v y).cap:=by
 by_cases ht:k=9
 · simp only[gbT,if_pos (show k≤11 by omega),if_pos ht];exact a.front
 have hh:=(u.front a ht).2
 by_cases he:k=10
 · rw[if_pos he] at hh
   simp only[gbT,if_pos (show k≤11 by omega),if_neg ht,if_pos he,val_min]
   exact le_min a.front hh
 rw[if_neg he] at hh
 unfold gbT
 dsimp only
 split
 · simpa only[if_neg ht,if_neg he] using hh
 next h=>simpa only[if_neg (by omega:k≠11)] using hh
theorem Profile.count(u:Profile p e k)(a:w.gaT e)(hn:e.N≤265)
  (hl:val l≤e.G)(hg:e.G≤val g)(hs:e.G/2≤e.J)
  (a7W:p.roots w k l g v y=true):e.N≤val (gbT p w k l g v y).top:=by
 have ht:e.N≤val (265*unit):=by rw[gcq];norm_num;exact hn
 by_cases hq:k=14
 · have hh:=(gbj hl hs (u.back a (by omega))).2
   simp only[af2.roots,decide_eq_true_eq] at a7W
   have h:=(u.dormant hq).af6 hn hg hh (y:=y) (a7W.2 hq)
   simpa only[gbT,if_neg (show ¬14≤11 by decide),hq,true_and] using h
 by_cases he:k=9
 · simp only[gbT,if_pos (show k≤11 by omega),if_pos he]
   exact u.cheap he
 unfold gbT
 dsimp only
 split<;>simp only[he,hq,false_and,if_false]<;>exact ht
end
section
variable{b:f8P}{e:Entry}{p:af2}{w:Span}{g h l v y r k:ℕ}
variable{t:Part}{P:ℕ→ Prop}
theorem Profile.cost(u:Profile p e k)(a:w.gaT e)(hn:0≤e.N)
  (hl:val l≤e.G)(hg:e.G≤val g)(hs:e.G/2≤e.H):
  e.G/2+val (gbT p w k l g v y).charge*e.N≤e.H:=by
 have aux {q:ℕ} {x:ℚ} (h:val q≤x) (he:e.G/2+x*e.N≤e.H):
   e.G/2+val q*e.N≤e.H:=
  (add_le_add le_rfl (mul_le_mul_of_nonneg_right h hn)).trans he
 unfold gbT
 dsimp only
 split
 next hw=>exact aux (p.tax.gbR k g) (u.low hw _ hg)
 next hw=>
  split
  next ha=>exact aux (p.tax.gbr g) (u.plane ha _ hg)
  split
  next ht=>
   obtain⟨hp,hb⟩:=u.graph ht
   have hh:=(u.front a (by omega)).2
   rw[if_neg (by omega:k≠10),if_neg (by omega:k≠11)] at hh
   have hx:=((val_pos (by decide:0<15000000)).trans_le u.minDegree).trans_le hg
   exact aux (p.tax.gbo g _ hp hx) (hb _ hg _ (gbj hl hs hh).2)
  simpa using hs
theorem f8O.direct(h:f8O b e)(a:b.gak=true)
  (u:Profile b.ag9.law e k)(ht:t.aMy b.ag9 k P e)
  (a7W:b.ag9.a7W t k v y=true):gaQ b.ag9 t k v y e:=by
 let w:=b.ag9.aEe t
 have hw:w.gaT e:=h.aEe ht
 have hk:=u.first
 have h₀:¬ k≤3:=by omega
 have h₁:¬ k<9:=by omega
 have hg:e.G≤val (b.ag9.top t k):=by
  unfold avX.top
  rw[val_min]
  exact le_min (ht.far hk) (u.cap hw h.low)
 simp only[avX.a7W,if_neg h₀,if_neg h₁] at a7W
 simp only[gaQ,if_neg h₀,if_neg h₁]
 exact⟨u.aKV hw h.count h.aDc h.low (f8P.gb5 a).2.2.2 hg a7W,
  ht.aN9 hk,u.height hw,u.count hw h.af6 (ht.aN9 hk) hg h.abu a7W,
  u.cost hw h.count (ht.aN9 hk) hg h.low,u.jet hw,u.front hw⟩
theorem f8O.gbX(h:f8O b e)(a:b.gak=true)
  (u:Profile b.ag9.law e k):b.f8N e:=by
 have hk:=u.first
 have hl:=u.last
 have hmem:k∈kinds:=by simp[kinds];omega
 obtain⟨s,hs,rfl⟩:=f8P.script a hmem
 obtain⟨h₀,ht,_⟩:=f8P.gb5 a
 refine Or.inr ⟨s,hs,fun _=>True,?_,?_,?_,?_,?_,?_⟩
 · have hc:=(h.rows _ le_rfl (h.stop.trans (congrArg val ht).ge)).2.2.2.2.2.1
   have hh:e.G≤val (2*(b.ag9.row b.ag9.n).C):=by
    rw[gcp];norm_num;linarith only[hc,h.low]
   exact⟨Nat.zero_le _,le_rfl,(congrArg val h₀).le.trans h.start,
    h.stop.trans (congrArg val ht).ge,trivial,fun _=>u.minDegree,fun _=>hh⟩
 · intro i _ h';omega
 · exact fun _ v _=>u.cap (h.aEe v) h.low
 · intro t _ _ ht;omega
 · exact fun _ v=>h.component v
 exact fun _ _ _ hw he=>h.direct a u hw he
end
section
variable{a:Bounds}{p:af2}{A z tick U v n C i:ℕ}{r d:ℚ}
def ga7(A z:ℚ)(tick:ℕ)(r d:ℚ):=A*r/d+z*r*max 0 (d-tick)
theorem gcg{a x t b:ℚ}(h:(x+t*b)^2≤4*a*b)(hb:0≤b)
  (ha:0≤a)(hr:0<r)(hd:0<d):x*r≤a*r/d+b*r*max 0 (d-t):=by
 have hu:(x+t*b)*d≤a+b*d^2:=by
  by_cases hz:a=0
  · rw[hz] at h ⊢
    have h₀:x+t*b≤0:=by nlinarith only[h]
    exact(mul_nonpos_of_nonpos_of_nonneg h₀ hd.le).trans (by positivity)
  by_contra! hlt
  have hp:=mul_pos (mul_pos (by norm_num:(0:ℚ) <4) (lt_of_le_of_ne ha (Ne.symm hz))) (sub_pos.mpr hlt)
  linarith only[hp,mul_le_mul_of_nonneg_right h (sq_nonneg d),
   sq_nonneg ((x+t*b)*d-2*a)]
 have hz:x≤a/d+b*max 0 (d-t):=by
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
   (le_max_right (0:ℚ) (d-t)) hb))
  field_simp
  linarith only[hu]
 rw[←div_mul_eq_mul_div]
 linarith only[mul_le_mul_of_nonneg_right hz hr.le]
theorem endLine{a b t c:ℚ}(hb:0≤b)(hc:0<c)
  (hr:0<r)(hd:0<d)(he:d*r≤c)(hz:b*c^2≤a*r^2):
  a*r*r/c+b*(c-t*r)≤a*r/d+b*r*max 0 (d-t):=by
 have h₁:b*d*c≤a*r:=by
  apply le_of_mul_le_mul_right _ hr
  linarith only[hz,mul_le_mul_of_nonneg_left he (mul_nonneg hb hc.le)]
 apply le_trans _ (add_le_add le_rfl
  (mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) (d-t)) (mul_nonneg hb hr.le)))
 field_simp
 linarith only[mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr h₁)]
theorem gbb{a b:ℕ}{x y:ℚ}(hx:val a≤x)(hy:y≤val b):
  val ((a-b)/unit)≤ max 0 ((x-y)/unit):=by
 have h:=gbi (a-b) unit
 have k:val ((a-b)/unit)≤val (a-b)/unit:=by
  unfold val rat
  exact div_le_div_of_nonneg_right h gck.le
 refine k.trans ?_
 rw[gco]
 rcases le_total 0 (val a-val b) with u|u
 · rw[max_eq_right u]
   exact le_max_of_le_right (div_le_div_of_nonneg_right (sub_le_sub hx hy) gck.le)
 rw[max_eq_left u,zero_div]
 exact le_max_left _ _
theorem gb9(ha:z*C*C≤A*n*n)(ht:n*tick≤C)(hc:0<C)
  (hr:0<val n)(hd:0<d)(he:d*val n≤val C):
  val ((A*n*n/C+z*(C-n*tick)-U*n)/unit) ≤
   max 0 (ga7 (val A) (val z) tick (val n) d-val U*val n):=by
 have hz:val z*(val C)^2≤val A*(val n)^2:=by
  have hh:=Nat.cast_le (α:=ℚ) |>.mpr ha
  push_cast at hh
  unfold val rat unit
  linarith only[hh]
 have hw:=endLine (t:=(tick:ℚ)) (gcn z) (val_pos hc) hr hd he hz
 have hx:=gbi (A*n*n) C
 push_cast at hx
 have ht':=Nat.cast_sub (R:=ℚ) ht
 have hh:val (A*n*n/C+z*(C-n*tick)) ≤
   (val A*val n*val n/val C+val z*(val C-tick*val n))*unit:=by
  unfold val rat unit
  rw[Nat.cast_add,Nat.cast_mul,ht',Nat.cast_mul]
  apply le_trans (div_le_div_of_nonneg_right (add_le_add hx le_rfl) (by norm_num:(0:ℚ)≤100000000))
  exact le_of_eq (by ring)
 have hu:val U*val n*unit=val (U*n):=by unfold val rat unit;push_cast;ring
 apply le_trans (gbb hh hu.le)
 rw[←sub_mul,mul_div_cancel_right₀ _ gck.ne']
 exact max_le_max le_rfl (sub_le_sub hw le_rfl)
theorem gcb(hv:v^2≤4*A*z)(hr:0<val n)(hd:0<d):
  val ((v-z*tick-U)*n/unit) ≤
   max 0 (ga7 (val A) (val z) tick (val n) d-val U*val n):=by
 have hh:(val v-tick*val z+tick*val z)^2≤4*val A*val z:=by
  rw[sub_add_cancel]
  have h:=Nat.cast_le (α:=ℚ) |>.mpr hv
  push_cast at h
  unfold val rat unit
  linarith only[h]
 have ht:=gcg hh (gcn z) (gcn A) hr hd
 rcases le_total v (z*tick+U) with h|h
 · rw[Nat.sub_sub,Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,val_zero]
   exact le_max_left _ _
 rw[Nat.sub_sub]
 apply le_trans (gcj (v-(z*tick+U)) n)
 rw[val_sub h,val_add,mul_comm z tick,gcp]
 apply le_max_of_le_right
 unfold ga7
 linarith only[ht]
theorem gca(hc:0<p.tax.C)(hr:0<val n)(hd:0<d)(he:d*val n≤val p.tax.C)
  (ht:n*a.tick≤p.tax.C)(hv:v^2≤4*p.tax.A i*a.z):
  val (p.gb8 a n i v)≤ max 0 (ga7 (val (p.tax.A i)) (val a.z) a.tick (val n) d -
    val (p.tax.U i)*val n):=by
 unfold af2.gb8
 dsimp only
 split
 · exact gb9 (by assumption) ht hc hr hd he
 exact gcb hv hr hd
end
section
variable{a:Bounds}{p:af2}{C n i t:ℕ}{d:ℚ}
def Bounds.square(a:Bounds):=(a.root+a.tick*a.z)^2≤4*52152*a.z*unit
def Bounds.base(a:Bounds)(C n:ℕ):=
 let t:=times a.root n
 if a.z*C*C≤52152*n*n*unit∧28*n≤C then
   max t («over» (times (52152*n) n) C+times a.z (C-28*n)) else t
theorem gcr(a:Bounds)(hs:a.square)(ht:a.tick≤28)
  (hc:0<C)(hr:0<val n)(hd:0<d)(he:d*val n≤val C):
  val (a.base C n)≤ga7 52152 (val a.z) a.tick (val n) d:=by
 have hh:(val a.root+a.tick*val a.z)^2≤4*52152*val a.z:=by
  have hh:=Nat.cast_le (α:=ℚ) |>.mpr hs
  push_cast at hh
  unfold val rat unit
  unfold unit at hh
  norm_num at hh ⊢
  field_simp
  linarith only[hh]
 have h₀:=(gcj _ _).trans (gcg hh (gcn a.z) (by norm_num) hr hd)
 unfold Bounds.base
 dsimp only
 split
 next h=>
  rw[val_max,val_add]
  apply max_le h₀
  have hz:val a.z*(val C)^2≤52152*(val n)^2:=by
   have hv:=Nat.cast_le (α:=ℚ) |>.mpr h.1
   unfold unit at hv
   push_cast at hv
   unfold val rat unit
   linarith only[hv]
  apply le_trans _ (endLine (t:=a.tick) (gcn a.z) (val_pos hc) hr hd he hz)
  apply add_le_add
  · apply le_trans (gbV _ hc)
    apply div_le_div_of_nonneg_right _ (gcn _)
    have hh:=gcj (52152*n) n
    rw[gcp] at hh
    norm_num at hh
    exact hh
  have hu:=gcj a.z (C-28*n)
  rw[val_sub h.2,gcp] at hu
  apply hu.trans
  exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl
   (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hr.le)) (gcn _)
 exact h₀
def Tax.gbH(f:Tax)(r:ℚ):=
 if f.L≤68998∧f.C≤1960000000 then min (val f.ajE) (max 0 (209/10-280*r))
 else val f.ajE
def Tax.gbI(f:Tax)(n:ℕ):=
 if f.L≤68998∧f.C≤1960000000 then min f.ajE (2090000000-280*n) else f.ajE
theorem Tax.gbJ(f:Tax)(n:ℕ):val (f.gbI n)=f.gbH (val n):=by
 unfold gbI gbH
 split
 · rw[val_min,gco,gcp]
   norm_num[val,unit,rat]
 rfl
def af2.support(p:af2)(a:Bounds)(i:ℕ)(r d:ℚ):=
 max 0 (ga7 (val (p.tax.A i)) (val a.z) a.tick r d-val (p.tax.U i)*r)
def af2.lower(p:af2)(a:Bounds)(i:ℕ)(r d:ℚ):=
 val p.tax.axis*max (min (p.support a 0 r d) (p.support a i r d))
  (max 0 (ga7 52152 (val a.z) a.tick r d-p.tax.gbH r*r))
def af2.more(p:af2)(a:Bounds)(n i t:ℕ):=
 if a.z=0 then 0 else
  let y:=if i=0 then 0 else min (p.gb8 a n 0 a.first) (p.gb8 a n i t)
  times p.tax.axis (max y (a.base p.tax.C n-gch (p.tax.gbI n) n))
def cfr(p:af2)(a:Bounds)(n i t:ℕ):=
 i=0∨(i≤10∧a.first^2≤4*p.tax.A 0*a.z∧t^2≤4*p.tax.A i*a.z ∧
  n*a.tick≤p.tax.C)
theorem af2.gbS(hs:a.square)(ht:a.tick≤28)(hc:0<p.tax.C)
  (hr:0<val n)(hd:0<d)(he:d*val n≤val p.tax.C)(ok:cfr p a n i t):
  val (p.more a n i t)≤p.lower a (max 1 i) (val n) d:=by
 unfold more lower
 split
 · rw[val_zero]
   exact mul_nonneg (gcn _) ((le_max_left _ _).trans (le_max_right _ _))
 dsimp only
 apply le_trans (gcj _ _)
 apply mul_le_mul_of_nonneg_left _ (gcn _)
 rw[val_max,gco]
 apply max_le_max
 · split
   · rw[val_zero]
     exact le_min (le_max_left _ _) (le_max_left _ _)
   next h=>
    obtain⟨_,h₁,h₂,h₃⟩:=ok.resolve_left h
    rw[val_min,max_eq_right (Nat.pos_of_ne_zero h:1≤ i)]
    exact min_le_min (gca hc hr hd he h₃ h₁) (gca hc hr hd he h₃ h₂)
 apply max_le_max le_rfl
 rw[←Tax.gbJ]
 exact sub_le_sub (gcr a hs ht hc hr hd he) (gbE _ _)
def af2.gaP(p:af2)(a:Bounds)(e:Entry):=
 ∀r,gaV e r→ ∀i,1≤ i→i≤10→ ∀u,(∀d,0<d→d*r≤val p.tax.C→u≤p.lower a i r d) →
  p.dHd u r*e.N≤e.Q
theorem af2.gaP.pay{e:Entry}{w:Span}
  (ha:p.gaP a e)(hs:a.square)(ht:a.tick≤28)(hc:0<p.tax.C)
  (hn:0≤e.N)(hq:0≤e.Q)(hw:val w.start≤e.t)(ok:cfr p a w.r i t):
  val (p.ga8 w a i t).q*e.N≤e.Q:=by
 change val (p.pay w.r (p.more a w.r i t))*e.N≤e.Q
 rcases Nat.eq_zero_or_pos w.r with he|hr
 · rw[he];simp[af2.pay,hq]
 have hi:i≤10:=ok.elim (fun h=>by omega) (fun h=>h.1)
 have h:=ha _ (Span.akE hw hr) _ (le_max_left 1 i) (max_le Dp hi) _ (fun _ hd he=>
  af2.gbS hs ht hc (val_pos hr) hd he ok)
 apply le_trans _ h
 apply mul_le_mul_of_nonneg_right _ hn
 unfold af2.pay af2.dHd
 rw[if_neg hr.ne',val_min,val_max]
 exact min_le_min (af2.gbG p w.r)
  (max_le_max (Phase.gba (P:=p.phase) hc hr) le_rfl)
end
section
variable{a c:Bounds}{p:af2}{e:Entry}{x y z:ℕ}{F:ℕ→Bounds}
def Bounds.gan(a c:Bounds):=
 a.mode=c.mode∧a.G≤c.G∧a.H≤c.H∧a.J≤c.J∧a.g≤c.g∧a.h≤c.h ∧
 a.j≤c.j∧a.z≤c.z∧c.tick≤a.tick∧c.fee≤a.fee
instance (a c:Bounds):Decidable (a.gan c):=by unfold Bounds.gan;infer_instance
def Bounds.ready(a:Bounds):=
 a.square∧a.tick≤28∧a.mode≤3
instance (a:Bounds):Decidable a.ready:=by unfold Bounds.ready Bounds.square;infer_instance
def fSn(F:ℕ→Bounds):ℕ→ℕ→Bool
 | 0,_=>false
 | n+1,x=>
  let a:=F x
  decide a.ready && (decide (a.l=0) ||
   (decide (a.gan (F a.l)∧a.gan (F a.r)) &&
   fSn F n a.l && fSn F n a.r))
inductive Path(F:ℕ→Bounds) (x:ℕ):ℕ→ Prop
 | leaf (h:(F x).l=0):Path F x x
 | left {y:ℕ} (h:(F y).l≠0) (c:Path F x (F y).l):Path F x y
 | right {y:ℕ} (h:(F y).l≠0) (c:Path F x (F y).r):Path F x y
theorem Path.split(h:Path F x y)(hy:(F y).l≠0):
  Path F x (F y).l∨Path F x (F y).r:=by
 cases h with
 | leaf h=>contradiction
 | left _ hc=>exact Or.inl hc
 | right _ hc=>exact Or.inr hc
theorem Bounds.gan.trans{b:Bounds}(h:a.gan b)(g:b.gan c):
  a.gan c:=by
 obtain⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩:=h
 obtain⟨g₀,g₁,g₂,g₃,g₄,g₅,g₆,g₇,g₈,g₉⟩:=g
 exact⟨h₀.trans g₀,h₁.trans g₁,h₂.trans g₂,h₃.trans g₃,h₄.trans g₄,h₅.trans g₅,h₆.trans g₆,
  h₇.trans g₇,g₈.trans h₈,g₉.trans h₉⟩
def ga0(F:ℕ→Bounds)(x y:ℕ):=Path F x y∧ ∃n,fSn F n y=true
theorem ga0.gbF(h:ga0 F x y)(hy:(F y).l≠0):
  ga0 F x (F y).l∨ga0 F x (F y).r:=by
 obtain⟨u,n,s⟩:=h
 cases n with
 | zero=>simp[fSn] at s
 | succ n=>
  simp only[fSn,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at s
  obtain⟨⟨_,hl⟩,hr⟩:=s.2.resolve_left hy
  exact(u.split hy).imp (fun t=>⟨t,n,hl⟩) (fun t=>⟨t,n,hr⟩)
theorem fSn.traces{n:ℕ}(h:fSn F n y=true)(u:Path F x y):
  (F y).ready∧(F y).gan (F x):=by
 induction n generalizing y with
 | zero=>simp[fSn] at h
 | succ n ih=>
  simp only[fSn,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  refine⟨h.1,?_⟩
  cases u with
  | leaf=>exact⟨rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩
  | left hn hu=>
   obtain⟨⟨⟨ha,_⟩,hl⟩,_⟩:=h.2.resolve_left hn
   exact ha.trans (ih hl hu).2
  | right hn hu=>
   obtain⟨⟨⟨_,hb⟩,_⟩,hr⟩:=h.2.resolve_left hn
   exact hb.trans (ih hr hu).2
theorem ga0.traces(h:ga0 F x y):(F y).ready∧(F y).gan (F x):=by
 obtain⟨u,n,s⟩:=h
 exact fSn.traces s u
theorem Bounds.gan.cost(h:a.gan c)(A r d:ℚ)(hr:0≤r):
  ga7 A (val a.z) a.tick r d≤ga7 A (val c.z) c.tick r d:=by
 obtain⟨_,_,_,_,_,_,_,hz,ht,_⟩:=h
 exact add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_right (val_le.mpr hz) hr)
  (max_le_max le_rfl (sub_le_sub le_rfl (Nat.cast_le.mpr ht)))
  (le_max_left _ _) (mul_nonneg (gcn _) hr))
theorem Bounds.gan.lower(h:a.gan c)(r d:ℚ)(i:ℕ)(hr:0≤r):
  p.lower a i r d≤p.lower c i r d:=by
 have hs (j:ℕ):p.support a j r d≤p.support c j r d:=
  max_le_max le_rfl (sub_le_sub (h.cost _ r d hr) le_rfl)
 exact mul_le_mul_of_nonneg_left (max_le_max (min_le_min (hs _) (hs _))
  (max_le_max le_rfl (sub_le_sub (h.cost _ r d hr) le_rfl))) (gcn _)
def Bounds.family(a:Bounds):Dual.Family:=
 if a.mode=3 then .full else if a.mode=2 then .weak else if a.mode=1 then .front else .base
structure gaX(p:af2) (a:Bounds) (e:Entry):Prop where
 kind:e.family=a.family
 limit:e.N≤val a.fee
 degree:val a.G≤e.G
 height:val a.H≤e.H
 other:val a.J≤e.J
 base:val a.g*e.N≤e.G
 front:val a.h*e.N≤e.H
 reverse:val a.j*e.N≤e.J
 aKV:a.z≠0→p.gaP a e
theorem gaX.parent(h:gaX p c e)(hn:0≤e.N)(hu:a.gan c):
  gaX p a e:=by
 have hl:=hu
 obtain⟨he,hG,hH,hJ,hg,hh,hj,_,_,hf⟩:=hu
 refine⟨h.kind.trans (by unfold Bounds.family;rw[he]),h.limit.trans (val_le.mpr hf),
  (val_le.mpr hG).trans h.degree,(val_le.mpr hH).trans h.height,(val_le.mpr hJ).trans h.other,
  (mul_le_mul_of_nonneg_right (val_le.mpr hg) hn).trans h.base,
  (mul_le_mul_of_nonneg_right (val_le.mpr hh) hn).trans h.front,
  (mul_le_mul_of_nonneg_right (val_le.mpr hj) hn).trans h.reverse,?_⟩
 intro hz r hr i h₀ hi u hq
 have hz':c.z≠0:=by
  have he:=hl.2.2.2.2.2.2.2.1
  omega
 exact h.aKV hz' r hr i h₀ hi u fun d hd hx=>(hq d hd hx).trans (hl.lower r d i hr.2.1.le)
end
end ahk.Certificate.a9e.a9c
end
namespace ahk.Certificate.a9e.a9c
def gbh(k:ℕ):=if k=4 then 0 else if k=5 then 9 else if k=6 then 422 else 605
structure aEj(F:ℕ→Bounds):Prop where
 a:fSn F 16 0=true
 b:fSn F 16 9=true
 c:fSn F 16 422=true
 d:fSn F 16 605=true
theorem aEj.ga5{F:ℕ→Bounds}(u:aEj F)(k:ℕ):
  fSn F 16 (gbh k)=true:=by
 unfold gbh
 split
 · exact u.a
 split
 · exact u.b
 split
 · exact u.c
 exact u.d
end ahk.Certificate.a9e.a9c
noncomputable section
namespace ahk.Certificate.a9e.a9c
open ahk.Dual
section
variable{a:Bounds}{p:af2}{e:Entry}{b:f8P}{w:Span}{k i x v y:ℕ}
theorem gaX.possible(u:gaX p a e)(hw:w.gaT e):
  a.possible w=true:=by
 have h:=u.kind
 unfold Bounds.family at h
 have G:=hw.G
 have H:=hw.H
 have J:=hw.J
 have g:=hw.g
 have f:=hw.h
 have back:=val_le.mp (u.other.trans hw.back)
 unfold Bounds.possible
 split
 next h₃=>
  rw[if_pos h₃] at h
  simp only[Entry.sG,Entry.sH,Entry.sJ,h,Family.gcc,Family.gce,Family.gcf,if_true,reduceCtorEq,if_false] at G H J
  exact decide_eq_true ⟨val_le.mp (u.degree.trans G),val_le.mp (u.height.trans H),val_le.mp (u.other.trans J)⟩
 next h₃=>
  rw[if_neg h₃] at h
  split
  next h₂=>
   rw[if_pos h₂] at h
   simp only[Entry.g,Entry.h,h,Family.gcl,Family.gcm,if_true] at g f
   exact decide_eq_true ⟨val_le.mp (u.degree.trans g),val_le.mp (u.height.trans f),back⟩
  next h₂=>
   rw[if_neg h₂] at h
   split
   next h₁=>
    rw[if_pos h₁] at h
    simp only[Entry.sH,h,Family.gce,if_true] at H
    exact decide_eq_true ⟨val_le.mp (u.height.trans H),back⟩
   exact decide_eq_true ⟨val_le.mp (u.height.trans hw.front),back⟩
theorem gaX.jet(u:gaX p a e)(hs:a.ready)
  (hw:w.gaT e)(ha:2≤a.mode):
  e.g=e.G∧e.G≤val (if a.mode=2 then w.g else w.G):=by
 have hi:=hs.2.2
 by_cases he:a.mode=2
 · have h:=u.kind.trans (show a.family=.weak by unfold Bounds.family;rw[he];rfl)
   have hg:e.g=e.G:=by simp[Entry.g,h,Family.gcl]
   rw[if_pos he]
   exact⟨hg,hg.ge.trans hw.g⟩
 have h:=u.kind.trans (show a.family=.full by
  unfold Bounds.family;rw[show a.mode=3 by omega];rfl)
 have hg:e.sG=e.G:=by simp[Entry.sG,h,Family.gcc]
 rw[if_neg he]
 exact⟨by simp[Entry.g,h,Family.gcl],hg.ge.trans hw.G⟩
theorem gaX.gbk(u:gaX p a e)(hs:a.ready)
  (hw:w.gaT e)(ha:a.mode≠0):
  e.h=e.H∧e.H≤val (if a.mode=2 then w.h else if a.mode=1 then w.J else w.H):=by
 have hi:=hs.2.2
 by_cases he:a.mode=2
 · have h:=u.kind.trans (show a.family=.weak by unfold Bounds.family;rw[he];rfl)
   have hg:e.h=e.H:=by simp[Entry.h,h,Family.gcm]
   rw[if_pos he]
   exact⟨hg,hg.ge.trans hw.h⟩
 have h:e.family=.front∨e.family=.full:=by
  rcases show a.mode=1∨a.mode=3 by omega with hh|hh
  · exact Or.inl (u.kind.trans (by unfold Bounds.family;rw[hh];rfl))
  exact Or.inr (u.kind.trans (by unfold Bounds.family;rw[hh];rfl))
 have hh:e.h=e.H∧e.sH=e.H:=by
  rcases h with h|h<;>simp[Entry.h,Entry.sH,h,Family.gce,Family.gcm]
 rw[if_neg he]
 have hcap:=hh.2.ge.trans hw.H
 rw[u.kind] at hcap
 rcases show a.mode=1∨a.mode=3 by omega with ha'|ha' <;>
  simpa[Bounds.family,ha'] using And.intro hh.1 hcap
def f8P.indexed(b:f8P):=
 b.scripts.all (fun s=>decide (3<s.kind→s.kind<9→s.first=gbh s.kind))
theorem f8O.ga6(h:f8O b e)(ha:b.gak=true)
  (hs:aEj b.ag9.dQN)(hd:b.indexed=true)
  (hk:4≤k)(hu:k≤7)(gb4:Path b.ag9.dQN x (gbh k))
  (u:gaX b.ag9.law (b.ag9.dQN x) e):b.f8N e:=by
 have mem:k∈kinds:=by simp[kinds];omega
 obtain⟨s,hm,rfl⟩:=f8P.script ha mem
 have hf:s.first=gbh s.kind:=(of_decide_eq_true
  (List.all_eq_true.mp hd s hm)) hk (by omega)
 obtain⟨h₀,ht,_,hc⟩:=f8P.gb5 ha
 let P:=ga0 b.ag9.dQN x
 have beginPath:P s.first:=by rw[hf];exact⟨gb4,16,hs.ga5 _⟩
 have hb (i:ℕ) (hi:P i):(b.ag9.dQN i).ready∧gaX b.ag9.law (b.ag9.dQN i) e:=
  ⟨hi.traces.1,u.parent h.count hi.traces.2⟩
 refine Or.inr ⟨s,hm,P,?_,?_,?_,?_,?_,?_⟩
 · exact⟨Nat.zero_le _,le_rfl,(congrArg val h₀).le.trans h.start,
    h.stop.trans (congrArg val ht).ge,beginPath,fun l=>by omega,fun l=>by omega⟩
 · exact fun i _ _ hi=>hi.gbF
 · intro t _ ht;omega
 · exact fun t v _ _=>(hb _ v.path).2.possible (h.aEe v)
 · exact fun _ v=>h.component v
 intro t v y hv hl
 have h₁:¬ s.kind≤3:=by omega
 have h₂:s.kind<9:=by omega
 simp only[gaQ,if_neg h₁,if_pos h₂]
 simp only[avX.a7W,if_neg h₁,if_pos h₂,decide_eq_true_eq] at hl
 have ok:cfr b.ag9.law (b.ag9.dQN t.tag) (b.ag9.aEe t).r (v%16) (v/16):=
  hl.imp (fun c=>c.1) (fun c=>c.2)
 obtain⟨hr,he⟩:=hb _ hv.path
 refine⟨?_,he.limit,he.degree,
  he.height,he.other,he.base,he.front,he.reverse,he.jet hr (h.aEe hv),he.gbk hr (h.aEe hv)⟩
 by_cases hz:(b.ag9.dQN t.tag).z=0
 · simp only[af2.ga8,if_pos hz]
   exact h.plain.local (w:=b.ag9.aEe t) hc h.count h.aDc hv.before (fun _=>val_zero.le)
 exact(he.aKV hz).pay hr.1 hr.2.1 hc h.count h.aDc hv.before ok
end
section
variable{b:f8P}{e:Entry}
inductive cfp(b:f8P) (e:Entry):Prop where
 | free (ht:e.t=val b.stop)
 | small (hs:Small b.ag9.law.phase e)
 | curve {k:ℕ} (hp:Profile b.ag9.law e k)
 | axis {k x:ℕ} (hk:4≤k) (hu:k≤7)
   (gb4:Path b.ag9.dQN x (gbh k))
   (bound:gaX b.ag9.law (b.ag9.dQN x) e)
theorem cfp.f8S(u:cfp b e)(o:f8O b e)(a:b.gak=true)
  (l:aEj b.ag9.dQN)(i:b.indexed=true):b.f8N e:=by
 cases u with
 | free t=>exact o.last a t
 | small h=>exact o.small a h
 | curve h=>exact o.gbX a h
 | axis hk hu gb4 bound=>exact o.ga6 a l i hk hu gb4 bound
end
end ahk.Certificate.a9e.a9c
end
end
section
namespace a9u
def read (bits aqR i : Nat) : Nat :=
  (aqR >>> (i*bits)) % (1 <<< bits)
private def a9n (x : Nat) : Nat :=
  let a := x-((x >>> 1) &&& 0x5555555555555555)
  let b := (a &&& 0x3333333333333333)+((a >>> 2) &&& 0x3333333333333333)
  let c := (b+(b >>> 4)) &&& 0x0f0f0f0f0f0f0f0f
  ((c*0x0101010101010101) >>> 56) % 256
def a1o (n default slope offset down width reg flags a9o data i : Nat) : Nat :=
  if i<n then
    let block := i/64
    let j := i%64
    let mask := read 64 flags block
    if mask.testBit j then
      let rank := read reg a9o block+a9n (mask % (1 <<< j))
      slope*i+offset+read width data rank-down
    else default
  else 0
def a9k (n default slope offset down flags i : Nat) : Nat :=
  if i<n then
    if flags.testBit i then slope*i+offset-down else default
  else 0
def a9p (n width reg flags a9o data i : Nat) : Nat :=
  if i<n then
    let block := i/64
    let j := i%64
    let mask := read 64 flags block
    let rank := read reg a9o block+a9n (mask % (1 <<< (j+1)))
    read width data (rank-1)
  else 0
def a9r (n width reg tags a9o data : Nat) (a b c : Nat → Nat) (i : Nat) : Nat :=
  if i<n then
    let group := i/32
    let j := i%32
    let bits := read 64 tags group
    let tag := read 2 bits j
    if tag=0 then a i else if tag=1 then b i else if tag=2 then c i else
      let extras := (bits &&& (bits >>> 1)) &&& 0x5555555555555555
      let rank := read reg a9o group+a9n (extras % (1 <<< (2*j)))
      read width data rank
  else 0
end a9u
namespace a9s
def p0 : Nat := 0xd5c391e0d54391b0d4949170d2e59120d2e590d0d2e49090d2c39060d2349020d1948fe0b9a98f50cfa58f00cfa58eb0cfb48e70cf348e30cec48df0bdf98d607d5b8cb0cd448c70cce48c30cc738c00cb948bc0cb748b80a28a8ae0a28a8a40ca048a00c96489c0a28a8920c86488e0c81488a0c7938870c7048830c5e587e0c5f487a0c5948760c5048720c43486e0c41486a0c3648660c3048620c29385f0c21485b0c1938580c1048540bbf784d0bf558480bf648440bbf683e0be9483a0be138370bc068310bd2482d0bc158280bc248240a28981b0bb2481709c1980e0ba3480a0b6178030b6167fd0b8c47f90b6167f30b6557ee0b3e77e70b6557e20b6257dd0b6347d90b5e47d50b5447d10b4e47cd0b2e67c70b2e57c20b2f57bd0b2f47b90b2747b50b2037b20b1747ae0a2987a60afb57a10afb479d0a2987950af047910ae9478d0ae147890719a77f0a9177780acb47740a91676e0ab9476a0ab347660aac37630a9f475f0a98475b0a9247570a8a47530a8337500a5e674a0a5e57450a3b673f0a65373c0a5c47380a5347340a43572f0a44472b0a3c47270a2a572200abc7160a21471209f3670c09f3670609f3670009f456fb09f456f609f646f209ed46ee09e536eb081096e2095986da09ce46d609c046d2095976cb09b246c709a556c209a546be095a76b7095a76b0098f46ac095a66a6098046a20973469e095b5699095b5694095b568f095c368c093d5687094b4683093f467f093b467b09314677092a467306eaa669091a4665090a5660090b465c0903465808f1565306f0a64906eaa63f08e3463b08dc463708bd563208cb462e08c5462a08be362708b5462308ad362008a2461c0895561708954613088d361006ea9607087f4603009fb5f8009fb5ed085555e8086145e4085945e0085135dd084845d9084035d606eb95cd082f45c9082845c5082245c106eb95b8081245b4080745b0080245ac07fa35a907f045a507dc55a007e3359d07d9459907d3459507c6459107c2458d07b9458906eb858107ab457d07a34579079b357607914572078a456e0785356b07546565076e55600711755907684555076235520759454e0751354b07474547073a5542073a453e0730453a070c653406ec652e06ec652807143525070a45210703451d06fa451906f3451506ec351206b5650c06b5650606d3450206b554fd043aa4f3043aa4e906ae44e506a744e1068464db05bf84d3068454ce068554c9056294c0057c94b7066a54b205f284aa066844a6065054a10650449d06504499063654940636548f056c848703a3a47d03a3a473061d446f03a3a465061234620548845a060334570548844f05ee444b05e844470548843f05da443b05d1443705ca443305c0442f05b3442b05b334280548742105a1441d05984419059144150549740e0582440a0549640405724400054a63fa054a63f4054b53ef054b53ea054c43e603a393dd047683d5047683cd047683c5052143c1051b43bd051433ba047683b204e063ac04fc43a804e053a304ed439f04e1439b0476739404d54390047773890477738204ba437e04b3437a04ad4376047763700478636a04964366047853610479535c04794358047543540412734d03a4834503a4833d03a48335044f33320446432e03a48326043543220428431e0427331b041e4317040e5312040f430e03a4730703ff430303a572fc03a572f503e742f103db42ed03a562e703c052e203c052dd03c142d903b842d503ac42d103a742cd039c42c9038952c4038942c0026492b7024292ae036f52a9036f42a5036242a102ab8299035542950260828d0260828502d3727e02d3727702d4727002d472690323426502d4725e030a5259030b425502d4624f02fc424b02d5624502d5623f02e3423b02d6423702d6323402cc423002c1422c029d6226029d5221029e521c029e4218029642140282520f0282520a02834206027b4202027241fe01fe71f701fe71f0024e51eb024e41e7024a41e3024141df023a41db01ff61d501ff61cf022041cb020061c5020051c0020c41bc020441b801fc41b4016081ac015c61a6015c61a00157419c0163819401e541900163818801b4618201b4617c01b4517701be4173015c716c015971650155715e01557157019a41530155714c01815147018241430155613d0163513801576132016b312f0163312c0156412801574124012e611e012d411a012e4116012e6110012f610a012c6104012c4100012b50fb012b50f6012c40f2012b40ee012c30eb012d30e8010e60e2010e50dd010c50d8010c30d5010d50d0010d40cc010e30c900f650c400fe40c000f630bd00eb40b900ea30b600e630b3000080ab000080a300cc509e00cc509900cc509400cc508f00cc508a00d6408600d0408200cb307f00cc107e00cc107d00c7307a00be407600b7307300af3070003e7069003e7062003b705b004f7054008840500006804800067041006a503c006b403800067031005d402d0055402900365024004540200037401c00364018002d401400253011001c400d0015300a000c400600063003000130000
def p1 : Nat := 0x3ed648d2248ff5b624d2440a999877666544003ef79cdef7abdf38c5c1605400a4e728c6307bdcee0cdcabaa9778776ff69636da4408777565444322100a977877765504003c0e070180bfdfafb7d005f6f97bbddeaf57ad6b38c5ed6b56940000e9ba4e8c20f7b80d5298ba9877000655443229998777655040032988765540001312186c36190b85c2a130984c20000083c1e0f06a1f43c0380700143a8750da1b43686d0da1941a8350bbb7a8898765540009887766522433210fb6adc689000eedccb000a9988049687763534332100a368ea368d0028c0028b00000a268aa2688a2287a1a86a1685a140000284a0e83a0a789e278a067f787065511422321098873336445432009be6e32e6d9b66c9b26c9b26c000000026b9aa6ab777a889876554005787665543321110fc01ad91a44999877655543322209ca30841ee700000358ca00098877056544377877655411322108800067651113432fedc99aba98770008337364454322100a9998770006445438877765224332100db56e34480008876654443221110ff5b636924408777655444322110a14000000000369eda6ce9ada54ca56809ca4e746107bdc09c9aba9080700644f3beb9e78e38df6035d34cb38876655541132210ff6dac8d24400000207df6db79d75c71b0007876555242322100841e0038000358c0ac219778706551142232cde6b3398cbe5c0196cae570594ca65327928777655343320010f8fc7e1eff7f9401e5f2fbbd9ecf6fb3cbeb778765544433211083060c07efdf3e7cf5e3c7600000eb9e78e00037db6d71c71d338776544332110000000a6aa689e79e61c79659644a546526bfafab5a83a07b0e1a78402104849e041800a03ec5ed6b02b3a4e4e739f194e510400f031cc6b000a9980007556504446679787654431210999866766500444079787664542322018000007da69e69c75c6db680064d9761ceadeb6aba939462e839ee7358b581400797870161512423a988765543330201ff5b1b6890008556765433222100ededecebeb0000000000e7eae7e8e9e8a82809800d9362d7c1eeed09c9baa9181611d9d7d7d8d7d6d5d5d4d4d4d3d2000000a99844476655430089876445444030219876655542232100f1fc7f1fc7f1fc6f17c5f0400f07c1f13c2f0bc395264478f1a2c58b1000086000008776555422322100e79df8df6db6d80035d34cef77a88987600544038877662524332100db5900691200cbba00097787065588b99a987655400098877654400311218888765543331210ff37646890009218638a28607df00001e75dce79bdeb5900317bd6d5e37db6d75d74cf3cb2031c70db002581a448866765443333321098777644544232108400f038000358c5a94a866766544332001088756534332110008c20f7b5cd000006252a98a989988000987987980980980986985985981981984983dccba99998765540baec6fbf0beeb6cb2b00002aa69a280009279269659238a271c71f85f81f35e79d75d700d6738bdef6ad694a4c0094620839cf7000c6b16a88676555433221008888765443222100007dac91a449eaf5001d4e7f4f9fcfe9747a3d0e873f9dcd8483838281810000000000807f7f7e7d88575655433221000000dccb111a8898d1b376cdbb356bd5a74e9d19c000dccbaaa8987776009462d83dee735ac5ad4000988770611512429d3664b972a4c990000008f1a3458a02242850e13f82fe03f7e01c3e3787364454302010d33cf2cb2c80030af09f19f08987776004540131feddcbba99978700c67d9ee79bdeb59c6017056d504cd3a4c0d9362d741cf734086214b528e9df6144059440f7bbc06f7ab5ad9c62f78766151142232110bba99987700016155686765443221000898777655400032288775654000232119023f8fa3e000008f63c8f23b8ec000000000239a9877756544423208c200781c00018d6296a9877666544003112988706045401312194610001af6b9a00316b82e0280a02002098260a8260280e0880e0780e0682a0a82e0a8260881e0700206816058120380e0390080047465543228887655400032211ffbbde705bd80000033ab9a99800700565449887776544322210fb6a0409a2409876654441312110feeb63692440a0007978706551147be0f735ab62d400012887706554432211105d6d93ae3408d268f45a1d0e8341a0d068341a0000033f9e9787765544432201fc1f83ef7dffbdedbdb7b6f6df7400000fb9f6fed800fb5f67ecfd8fb0003eb7d7fadf57eafd4fa5f4be9fd2e701bd6b38c62f6b56b587765552423222108676654433312100fb5b6d8d22008667665443222010fffd6b8d8408aad500000a9802a551a8ce270000000289500baa0797870655448a8988765504003287765440032211009b80001369acd6693399cce6530984c661308227662454332210ba999080700464546867665543312110038071a544d1a966787645433320a56930025294a528c20fffeb6489a20098877775650400317876544003112100dcbba0009887705698876655543221009686766454331210cececececece00c0cdc0cccbcbc0c8ca89806765444311219847456541312110fdbd258db4484aa97787765540009a98877600454013df56dc689000c71030c2fbaebadb2caebae582dcf72d8c6358b58060cf9b35dc803265c976f63bd8af5fa898766544433320df69636802005857665433222100ff5b24924602bba900800474565483dee739ac0016a500e97870655441312110a8987666544333209259238a28618617e07c079efbdf3c00003aefadb6e78e37df6000035d34cf2cb2c6fbf0ff37646890008987666544333200876445444403021198776665440031128776554333211000d258d2249240db5d74cf3c80000c6fbf0bc0badb6caebaeaa69a28a009e68373365544321100eef7cdef60d6738bdef6a4290a3e8fa3e8ea368da328ba2e8ba2a89a24000000000288a1e87a1a85a1685a1283a0e82a0a82dcc88b99a98887067cbb78a8987655048e39a59649238c0880821800e300e3e4e3c5e2e1e1dddde0dededfdec0017b5ab4a5272904217c1eb5b1cc6b16052528954aa5529944a24924920024f27934997a1a0042e170b85426110880c1e030682c160304ad6949ca31800007b5ae85787883848382797979008181808079977876554443201005c00b5295a027294630ffeee0dccb777a998876554431121110d5b36c5ef6a8014002729461083dce6b5a04b12bd4d4d3d2d1d1000000cfd0cfcececdcca5694a5294a52930029200290a46900028fa368da3a8d0028ca1e87a2e87a228aa2289a22870028699baa908070064459fa7c9f67c9ee7b9ee7a00000000009e6789e277ffeb64818448c90000c8000000c6c7c6c4c5c4c4c2c3fb6a040d224000bab9b9b8b7b7b7b6b5b5b4b4b4b2b3cbaaa98877776005aa67978764543320a0a1a0a0a0a0009f9e9e9d9999999c9a8987655400032211997876222544332087665443333321109998776665440032feeddc99baa97870035b2268920001ab4e9cfa33e7cd76ee5bb77263a988876655543002aa98776665004032988777363544320093224478d1a2c5871218000000419873336445431210e78df7db6db6000d72cb4cf39787666522343201a000000279a69649248e289b6db85f7e07de75d71c71b019ce2f6b5ab4a000074dd2746107bdc06358a5a9418070064454322111d4ea34fa6d280349a3d1e8b43a1d0e81a6d3cc0000cbcacac9c5c5c5c7c8c7c6c6c500c4c3c3b9c0b9b9c2c1c1c0c0b9bfbebebdbdbabcbabbbabab900b7b8b7b6b277a99887655400037787665443222100006b64691240008a9b9b9d9c9c9b9a99999898989796b2b00002aa69a280009e49269985756554332210e6f7bd8359ce2f7bd2d48776554413121110bb9a997870004645dfbb66cdbb366bd7a8069cf9f3e88857565541132210bb740000002ddcb76acd9b362bd7ad5ab55a9529d3a5468d0a142800cbba999877000655bba99888756540009778765440032211db6d80d35d33cb2cb1c30befbadb2caabaaaa400280000278873336554432001f777be6f7b06af7ce317ad2939ce5084600781c000dccabaa8987775a988575655543210c58b0ddbb76f60bd7ef5db772d80c86e6ec7c6c6c5c56e6ec4c3c3c2000000c1bfbfc0bf00beb9b9bdb9bcbbbbbabab90000b8b7b7b6acacacb5b3b3b4b33d2df2adc6888876664543332001a29fa19fa09f9f9f9f009e9b9b9d9c9ca988777600544031efedd9c9aba9877026fbac6d2448337873644543020183c00700006b18b084289787061151433221d7ab500d1a7466cf9b364cb931e38766151143322110b3640580002bd5ab5aa80a552953a5428d09f3e780013a6cd992e5cb6867664540031121ccaba91998007005f3bdf7eb9e78e37db6035cb2c6717adab4a52539440003e0f738006358759cea88776454003221109867615114223210bbaa9778777655045587766543322100aaaaaa98876550409dab5a527200230801eeedd00cbba999181793498012b0049e4f2a944a2532893c9a4b24a2d140144a25128742a14ea753aa0d02813f8c630739ee7340c0296a0988770161512423feddd9c9baa98007b7b7bdbcbc00bbbbbbb9bab9b8b8b8b7cbba999800700655f6f6f7f9f7f8f7f6f5f5f4f3f300f20000eff1eff0ef00edeeedececebeaeae9eddbb00ea03a73e603970e1c7800ddbf76ad5b75ebd9af500000006900033e6cc032e4c98f180c572e61c182e5fbd7aeddb802d5bb566c5898776665443320019f3e7809d366cc972e5b694da4b603a4e8ba1083dee0354abaa9877000655443e79e38e37d80d72cb3d33cb177877633454321109e79e69659238e38a184000081f7db6de71c75c6c001a659a666988776454003eefeddcbba999800e06b498934409876004540322110a9984447556544309259a592300088002171c81cffbddef000deb59c6317ad694a42709463003c0e000dccb777a99887dedcc9b9a9998760a6718a5ed6ad693948110020e73dc0034e762d67898776533432110088765540003112108773364454331210e7cf9f2000388001c376edfbb6ecd9af5eb0000000d5a74e8cf9f3e6ad40005273946317c1eeee0dccabaa9887778a89875565554300aba987700065511499a9876554333020f3bef8eb8e78dc0036000000035d34cf2cb2c70c2fbefb6ecb7778a8987760059248238a286181f75d79d70006c0000357be718bdab5222877665334332098733365544302018766555554322100979b97979a9898999897021c020005051810001041868018041861800401861a0020820060804104bb0ccb00cb0000cc0000939292009190908f8f0000888e88baa69778765440038383848382820000817e7e807f7f7e51b00ac002aa699289249e69a59640238a25e15d77e07de797e779bde759c631705a73aba9877666544002cb931e3c58b061c164059b376fddc382e5ebf7800009742040802e5cbe3aedebb72ddbb602d00b200058af5eb55ab56a53a74a95201468500a00797870565441911a3c68d1400158b21c486b2140a56809ca4e73e2f83dc09c9baa9877000655baec70c2fbeeb6c02aaea58f4236006808cdad8bdec220800001482181e7de79d71cffeb64691248ffac93ae344000c99c9002a2aba28007005651124232aa9a289e796696428a28008000b4002220323430a1330100313330110430c104108208028a8ca8628097dc70071c75e74108174214514581f21e20c00c202041008c1c1c41121c884fb18e7798de73ace00905ed6052b49cc0094630777cecdc7808c8b9aba9801113771121004249a492455200228a069c8a182086081f79d75b71b6800001906000b5ed5a5283294a5b084000aa2052736c66dbb236c0080118400d7b5cd0314aba97787705113221a4921c84b251ce2f6a56934a5328c4111282766253343210fc36f4963401ba9988888676050034c24104165191c651249248e7e6e6e6e6e6e6000000000000000000000000cce5cce5cce5e5e5e4e5cce5e5ce739ce739c8318c6300c02c006318c6318c6000b8001058360d816b5ad6084210d816b5ad6b5ac1b58210842108436002b4a99686766454003287766454003221100040c0002249fbffbfffdb6db591a4409877666544332110ffdd636d0040fb5b1b492440dfc37efddb76ecd9b35ead5a7480d0033800003365cb931e3c78b0e1c78f1dfc57c05fc187002c17efdf960254a93224488f1a3458b162429a98776666050343826884848383827f817f807f7e7d7d000000000f7f3df9f5e7cf7f1dfb76945ef83dcd6800002d8b9000686760151413d1a33e7cd9720001771ddc38b0dd79787650040311218847465541312110f7800ef39bd8000beaf8a986765552423201e00001d1bcb18a8992686765443332108772622533432010ff5b248d22008776665004032211ffbce58d12008667654433332110d64003489000b6db6c6d2200
end a9s
namespace a9t
def read (b p i : Nat) : Nat :=
  (p >>> (i*b)) % (1 <<< b)
def a1o (n block ob rb pb sb tb header data i : Nat) : Nat :=
  if i<n then
    let h := read (ob+rb+pb+sb+tb) header (i/block)
    let r := read rb (h >>> ob) 0
    let j := i%block
    let y := (data >>> ((h % (1 <<< ob))+j*r)) % (1 <<< r)
    let v := read pb (h >>> (ob+rb)) 0
    if sb=0 then v+y else
      let s := read sb (h >>> (ob+rb+pb)) 0
      let t := read tb (h >>> (ob+rb+pb+sb)) 0
      let aaK := y + (if v%2=0 then v/2 else 0) +
        (if s%2=0 then s/2*j else 0) +
        (if t%2=0 then t/2*(j*(j-1)/2) else 0)
      let ajE := (if v%2=1 then v/2 else 0) +
        (if s%2=1 then s/2*j else 0) +
        (if t%2=1 then t/2*(j*(j-1)/2) else 0)
      aaK-ajE
  else 0
def rows (n block ob rb pb sb tb header data : Nat) : List Nat :=
  (List.range n).map (a1o n block ob rb pb sb tb header data)
end a9t
set_option backward.isDefEq.respectTransparency false
namespace ahk.Certificate.a9e.a9c
private def a9w : ahk.a9f.a9d := ⟨ahk.a9f.a9x,0x1bf25a2f31f,0x202000c0201080010300212010c02445120824110101101000202080200080000280200080200086186d3303033231806018da3020200aee8009500054d0207001d0200080c003003009c8ca80d006a0200510c3269e000150d00260c00a2030007b700c00b66b9003000599a190202020c0d55042490300202000c120059000271000011d1020d005d0200080009341200590201086db028333300c018c63003400202000c1202086da010a80095020108001b2400016444520000ae1202080c303007000807100004000001006606004009c6310010004da45a00e0000266ae9a12ad4451f0aa0449291c0212010c0d5480248600999030001212010c020108001030120208020008005028000500c00580d035ad00128984020059000a51f2d2f30cf02015d986496630311102a0888012020800201000005100540024b018111300800cc2d001c005304d0003800212010c0000046186080fe098c0a80095b284595450a131000d22590d51802414040d5400d2a2089030187707803039c07400600202a20407554024960002000840654068b600721790000212010c0755402496000200590200080c30280703006003dc3035ad8616a188d34d4284d21443468d21211a21220d0d8540f05500c0a1404816db020200049800046db608993330100202000c020008000030c0a500120208b6401055646020b5a103004002d251040200089040209900e820c0a0004800002200070702c09800120208b2a610a800000504626d8282333092027bdad68802c7134d342002020208a664282469014df8c0f0009b0618d8b6506613712000a88680005400248000124041c0a5404998c4727163049ccf030c040202000c020108001030c0a540020108b4101865616030020208aec0210468114d12544012020890301898630b3b4a0c302c6bb6d86a00b0cb5ab50aa002c18b0212020c1202080050300202020c020008005030000c00d00202020c120208005030120008020108001028000b00c00001900340d8adf7d1a88880da6c181254000254002606c3cc4cc393a8a8ccc0a88880cf0400c0a540120208b4201055c28626c9599c9ac668531968658612a8444c120208003030d20200ae020008000175000005651212030c0201080060300200080200080006d3000063230000030e630d0222080d00a61404aa020008024451208269101018b812c85040d0a64088a818c0a4008095404496db2111a6967042d7192668105a806246340609a9eec4bb1a978b1a4f3b6d3b7b25d16f67b8ecda3b1212030c120208006030d0a8f748124440d8e2287616105012a8ab401240402008031244401202080030187006a06938006502491212030c1202080060301200ab00020108a296d3505d33d31202a304120208b5e6101202081202080050280b0c008092e4c8010048b6e141bb40a8120208c0a000680000c0a8f880a80081c0041960002071a800ccc0a88880410c1ba88880a80000ac00005306c00098c0678000a8120208a88880618600a88880a88880a28a00965050000700a200004440b5d6180001049a828861a610bb9b90905ae4b901202cb48b4802408e2e80b8a00480a8020208024140201228d000fba0988080daea1866565030a8884240a8010400501800554098020492480844646010210c430200a8c85040a88880913818000000a89980451400a129a090c088f040a88880d93818a88880a89980a69a00c159a090b85e95012079e81e8002401212030c8881844014081202000c02000800003000780780f0a8ccaa060128cc3090125200121000100000c96900006a4c900000a8a8ccc0a89180443400a88880a89100a69a0081598000a812cdc4a8818440442000444000000000000080008000a8240ab40d9e382368d00d4e8d0533435f0d272320531a0d3e0dc0c0582007500090360002a8aa80e4a140a85218bb0510300ff059f305002610409ae0a040d0a0004800db22000838c600002068022d0451d0a64048a9040202000cc00451008241998911010702a204d0a040485200120208ad00260000aa080b0662b580b738ce59600b38e78e0202a824c0a54048b62000d299a6125000268b45998055052dc09ec0005400248000c02004d0a00075b6007736300039ea61c812c064d41ac0a540d23600c0a000125440b5b6005539900017d09100809100a5c60000500002554091960044313000248611b400861be00cd0004285aa0870c04340003000a80104181008c012f984120208d840206d080040c0d0d980c0210408401802500012020891a6104432602626862300460288a0401202081430181202081202080050286b65065000a8aa80120208b6aa10004440d2a410488040221006809e032019007b4052806200c000f000275940d9b200f800c32a1b028a01a555dd3227753612030c12564024e230402104e0085501c2e177741341d68ef78c81d8f85548365a28312090a49900f8a204b020187a02003007e89680d0a2045020c8c0a000809500b5b6008a686000428c86b40dd3418834d00d68d03081aede8d8b8b9f8a0d3b3d0d45a2dea8a77b887ae2a808b3d6a0a84e285ce21212030cd084516186411212030c1202086de610333730708812c2c812020801d0e88884801202080030d8600363308401480c601212030c12020800603012d09980124040b2ca00545d50d0a8120208880104005028120008120008000010000b00b09465a90160ad14afac07801212030c12061800e0701212010c120208004030700d70d088a84a68020108805828d0a204120208b42010a5020020514020344d1212030ca888806d6400120008120208003028990c006012d09100124440b18600a88880a801040010cbb0919313b01a168c2391f69c683043487cd1c340c0831202000ca8010400103002028084020008a00a20500050d00202000c0251006436001242488881848058289709905049c0d480a0d212fb04020108dae610124440a88180403418cc0c9030f888ffc0024140db6c00888184d0a61048c060cc1c0140ce439b06006590675817c0a8a8ccc0a8010400301812a88880a88880a28a00505a50a0d000f308a80000d86028a89180000000b1ca00cc646000930d730000a8a8ccc0a88880c30c00a88880a88880a28a00c0c0c000a8884040a88880413418a88880a88880a28a0050595090c80adc81a0b2617165a69a9d39b319668d1a4e4e8431841a1a1a0202000c02001160064112a8a86012444020b81ba07348330202000c1202086c20102d48a2a88880828b45996065054a690356050202000ca8000400003000e0582212540086874571703505a812ed04a80004d406081202080001046d96083331301018c6d1c9b20c30cd0d2ad2a802ec04a80104d43020a89a4248a88880415428dc2a20b0a8a8464812061800a050e4292400045100866100703141d65e078481a82dccd1a88880c30d1c120208d8a68068a600321630001612010c1244406d8600a88080124440a0ba18999390308253380060d3325a40078068cdc1a711cf470202000c0541442c1208b812cde6d0261508a06182128141f412ff3800010400662b120208020108005010060500b0018050396ea8a8ec60124440d73358a80004d0a2044830082203709000d09100120208b04018124248a80104801808ba0a40905a810202c068a6906a85a802d05100a800951004c912a8474c27092a0160b20b760a68c0123208889180441600d2a20812045901865180379161460674de75a8c0dc00000000d30600000000c0a000480000cac69060a800c0c0a88880c10c00a88880e4a000a80000c2000000cdc000366d8b200000d4cd9ec8000003498d9e9da284a20d130d4f275448451034260d029a414c3600280040b00288404c880004000030000b00d00212a984d0a000aa8a002d5100f0aa4051421824261060111a66b4c01202a304c0a000b46000f002f304988284d86420cc062740c088f0481602281820a88800042600080000100c0000b0ce40000220759a00a2845b0280400c244144201233260080008800040030db000803d307a8467fa888804155b605404207002a800892400b42222000b24050a800ccc0a88880c30c00005400a888809134184423c03000a8486036020880281002510036020891c6104434302021070182001040d07aa42aa5381b53caa32a05c05000766040883218d00300a6a80015018b65003055a500000208ad88804104ebf8aa80a899804514c32121890910441426e900a844401742408c3200ad08a22f5980669a00a1517000d0a844a20b5100843018808145d2a20049a0e0a7390390bb869035a071b71b00d3400290410c07400020403088120128020008000028000007d7ad9842430044408d88009200191244406db6003336306018c66180c0d036072ad0a204682608a800150001156c30619803914180d051000f5180241418f8aa000d5104b4101855010696b14010192658500101a81a2c14001006a11a16056d0188944294a812cdc4a88884c30c08a8d051080544629082aad4d0d252a8a8ccc02d08a201049a025000d0a440898600623030003446d1824002a8a440124440b4b218c002f208a80104d996cbc681331326e856801b5480860a00004440c0a410488040a7160160c9c2e004c066c068001b401200230ce4a000546030a8a8ccc0004440c30cc09c6d6300a800c0c0888080c00c00a88880a88880a28a00c056c060b64ba601a0000000000744626c8282a8091402554024c220991410402d00acc0005104b4301800051517022a002092bb020292b2c1100922c330340022429d8405d0008482800208aa1256402cb36de8adfed1120019d8005966808c3c12128984a89980469a00c0a104a899804514002121b0009cc4d582002f12a20c005000b40000c0a544c0a000480000bb000000e800002ac0a0006c3000980015000000618600996060004e0cd301a0b6d18d180340e4e4f610d0a4515a0301e007f295125400d8800066100008f8c0dc20c0a100481000365a40c0a440488200881010009cc2008000f800fcc0125208d82018000115908440618600cc303090c000f000000000d80000d0a440000105b410c9cc010311ce40100c21b6d0010030415b89d81760c0812d623b013b03010175b6a8401ae80c02013acda9300193003004011d63692600149800c00801021201260544622087450212010c0201080010300001ac7c12ad44511202080029141202081244402082001618108009828be5191212030c1200080060301202030c120208006030000d00d00202000c0200080000300201081200516186413030310118060184010c00c0cb40340d0200fba88884618d8e12a84440e020008a08c342404d0d0d0d00f3daa288482c180200081200510006418808c19142008605a11212030c120208006030a801040d00a600068a006062120212020c1202080050301202080201080010d300016323002619bc4f8a24e298f9cf44889a24c3d3e9a8d05dc0120208934c101202002602554024974511113707e812fd04120208db2610d0a640120208b45018ccc590306318585074a8d85140075462908882025400125600922000a446a8680202000c12020861a6d3020108e0a8406d820096381000b9868b80005c60c85ee02ea812cdc40044402082201202002602010800115500818525a800ccc0120000000000a8010402010800402000060060682a6ac8d20dd852c0d0a64488dc08000451a88880420904a84bc4040200888089809640044a005440b8000490301884038070b9003cc4f15c40036511d12e10003338dae38c04008c196335631212010412020801c0e0a800eec04600610002d900a0133198a8e84098061416b058f0aa40120008b6881055594790296e97412e02d0592c1202081041708802082812020802b1687b5b055012128384a88080adea00880104646860290280b9201200a625808800518498a6b0290202000c2548626106820202000c1202086db61033973970a8d052083652282426d3a801041202080040200708098901ec805909000000000055006590001202080005146096483711311012128184889104444020005100e8a10090100084016000851c1300006a1c221800003485822bd8005e028840400241482192d8000202080200080050e8800883a012b089800001040010080044400200088208104047407020087242e02d008cf300005500339e000514b80004004120666904908802e204004440d5d600a808104200190001190000066600000698cd00000036a18d02058891a8010400301800ad8891a8010400110c000104a400070015d0a00449b120d28041c000150180cc00306aa6000606a951a80002080601280050a8990296000011000a4500006105a8a8446298848040854500444012000000000086708000419a09800069a75a9c00006a69a9a8400000351a351ac8ca00c8b08686b617732800c81206001c2750622402b2121201049800046dc608837489191298414c120208804810120618988280405428a66aa050a9a8aad8b6e800f208120208d9d61012120104004451618641dd303191d203332d125000258000000004120208003020779666663e926318c6c1abc6c311b10202808427012a0010a202d09a00020108b2d610547839b002c09880e8a9844934181756000201089050108405002091005803000212a1048881845444201202088881844054282b052050d0a8f4682f5920d93080a8888012444020b218cc1960307b02930060b0c69fa800c05830d1fcb981e637a8444c988295403471120283841200110180c3007003038827082902011900106917022a02051900d051001701b1682876c170d012f30812540038e0281202080204190080697c706151a802c004c0a55548b64902500036022991a691443232712646218a411190c29ea4aa98020b281600080060281298a34c524451a182c1703013012605003d02001960367100444012444020b21810131737082037406e12128384125608a5a010d0a6501b5280b42400550820808098424aa81104841008a80104f8a8806d0400a320200094840780006da09da000007339c37b800000394e3837cfd000d012561924e8a9804a9600a89842400200088058189905407012000822124440628745c0a144070108b4481055049b2b2d8044ae8b0000000000444061860000a88880124640a2aa00a0a2a0000600000c88010400303002554099968044a400211920c01042f101a08316df900340c002fa84020008d8002012008880c0a54048ba002d1350b088b8c5c01202080040dba88880120208002010600a60993680a3370912a88880124440a28a0088818402404121820110361001f000f308a88180d9e600124440000000820800cc4c906063093701ae3341243a7c8eaad2824b2d5935c80df8699b020ad83012f0a8f440020108da3810667a4790c088f240024040d9d800ad8184a80004004020cc9ba0409b137502c00700023fa880804055b6a88000004440a08603501b3ccc88ad465900444020d32ca8081012000862861070707a2a380e03e739b668c0919659c0a8c8aa8994104cb168a8c0e0000f510ad5b612653a30c2a8984140d200190188d199041000000060361b660330839ca1780103ade85648d08245925809020119d08451408269a0a0167700d85148d0220490480b00001500010400110c000106790000101a89b4000101a51d5a00001b268a1d2d000001c39f149f16800000161e95aba50b40000001a61a56a9a5170d007302000800099e020088a2020008000b5500005d2d000200081f02aa0034aaa8010402005161864130308808180609681a0212010c0701080040300002000812445120824170707101a82d0cd10200086c3c180d00a20d44a2208b459919c5954a429615252490493056f50d0788f712564024a38612020026f8a0006db00033338d0d1202000c025140241230d0a2000d04a20186c370377303382073e9ba05a84473a88880820986a8010402010800102000010c4cad120dfbf00055600c49a801040004516086413010c7071802061c070c0a8033403406f953e18d2834d012fb84120208daea10363605b6d0a4106a0b85ddc0c6059a02eb24d0a2044aa160121618766a4072520088b8100042328ccc120202000c2d08a601048aa800810001046d9a0863318818d00200a612020800215512000807002a0030aa6668625231a08ad4b5186408ced6ac12a8888027414820321812a888a2020008000010007007a00202000c020108001030d0a200024148b416105561602029681300404005301902000879b610c8a514c0a4404a0723924034430202a004c0a55548b261075500d0a6408a4600427477a720a243c55010244481a290080a284d1885610402450476620a6107f859b3000104029b9e12c0502cc0a54491b60844c33d1dc0f85980c0005592c249c004551602086e3810aa4a70205288a3e85a0202000c020008000030e800fcc09894804484c3211023031212092c0250006686008801042d08a26d0482332022627b9cd788c23ce7cd8b577526c05cb0025100241a00262d045df0aa504a28402242417012128184a80104a19a08024440004000200018100000307be208806000000000d0a64049a6000251001744482086d3189836632dc0500012564024a2d82640400204188180507778712039ce8384501c71c81da7500e1c3880faa96a1212030c0100020000321302032fa809140160767076716602a8446e12061800b170a8888002414920321910091bc1a0289a2d8102a88880020008ac3010120019024440618600306066066602003ef8a880490400e8a880f08045540219858016314150d099a120520d046981250200370000040001a6a8020028980491608643301031b32612a284c02104b5da08075540d2a64048a2002b12107012c22080f007529187075400b180c0c02104124440348200ba1060002d17013bc0a0006c4600ad08a60000156eb149335a0661c0dca034c17036ca6da1aa380de8a6cec3361c03710a71d406d40e00ce2d938b500cd4120f00660700620009452d122df7001000070d8601606c0c2d5221042d11040410082d000000110404100801616616004c136439000008a2000000028b450002a288120008b45aeb550553532dc05cf307006a830d960200080544626cb68233133c8c948329324c49c05c48c70c36e05cb0d88491933441d0f85b60f00001800943b000980825f86e40f8a2154b28cb880004a8000401b0e000c3a949001a3b5495069849b290001502818d762a282d082202868200503c0b992f04690951846c3808980415a800110207040060a606000c056418000180c2f02f00003008ebc02f2f26a43798968044a586c0c0700817520898201096829d2d12984b6c0d5082868942a808149882804c342023b3ab68b4eafb2cc8e009feaac0a040db0a00160208d8a69069d640ccc5b6069800ebc0d02614d6e04807152805002600074b00b06716ce720c1c26659bc0c25062882d046940644028b828d0d2f9845222081820e30682b747a8a84440025100843000120208121208045028010506566ceafc18a600e85640e888959208496429241202491426130506377709d859c000445132c2db2d1104a808910186c300307909001a082409000bc04200200003200cb6805700006400655a00570d0700372d1000058786400008a22d08a2028b4500a0ad0d002d04512d000002090400000000000000000000a0aa0a002e0be81ada2df7ddf000510002410d2d04f3000000020d8600408808c82d08ea4021040a9d6d2d08a2400451028b4500b0cb0b0016d655b50002db3156f526e85cb2065540271b9d1fd0a3c02f5100b59c0055316dac00c0a200e8a9804996c32d08a2c084516eba413393990918e039e819000008a20901040c100852261840241008804002606606094012082d08a20186c32d08a200045100824100909909002609cc13000a80b7403300015505ad28330d070037d8a0914834412dd2a2040000000006c300009808f0d851a2800414018b4d5220002418200500800190bb0b0052d5d5b5d006f8a6ad08a6daba8a00554005554090c20044b4b808524018a25220000a8b450011045204510182c100b0bb0b00300c54150006279559d50d122137d20059000656d826f4d6260069000d250007a49507d0513307046a11879600554012500030401814040c3c090040306cd8f85562f8a8914944412d08a22d48a2228b45105057071f9a61442400001400c32d01040004510082410010110100020084010000400410010000080020400100000100010100010000002d500805aa0100000004d50040135401000000008d50020067f0010000000010d50010016a9001a88880004140a01a00000000000000000000b060b600000000a881804034180000000000000070507500380ab39400244040888080800800000000000000600600a000a0000000000041442012080000000000000060066000a8006a800054002254000002041898828040342898061412061860d650301931b0980614120218605650004440060180480030017000074006c0160208000000618600000000120000000000909090000001040000000000002408200000000000000000a0280a00005c06805c00002e00d502e000000202000c020108001030020008120008000028000700c0a802020800444020d228020108120208004028000b00b00000b0032012a8444c120008000030020008988284402428200620500202000c0600280000b0a88880a88880a10a00502058c0280402a2401400801484801202000c120008000030124440120208003018000300c0a8a8ccc0000000c30c00a88880360a280130980026026000046008c0a8a84648a80104005028004440120208003018000b00b0a8120208a88880610600a88880000000a28a00908090006810068000680220680000340042034f2300a8a8ccc0a88880c10c0036424802444080d82840864660a812cdc4888184404420120208120208602610300a30a01801318260a8a8ccc0880514009048a88880a8000400301800070070a8a8ccc0a88880c30c00a88880000000000000c0c0c000681a0680007406807400000288424c3640488058109802040201080010e0000106801206001c160208002030124240160208805810400840c02000e202a08898c1c000011400405812424000051400d058001a0190000114120208004120160208240000005028000a00a000016002a0000016000b8000000330001980000000870000ad0002000802000020,0x5098382284c20114261b08a130e045098742284c3c114262608a1314045198a82284c58114263508a1317045098c02284c12194263708a1319845098e02284c72114263a08a131e045098f82284c80114264208a1336845098443284c2e194261d0ca1338045099c822c4ce2216267312b133c0850989c3444c00ea2260275113023a8098358444c0cee0260f6101309b08098558404c12c20260561113063a9098022404c2ec20261961113073a9898027484c0512626039d11306389098122c84c0d114267508a133c845099ec2284cfe114268408b133e08509a2022c4d00216268410b134408589a2c4284d16114268d08b134689509a482284d30114269e08b134888589a544ac4d32216269c10a135184509a9822c4d4021426ab08a135884509ae022c4d4625626a410b135389589ab04284c8a194265d0ca1336865499443284c6a1a02621610130fb080988d8404c4ec222610770130eb0889849d444c26e2026256101314b08098ad8444c1ce222614751130ab8889821dc84c1112226087101316b08098c58404c5ec622616774130458889861d444c34ea02633610131ab08098e18404c72c202637611130e3b8098756c04c76c20263d610131fb08099058404c86c6026456101323b08099258404c96c20264d6101327b08099458404ca6c22261d751130db888985dc444c32e2226047111306b690982a2504c0152626099d31306ce9098562484c0cfa0260d591130433889889d444c48ea2261e751130eb8889871c444c3ce62262071113133a889889c444c40ea2262c77113143a8098b56444c5cea2263075113193a8898d9d444c54ea226247311315389898467504c1d628260ab131302ce889899c444c2eda4260e8b4130258a09812a444c50e242619893130acea09832a443c08ea01e0f6310f033a8078258403c22c1c1e223ee0f121e8078018403c06c1c1e0e3ce0f081e8078158443c00e9c1e063ce0f001e707828f383c187a41c007f10d00345870004383c2679c1e153ee0f0b9e707864f403c0ec221e0274e0f011e70786cf383c387a01e0d60e0f0e9e707878f383c407a400007d1000034a00002abc38149281a00a930e004a9800025c838010241c027d2000040900009f3c381891f000a4af00062558703442c381e2161c1110b0e098858705442c382e2161c1910d0e001660700082c38042141c0808a0e050450703023c382c91e1c194910e003678704123c002891e001648f000ca4886809a440000da01c005d00e00aa880009a400000ba0020154b0e0e0858707442c38362141c1708a0e0804507048228382811e1c1448f0e07247800392a8381c1161c0610b0e000a78707523c383c9221a066b10d0634880019a403818ba01c0e5d40e005698700644c38013241c0084f0e00227808013bc380c89e1c1b48f0e092478006d23c002091e1c1c48f000e2460705c8b038264181c1520d00001678700133838007da1c002ab0e100858708842c384a2161c2710b0e14885870ac42c385a2161c1e10a0e0e0450706c228383a1141c1e08a0e1004507064228b8441181c0f20c0e089160703482c381c2961c1014b0e010a58703052838001941c030ca0e028654701c3383c5e79c1e333ce0f1a9e7078dcfb83c7079c1e393ce0f1d1e7078f0f383c7c79c1e403ce0f211e707910f383c8c79c1e483ce0f259e707934fb83c9e79c1e513ce0f299e707950f383caa7dc1e563ee0f2c1e707968f383cb879c1e5e3ce0f301e7078b0f2c385e2561c3110b0e098a5070a02a8384c1141c2408b0e19885870d442838541181c1920c0e0d9158705452c38742161c3910b0e1c085870dc42838601141c2e08a0e1604787081230383a4181c1c20b0e0b8a58706452c38362e01e216100f11b080789d8403c4ac201e296100f15b08078b58443c24ea01e1f6110f0a3a887859d443c30ea21e1a7510f0e3a8078c58403c6ac201e376100f1c318078e58403c7ac201e3f6100f17b18078cd8403c76c221e1d7510f0f3a887881d403c26c221e087500f0ab080785d8383c627a01e196300f0db0887829dc43c18ea21e0e7500f0e318078758443c20e9c1e263ce0f141e7078a8f28381219e5c0d4ca0e088750702c3403824b9e1c0f4ce0e051e887001c443800ca01c0060b0e258858713442c389e2561c5110b0e298858715042c38aa2161c4910a0e230450712822838901141c4f08a8e288450713422c38ac2161c5810a0e2a0450714c22c38b42161c5d12b00248858013442c009e216004b10b00288858014c42c00a82161c6310b0e328858719c42c38d22161c6b10b0e36885871bc4ac38f02161c7c10a0e3c845071d422c38e02161c7110b0e398858717c42c38c22541c5a08a0e2e0550715422838ac1541c5808a0e30045071902a838d21145c6d08a0e38045071c82ac38822161c3e10b0e218858711442c38782141c3a08a0e1c8558711c42838801141c3e08a0e1e045071102283884116003810a0e1c045070dc228386a1541c3308b8018885800bc42c005a216003710b001a885800cc4a81c6e1140e3508a07198458010c42c0082216004510b0023885800f842c0078216003a10a0022045001082280080114003e0aa001e045000e822c0072218023820a0717045000b82281c72114003908a0018045038e0228006e114003808a0718045000d4228006611e001d48f00092478007923c004091e1c2248f0e122578008923c0048918022b20c0e15906070848b03852418022922c0113906070cc83038624181c3520c0118906008d48300466418023720f0e1325780099230385e4181c2d22c0116916008bc830384a4181c2320c0e139058007442c004a216002010b000f085800ac42c0052216002710c01129060088c82c00442181c1e22b0e0e0a58707452c002a216001b10b000c8858005c4300442458021e20c010e906008708300436416001c10f0e1d247870f123c387c91e1c4048f0e21257800e123c007291e1c4448f0e232478712123c389491e1c4c48f0e272578714523c006e9581c3920f001aa47800a123004724181c3a20c0e1e906070dc83038704161c3714b0e1c0a5870e452838761961c3114b0e178a5870b052c38542961c3514b0e198a5438b022c006a296003314b00188b5800bc52c8058294002c08b0e140a58709852c383c2961c2014b0e120b58708852c004c296002a14b00140a5800905ac0044296002014b000f0aa00002b4c00053281c02ad30e014c98080644c000132402028524e01429070161453808e621c027120102c2887019c440008e201c195d20105c290701e140380ec2000195d1000538880039c443818e201c0d6100102b0900019f440018e22000d6cf0e1ba47870e123c38729201c205f40d0ed48070797c0383ab9e1c2c48f0e17247870c123c386491e1c3548e0e169c80703d844381ade31c0e7100e08b080704d8443826e201c156100105b080705d8403832c201c1b5d00e0e2e80706d8403838c680000b140001589870027cc38073e80004b130102cf98080e744382ae221a146b20e034088704db4838051241c0b7910d043aa06822a50380d6281c04b130e03cea07002c5038014a61c008d30e02ce90701a24838111241c048910d053a887021ccc38052a41c0079300014a90700224838050621a007500e002c9808027480005124020079200004490000a0400000b221c086710e0838886811d40381ab221a027510e0136807011644340cea21c066d00e04b0807009740380cbde1c004910006348000497400028ba000105d00e0a2e807041740002eba01c175cf0e0ba678704d33c382a9de02154cf010ba678086533c385091c1c1d3cf0e0ca6707070f3c385491c1c1e3ce0d161a7800a923c005891c001d3ce000c9e70006cf3800387a0000c5d000072f78704533c041a99e020f4cf0108a678084d3b8382079c1c133ce0e0a9e70705cfb8383279c1c1b3cc010a9060084482c0026216001110b00000858003442c001e218021920c01099060083c830042e416001d14a0e0b869008021440000e2200027110000327800191403806c1e00004500e02b0707030f40380eaa0020756f0e02248008018400406c1c00003ce0e071e700028fb8001879c000e3ce00081e68003ca340000518420020c01069068703ca2c381029a1c022cf0e0aa2700054f3c002a89c00173ce00031a706850d35383851c00133ce0d031a50703433038183941c130ca0e0d86706800d38380c79e000448e00001a707000e34380c59a1c0e2cd0e021460701c83038083981c0220c0e000e5870105ac39162161c8d10b0e488858725442c39102141c8b08b2e42085872644ac39382161ca010b0e51885072342a839241141c9808a0e3d845039b42281ce01140e7208a0e3f8450721022839101140e7908a0038045001b42281cea1140e7b08a073f845c021042c0110216008b10b00468858024442c012a216009910b00500858028c42c0138214009808a074904503a602280124114007908a0039055001d422800f61140e8408a003f845402102a81d101148e8b08a0746845002202a80116114008d08b00318858019442c00ce216006910b0035885801b442c3900216006f10b0038085801c442c00e6216007810b003e0858020043020d2458026520c0838106041b483004d2418026d20c01381160419482c1cc02960e6414b002d0a58018052c00c8296005a10b002e8858017c42c00c2254005608a002a8450015022800b0114005a08a002e0450018022800c8154006908b002b0858016042c00aa214005308a002784500144228009a114804a0aa00240450011822c00702d6003714b001c8a7800e923c007891e003e48f0020247a01112bc008491e004648f0e29a47871512bc009091e004a48f00262478013923c00a291e1c5848f0e2d2478717123c38bc91e1c5548f0e2b246041548b0389e4181c5120c08299060415083004a6418025420f0e30247069c4d3038ca4181c6922c0e2d91607174830b8c24181c5420c0e2a9060714c83038b24181c5620c082b107001c4d3004c2418106120c012e9160416c83020ba418025b20c082c9060095483004ac418025920b002e0a58397053038924181c4720c0e229060710c830389a4181c4b20c08289060093c83004a2418024d20c012590600924830048e418024522c01219158010852d1c88296004414b07240a58391852c008c2d60e4214b07200a5008ec3280054154002808a00130458716852c38b02961c5614b0e2a8a58715052c38a62961c5114b0e278a58713452c38962961c4814b0e230a58711052c1c9a2960e4b14b07278a58012052c009e296004d14b00258a58016052c00ac296005514b002a0a58014c52c00a229e1c624af0e322478719923c38d091e005848f002d2478415933c209e99e10514ce0e299e707144f3c20a899e10554cf0829a67871a923c38da95e1c6f48f0e3824707170f3838bc7dc1c603ce0e2e9c707168f3838b079c1c563ce0e2a9e707150f3c00b891e005e4af00302478018923c00d491e006448f003324704174e3800ba71e02564ee072a1e78095133c04aa99c0e533cf0037a57801a12381cb47dc0e5c3ce072c1e703958f3800b07de105d4cf0830a67809853381caa79c00553ce002b1e98093e44c047f2200e375f0071c2e78711533c38869de024f4cf0e1fa77870f533c388299e02494cf0128a678093533c049699e10474cf0822a678412d33c209299e02454cf0123a67841353401c6ab9e1c394cf0e1d2678410d33c04869a000355cf0e28a678713d338389e79e1c474cf0e26a678712d33c389299e1c544cf0e2aa778715933c38a699c0e4d3ce07259e78094d33c20b299e02594cf012ea670014cf3800a879c00513ce07289e70393cf38009079c004d3ce00279e70012cf3c00a691e005448f002aa478015923838a271c1c4d3ce00289c70712cfb834906dc1c463ce0e241e784105338009069c0e483cf081ea6707100f38388479c1c443cf081fa67808fd33c048299c0e423ce07221e703918f3a008479c00443ee00231e7840e933c206699c1c393ee0e1b9e7070f0f38387c79c9c3a3cf011d267808cd33c046a99e02374ee071c1e7038e4f3c047a99e02394cf011c267000e0f38007279c003a3ce001e1e7038f8f381c8079c00403ee071e1e7038e8f3a007c79e002e48f0018247800c923004824181c4120c0e1f917000e8e38003c79c00203ce00121e700088f3800586dc1c3538e0e1d1c707114e34387459a1c442cd0e28967070e0f381c6e79a00352ee00229c683944bb400a259a403a2cd0022167000dcf30047e418023d20c011d105838e85ac0036296001914b000b8a5000902280044114002008b000e0a5000782a8003a1161c4214b4e200a5838f852c1c78296004014b001f0a5800f052c387c2961c3c14b0e1d0a5800e8528385a194022d0d00e1aae8070dd7403870ba00e395d0001c2e8038e97401c78ba000395d0001d2e8038f97400078ba00e405d0001f2e800101750003b5280022a920805c2900836150000d62602079d20105bc9870ae45034455201c335d3001f4a8070e97403872ba80006ad400045490002a2480019124000889107063a880031d4c38193241c0d8510d063a886839d443420ea20e0e75107083a90003a244001cee20e1275100083a880049d441c36e220e1d711070f38880075c44003ce22001b711070e38880071c403878ba01c3e5d00e202e8071055401c84ba01c425d087222e8001097401c8cba000445d00120aa803921740008cbe000485d00e13ac8070bd840386ac201c336100e1cb08070dd8403862c201c445d00e1c308008cd840004eb2010316100118b08470b58403856c201c296100e13b08070958403846c201c21611071038880081cc0203ec2010256100811b0804085840045ec20022d6100816b08040ad840044ac2010296100115b0880089c440048e2002296100111b080409d840044ec281c09ad40e0158a07012b4c38093280000a530e06cf98001a54c381f3a21a1a7730e034aa0000abd034055281c00a140e0352886871d443836e221c1d7310e0eb6887079c44343aea21c1c7130e08c8887065c44382ee681c0cb140e04589070320cc38133a61c089930e05ce98701644838130e41c0a8920103c298003234c0009326020591100053a9800023440010ea41c0c8910d093b90703a248380cfa21a147520807c2883851d44342cea21c176d1070bb8886861d40383ec201c1d611000a3b880059d441c2cea20017711070cb8883861d440032e220e1a751000c3a883871d441c3aea2001a751000e3a880075d443840e221a1e7510d103b883879d40203ac20101c610080db0880079d440040ca20020750010fb0800885840043ac28000cb130108cfa00066b50384b5a80008b130106ce98084644c001d32600089930104ce90004624804230a40015894000154a00002850000d4e4000c8120e08c4a0002eb480022fa81c10b130e08ce907046148382b1261c0c8d2010ac28000b17c0004cba000205d000142e800089740003aba0001e5d10009b8880041c44002ae201019610000e2e80086d8400432c201c2c5d00e132e8070a17403844b9e102f4d000122f807091740005cba000305cf0117a68000a973c045a99e02214d00e172e8070c173c385e99e5c2d4cf0e19a67870d533c38629a01c2a5cf0e14a67970ad33c385a89e1c254cf0e11a778709d33c206299e1c384d0001bae7808c533c386e9a000335cf0111a67808ad33c04529de02274cf0016a27000b4e38205a7201017610000dae78089533c043c99e102d4ce0e151e7038a0f381c6679c0e2c3ee07151e703898f38384c79c1c243ce0e111e7070d4f38386679c0e313ce07179e7038d4f38005079c00263ce001a9e7000ccf38006279c002f3ce00161e7000a8f38386279c1c2f3ce0e161e7070a0fb0385839a1c262cd0e0d96680098bb400365da1c3328d0016166800cca3000583da001c28e000a1a58004052c001c296001514b00098a5000702280036114001908a0e108650005c228204219402210d0010ab08000356c8000912400068110009b6880051a40042ec24000689100013b880009b440000ea20004751000336880019d3c383c99e1c214cf0e0e267870753403836b201c1956f0e0da680087183c043899e021d4f0000dac8008655bc04369a0020f6110004328008458400426c20020d61000022c700018f3000183d6000a14b00060a680010ab00000396000414e0e101e607064738383671c001b38c000c8e50406c32804361940e1408a000a0450085c3a81c24114001208a0008048000097bc380499e000048e0e021c78701d338381a71c1c023d100033980401d840000cba0020760f01012678081d3381c0479c000d38d000716700008f341c0c59e000050e000020680018b38000071c100438d010019700010e30040e418020220d00011660001072c0004296000014b000108580018428001c114020d0ca00060450084c32804161d4000a08a00040460000092c0000314000608a0001045038182281c08114000008b00030a50082432800081140e0208a07000450081c3284d7611426cc08a133e06509a8c3284d1c19826711cd132b148099518404caac2026576101336b08099a58404ce2c20267c610132cb08099758404cc2c222639751131c3a889901d444c88ea02665610133a308099e18404cdec2026806101324ac8898d1d444c74ea2263c751131f3a889909d444c8cee2264875113253a889931d444c9cea2265075113293a889951d444caaea2262c7111317b88898c5cc44c66e222635711131bb88898e1c444c72e22263a711131f38889881bc44c50ca6260f950134230889959d444cb0ea2265e751132d3a889901c444c84e22263c711132238889919c444c66da82613b32130a40909855f444cc4ee426228121311449898667504c2951c1e623ce0f321e70799cf383cd279c1e713ce0f359e7079bcf403c82c1c1e843ce0f441e707a2cf383d1a79c1e903ee0f4a1f707a60f383cf679c1e773ce0f3f9e7079ccf403caac201e576100f22b08079258403c9ac201e4f6100f28b080794d8403ca8c601e436100f23b080792d8443c44ea21e247510f143a5072e022839621161cac10a0e5584507278228b9461141ca608b0e520858729c42c38f22961c7b14c0e3d1060721082c38ea2dc1a9234d0e43146071f083039004581c7020c0e39116071d88b038da4161c6914b0e320a5871b45ac38e02d61c7214e0f501e707a70f383d427961c5c14b0e300a687158a30b89039e1c7148f0e392470719cf3838c47dc1c643cd0e2e167871cd23c38ea91e1c7748f0e3ca478716533c38ba99e1c614ce0e349e7071acf3838de79a1c6d2ca0e28865071143403cdac201e696100f30b08079958403cf8c201e716100f37b08079658403cbac221e427510f233a8878f9d443c80ea21e487510f1a3a8878c9d443c60ea21e2e7510f153a8878b1d443c4cea21e387510f1b3a8878e5d443c74ea21e3c7510f223b807a018443ca4ea21e557500e232e9870fe440387ac601c485d00e27ae8071297403886c601c416100e1fb08070ed8443c9cea21e507510f263a887929d443ca8ea41c157d20e0a40a07076bd038335a61c159d10d113a887089c443848e140ea308a07530450028c228014c1140eab0aa075884503ae022c015821600a710a074f0450027822d01482541cbb08b0e4f0a6041e883004f44160e7914b07390a5871fc52c1cea2961c8414c0e519158726052c39242961c8814b0e458a5872345bc00e291e007348f0e41a4707220f38391679c1c8d3ce0e481e60722083004f84581c8b20c0e469060724c83039324181c9e20c0839106041d883004e4458027620b07368a5839a452c00d22960e7014b00368b5801c052c00e42941c6d0ca0e2e867871ed23c38fa91e1c7f48f0e40a47801dd23c20e299e106f4cf0e442478722d23c391a91e1c9048e0e3d9e7071fcf38390879e1c6d4cf0e32a67871a533838da7200e4f5d00e2c2c7871bd3bc38e899e1c714cf0e3c267871f133c390099e1c844cf0836a67841a533c04da99e02694cf0832a67809953381cce79c1c713ce0e399e7071dcf381cd279c00623ce07359e703980f381cc479c005c3ce002f1e703990f3800c07981c711ce072f1e700168f3400ac51a005c2cc00240e5041143401c94ba00e4d5d00728ae80012974038a2ba01c535d00729ae80013d740009aba000515d00029ae8039517401caaba00e565d00e2ab080715d84038a8c601c545d00e29b080714584038aaba01c6d6100e32b080718584038acba01c585d00e2d2e8071357403892c201c476100e22b08071358403896c24004e8100e27b080412d84038b2c601c5d6100e2e2e807179748389efa4003e7d00823b1804125840208ac2010436100820b0a00102a5000555281a2aa940e15d69870d655038635a21c2c7110e17b88a7099c443448ea21c317110e14388870cdc443470ea21a367510e1ab88868b9d443458ea21a2a7510d183b9038662480033124001481300084d98708a644344cea21a287530e084c90706624c001f2e81c0fa130e07caa07036b402070c201037630481cb08008e18400472c20103d610081fb08070e96c1046ec60103b610081ab08008d58440058e2010336300817b08800a9c44004ce621c2a7110014388c005db28201e194020f0ca010286504000328040619402000ca0055845002c422801701140ebb08a005d856042f082c014c29810b220c085c10600ac883005704160e9e14b004f0a58028c530214641810a620c0e59106042b0830054641802a620c01561158022c5ac01242960e9214b0e518a583a605ac013029c009234d0043146042348b0051a418028020c014210600a2c8302132418109e20c014c90600a788302126418029320c004512600a2082c011a2960e8d14b004b0c6072988303958414107c0cb003c8a5801d452c00f6296007f16b00420a58022053c392891e1c9848f00442478022d23c011a91e10914cf084ba678727d23c394691e1c9b48e0e509e707260f38393879c1ca03cf0052247802a523c014291c0e983cf0057a4703a70f381d4079e009048f014ba6703a50f38012479c00963ce004e1e7801fd23c010691c0e843ce07441e707250f381d1679c0e8d3ce00411e700218f38011479c4e903ce00461e70023cf3c00f691c00773ce073f9e7039ecfac00ea31a006d2ca0e3e065041b432820ba19410510ca0136865009f032804ba19e009448f084e26780a7133c013091e10a14cf004fa5780a8533c392299e1c974cf0148a778026d23c39109de1c8c4f00e403080397174000b4ba00e5e5d00e34b080017174000bcba0106d6100e37ac8071d184038f0c20026d6100037ac8071f184800c0fa200607110032388801a5c4400dae2200707100834b080415d8401cc0ba00e645d000302e8001917c020cac201c716100e37b08039a57401cdaba200727100034ae8009a58c400eae220079710013a308001b57401ce0ba0027160f084026780a0133c210899e10884cf01422678423133c051899e107c4ef014426704218e38010c720005858e0e431c80015174000aabe00e585d0072d2f80415584000acbe000585d0012bb080415184020a6c201051610012a3180095584004a6c1e10744cf083c267809d133c04f099e026f4cf0138a67039ccf3c04f899c00793ce073b9f6871ecb3800fa79a0e7b2ce47379e7041b4e381ce27dc00713ce00399e7001b4eb400f659c006b3ce00339e7001bcf3000e239402510ea01228690018204800e7026004d9520e39be98097e44400a2e22004f7110d2c3a886955d4434acee20053711002a38880155c4400ace20026f61000382e886989d4434c0ee21a5c7510d2f3b886969d4820bf0a20e58751002d3a880161cc400b0ea2005a7100827b08041358c0049ec20024d6100125b0800925840048ec2002456100121b0800905840047ec20023b610011eb08000e964004a2c201059610082eb080096584020c2c20025d6100130b08071817c038c8b9e1c584500e34ae80099583c00b08a600359910019b88800bdc440062e220035711001bb88800e1c443480ea21a427510d1f3a8868f1dc8047f0a2003c751001cb8886931d441c80ea20e3e751071f38883909d441c8cea20e4875100263a880121d44008cea2003e77100213a880111d4434a0ea21a527710d273a886929d44348cea21a487510d223a886951d441c98ea20e507510e27b8887145c441c88ea4024f85107293a883955d441ca8ea20e4e75107253b880129dc400aaea20056751002a3a880149d4400a0ea2004e7540e1d569800aa648387d0241c358510e1c388838e5d441c78ea81a40a920e1fc2887101cc43878e221c397110e1d388870f9c5000875a6003e991072338880111c441c84e220e44711002139883901c441c74ea2003c71100203a8800f9c440080e2200206d107143a8838b9d441c58ea21a347510d193a8838a9d443474ea21a397510e1bb88838e1d441c68ea20e32751071b3a8800d1d440074e220036751001d3a8800e5d440070ea2003275100183a8838c1d440054ee2002e75100163aa00076b4c00293280010b140007d09870aa64c043b3a41c1d814001d58a000c6c4c04573a4002a8910d133498088e7440066da20e2675107123a883889d440044ea4021985107103a9040761443852da200247510e10328800a1d44004cea20026694000854a00036b50384d6241c1d8530e0a4c9070661cc042b3a81c0fad40d0854a0706ec50382b5a61c199d40e08d6a0006ec50002b6281c1eb120811c2980866748003b1240022893000ccc980066550002b5a81011ad40008d7a00052a284d7619626d010c13568e809a218404d18c202691610134bb0809a718404d42c2226737511338ba8899a9d444cdcea2267575113333a889981c444cc8e2226697301337ac8899d5c444cf2ea2266d7111324388899c1c444c96e62264d712130ec4889a05d444d06ea226877511345ba889a35c444d1aee22692711133eba8899e5c444cfae222682711133938889a19c484c55122268c711134538889935b4c4c4529c1ea43ce0f549f707abcf383d6c7a01e846100f3c308079d18443cb0ea21e5674a0e66045872e05ac395c2161cb114c0e621060731882c39562981cbc20c0e6010707290f3839527981cb820b0e530a5072383403d18c601e916100f4bb0807a718403d42c201ea560f0e4e267872912b8394671a1c982cf0e53a47872853403908c201e886110f3dba8879ddd443ce6ea21e717510f323a887989d443cb8ea21e5a7510f2f3a887981d443cccea21e6a7500f55308879f5d443d02ea21e897510d37b48071b574434c8ea21e857510f373a887a2dd4438a6e221c427120e1144706b80d30399c4181cc922c0e6610604300830218845810c620a07660450737822c015c2161cd010c015e105802ac528394619e1cab48f005aa47072bcfb8396c79e1cbd48e0e5d9e707300e381d4279c0ea43cd0e5d97683a60b30395a3d4108e0ef0e57a47872cd23c396e91e1cbb48e0d599a8072458c0392ec201c8c6300e44308801f5c401ceaba00e725d0073cae8869edd403902ba21a777510d3eba8869cddc438f2e221c7d7100e382e8071d574038e4ba01c7a5500e3cae8071f57441cb8ee20e5e771072d3a883959dc41cc0e621a667510732388869c5d4438eae621a6e7510d353a887181c4438c8e221c697310e2a38887155cc438ace221c587110e2d38887171c4438dae261c5f9120e3040887179cc43888e221c46711072438a0712eb4c388d3261c4d9530e23ce887121c443896e221c4d7130e1acc9008ade443878da81c31b130e17ce98709674c383b3e61c229520e0ec490708e14c38572a41c2b8520e1544a0706695034315261c1d9b40d0a5498706664c383329400cc08b00680860433082c017029810c920c416490600b30830058841802c620d006b94604338830058041600ab18b00588a700380d3405b461e00d548d005d96600b3882c1d7629800bc24b00618c500aec3ac0176294028e0ca085186500a8c33c017691e00be4af00612478031523c019091e00cb48f0066a47803492b8018071c0ebb3ce00599a8073455c005a2a9e02a44ce00521e7002a4f381d5279c0eaf3ce00509e70028ce34013059c0eb63ce00579e7002d8f30015a39a00a628d014f18800a318402122c2200827300740ae880219c440114e2000815d00148b080425d840052ec22008c7110046b88002197401d0cba01088610284630800a118400510c20027c610013c30810a0184000eaba000795d000392e8039f57c000faba0027a5500e4e308072417402138c600e8f5d1074638803a317401d14ba01ca16100e52b0787291340392cba01caa6100e4dae800a858440124e22009871000482e880279c44014ce200e965d0014e30804285840011eba0008a5f000462e803a417441ceae620e79711073eb8883a09c441d0ce22007d751003cba8839a5c4400d8ea20e717510739ba8801d5d4400e4ea20e77751002e38880179c4400c0ea2005c75100323a8801a1d441cdae220e6e75107353a8839a1dc41ce0e220e7271100383a887235c443924e221c8c7110e45388072197403914ba01c8c5d10e4139887219c443512ea21a817710d42ba8871c1c441d14e201c8f5d10e4c38887279c440146e2000965d000442d9002320441cfeea20e7b7510d45bb80722164400feea2004d6f10725b8880119c440090e220e4d7110025b9880135cc41cc8ea20e607510e39388871cd9c438bede2005f6d20026c4a00122c503897626023f9d30126cf9800d6348006b124003e8b20e26c29071362443490d261c559d2012fc2880121a4c387d1a81c3ab140015d69800d6548387d1261c399d20e1ac49808d6748006b024003e8120115c29008d61480056fa60022994000cd2a00062a501c3d626001d992010ec390007604c04572260022974000f589070aa0483856f241c2b7ea537704509c0c2a84dbe19626e611013522c809a958444ce6de4268b894132e5298997674c50bf2282655b141324549899367504c814a82639b13131acf9098fa2504c555282624b32131ac4a098929504c3b528261da54130cd8a0986694c4c473e426a783213463f9099ce2c84ce706426558b21327419098d60c84cc0fe426357f00f5830807ad98443d1eea21e947510f4c3a5073b822c39d021a1cec28a0e66065072ec32c397629a1ca62910f4eba887a89d443d4cee01cc35900e583080728573401d851a1d012ae0d7a1a60737472c3a0021400de08b0e6a0a683b48b3021a641a1ce72ec0e699070735ce3439a459c0ebe3d00061ac8072d983c398899c1cbe3f00e5db078729113c397c9201ca45d0074dae803a85740395eba01ca95d00e58ae80026d7401d48be21a947510047b6886a3dd44391eda21a9875200463e886a75d443544ea200837520839429071a614c38c1366025d9d20e38c4a069a2a4838b91660055992002e44a07136850009b4281c5fad40e2e58a0711a950382b656010010d00809458039c52c1dd629c1b0934e00849a60038093801e869a02ea30d017c986003c493001ba39802e820b00728c5003b822802061141d0608a078304503bb822c01d021402cc0cb006a8c58034852c1da82941cdf0ca086f86500b7c34805eaf1c1cd63cf0e75a480037163c01d691c0ed63ce00681e80032d7401db0ba000d85d00765ae780b1133c218899c10ed38e00769c683b9cb3401ce5da00d22cc0169906073a083801ae71e00d648e0e769d7002e4f3c014889e00b45110d533a88026dd403996ba61cc08d4006bd1900365f400162ba800b4a51004ebb900a45e440130ea61ca89120158439002be0401d5eba00ea95d00057af8002a57400142ba000a45ce004ea088021dd440116ea2008d75100483a880251d40054ac261c8a99300444c980a6a4480115124028c8510037b49001c624c01471e41ca67d20e563d90724224821330e400a38930e404a9809c674c38d33a2005e6520e464390723204838fd1280058a94002b589801a655000ad5a80046a5900005a509c6422c4e2221426f20d013832c889b95a444d9cda026cf6111362b8809b118444d66ea226b1751135836889aadd444d4ee2226a6751135338889a91a444d44ea226a3711134eba889a79c444d36ea22698751134c38889a51d444d20ea2268f6d0136e2c5873ac52c3a3021a1cfc2cc0e7e905073d8344355ae9c1d0138f0e78a688735db443982e221ca77110e533888728dc4039f6a9e10dc4d00e78ac80739974435b6d201cdd6100e71ae80737164039aec201cca6110e60368072fd8443548d14011908a078f0458046042805e419600fc14b07810a5043d83383a2e720032a54e008b9c60041c73005fa41a00fc2cb007b8c704404e38020271a030b30c007f9280042963c21e29dc0eeb3d0017daa8003cd74001e2b1e02f14ce00731e780b713401de0ba000f05d10072b48803859401dc8ba002e261000722e880339b4005bac2010dd611006638800b3d840219ec220ec7711005d3a88031dc400588c2200bb7110059ba8802c5d440160da200ab7510053b8880299d440148d2200a274a139584589c984284e1019c272034e139c9a50747822c3a042981d1420d0e891660741c7283a1a19e1cf84cf0e7a2678737133836786961d2d10e0d901a680448b38020a81c00fb3ce0e849e7873fd2383a0c79c1cff3cf087d267873a513839d679c013936b00968858044852c1e36294012b08a018406504434338024a81c012338d018e99600c50830022049600fe18f008e24700480d3c022a89c01133cf008728703c40f381e1879e03004cf007fa470041cf3c05f499c0eff3cf0074a3509cec22c4e6e214271f0ca13990658746c5283a4819a1d1728b0e9e89503ccc228063e19411240eb00938a5874bc5b40654654013b08b009e886804e8a2806641960f2f14c00988e6004c09b4024e59a011728b00878c6004889300650416012118b13a10850750022c3a7c2941d360cb07a28a503d00228226c196014910b00a18a583cf852c0270296013518b00970d509d1c22c4e98214273f0ca00a384500d283282288194033f0ca13a704509d283281e96114014f08a00a704c80002e2448da0d2242f069120f0348905c1a44826092220d0691206834890241a4480e0d22405069120103489000124445e09222170491109824889b4124443c092201e04911048248881c124440a09222020491100024872e012440da0921c2f049101782487078124382e092201704910098248803412438260921c0d0490e0482488024124400e0922002049100282488000124380a0921c070490e010248700012430000921600049015c02480b3012439980921cef049087782480bbc1243a0c09211060490e8f02490c101a40634092111e0690e9a024844d01243a82092032c049019d8248450412406a4092035104901a702480d201242296092022f0490e36824809b4124043c09202170490108824808341240416092020904908028248081c124040a092140004909000248400812420000920c00049050002480808124100009204000490300024808001204c72010263a008131e004098f80204c8001026420081322004099180204c90010264b0081326804099440a04ca601026540089327804099540204cac011265c008132d014099600204cc001026640081334804099b40204ce00102672008133a804099ec0204cfe0102679008134200409a200204d16010000a0080006004000400204d1a0100015008000c80400070020004001000260080017804000dc0201c800100e3e0080e2100407100020387c0100e440080721004038f00204d240102698028134f00409a8c0204d7601026cc008136f00409c580204e5201026ee028139c80409d180204e9a0101c4b0080e240040711802038880101c3c0080e1d004070e402038a20101c4f0080e268040714c0204ea001027530080e2d0040716002038c80105c600280e36804071a402038e00101c790280e3a804071c802038f60101c7f0280e420040715402038a80101c560280e2e0040394c0201ca20100e4f00807268040392c0201c900100e46008071d004038e40201cda0100e6900807320042398002000d201000640080030004039c002039100100e72008073c804039ec0201cea01000790080039004001b402000e00100e7f008003a804001ec0201d080100e880080745804001fc02001080100088008072c004439580201caa0100e54008072d0040014c0a01cb80100056008002a8040015002000b40100058008002e004001440a0009e050004d008002580400120020008c0100044008002100400100020007c010003c008001d004000e402239160101c8d0080e4900403a3402001160500e920080046804172600a01d300100e9e0080e4f0040728c0a039760104092008004c004002780201d4601000a3008075d804202ec02039980105cde0080766004003300201dbc01000de0080e8b00403bb802039dc01000ee008078b004004580201e520101d290080e9c804004a40201e7201001390080ea301403d18020028c0100f4d0080ea6804075400203aa6010014d00807a80040054002002a80100f5300800a9804700000a200040108004008a003004200200,0x5820b8419d035887050e8e1f4c40a0857115c2454475892a116225384b489861380289452d0a90158c2bf47568a8b17fa35ec7848f65219244c08cb8faa26165210af595a62e985a80c58997b2ed45c10db01bfd35326d60e451db43a607c7ce839e643f063f0c8179036212043ac8ff914624ce4c4c9bb13da23e648a8a1f12ad26644ee0a5115072ada574ca2094c32c745518ae516162d405c20bb797f024fe5630bb19429248e78d4f071ef53f287760ef59f0b3ea07f05020a0bc3cc87fd10351dcb413483b50b721dd444e85892baa23647ac8925175a3cc48508e49262a34c495694092caa5f34d089c093aa281e50c6a3bd49fa9b3547896c9385a62c4d428965296a7465560a79554f2a764dfa906139b2851526c9fd13eea7d8512ea5c54e5aa3f549caa6955d2a07562caf7d658ad5555d4ad0168dabfa5c06b379599ac5156aab3197192ea85adabcd59c735a033c66748daa1a4535da662cce211ab25d844b490094242d28468c5c90fae20f637ec70907c425364d40a0a14672afa60a0955954b2b9c6348b2c96fa3254384071d169421e45a68b15960a2b345864acc962f234044b48ea8a4b155c2d445cc0bcc188032506d58da018a82a505688b1026904f74a9113e525e04d689f7161d2a8e5348aa8164d2a4256086ac8daa19e830a45c60bc918184b7095592de169c368c6d5961d2dec5fe8ca39818309664e0fc61c0e3c367340b2c956b2e3c5234a9d149c2830553caae920522b246c88ce94f728b6476c71d8e821dc23cb07be8ff6206837746880cbc1a8e36ac6e90c841ca6423c878903f201241907020fbe1be838d07398eb1367a7024e129c7439cc74c0ec89de53ca67a90f899f1e3f107fd501e20a841c885350c421c5443a89ed16d233b473c90092229ae8211c42e485a8f2b1e263c3887511211e9e495095a910e23ac46f48d0918d1ff83f747e417d526cc4bec8a791a723ba8d891ed247648c293712a9a5a9475a8ced250a5904d5a9f5545aa6634eaa9eed40a28ae5376a8512fd270252f2a7c559aabf3379c7338e3c1d9837747974fa01e293f36838cffba2c444da67fcd251acd1dde5fe87fb0f2933b6613cb4f9b933724677095c12db25f44c789a11368271c4a608a5117722be46b48e69192276a4f7c90391e9280c50bc94d92d925f44ae898e934026ca52c0a6d95082a685584ac795bc2dc05cd8a6d14e02bd458e8b46945a290e4a0898312232484498c9a39387279a5024a279496246a485092c127f23e4436c86e12a4220643c48731135222a46e486810c5218643188c51188230246a08cd118f21824300861926324844a249569221240647a089f11232224440c87d10f1239c536487310ee21a8436c86c10c82190434886810c8219658b0ab717042fc662eccd218c833644fe49fa93f527d44f409e9948228c05294a1e947628b252c4d499a94289650b8a0d142f273c4e549df116722fe45e48b911812306463c9dc13b123104eb491c927e21e444d4895911727304e3c9ca938e26f44528e2b9c9239a6746ceb41bc7381e76e4f079e683d887c88fc21fe7370e5504da89af12a8a667ccd714e62a244eac9e814072a304d909a1933026344e389bc110726d44d689a6933d2658443c98e1303257a4bb09b1933f26324c6c9931319268e4d289a61e1e3bc48330f9c1c1539ce72a8ee61ec0392271c4ebd1d5c389872c4fa71fb837f47074f3a9fd23f587744e17a04a3fd88004f579f4b3fd4881d4c8a23f434c6f90e339cf23b027858ee01e4640188468f7e1f9d43b08080f0120bd424684f10e5a1c844d891452d3a43d4af69b8d272a3c546068fb51ec239c474a93b91b42a425492a3d53f6aa28553aa11535825bf4d9492d5219242c4536876912a228b432c7fe0e4ca2a8444a87f1096a17b3a3880c111421ae40aa83590649ee045048b69131202a43e475a8ca59981344668dcd4a9a8e36146e3cd069948334a6548cd59a1c35ee65a0d46193136d266d8ddc9b5c37a26788c8f996433346088c7a18c32fd660c4c4a99032ed25edcc0c1844315663849b4136821b642c47729046210e4de49c0136b27124dac90d1bd335c26e64dde975a35085a94d9616ee35fc6cacd0d9ab336b655d4b8d17002e9a5ec4bfe15d024ba4da89bb156b240655ccd3d9896354c6328c4f1af433366110c1f91992cba47bca71980636fa6aa0c3e9bca355a6f14baa964d2ddc5458a861324312c63b8ca419a4307859fcbf219ff34b46adcd8a17182f145ff4aa893eb285e51d8acd15e52c6452e4a1a93f1297e54b8abb97dd306a6238c731940333867d4d569b0934a05f6cbb117d42ed452fca3e14c52a685704abf15c72c1a5968b7816142cc05bdca5394d329fe54a8aab15842f1856c4aef16382d125b70b9817863a4e7380f121dd93a587738f0d1cc835ea6cdcd189af936785000a14945328fe48f8910120324ba49f4980133e26fc4f049d893d9271447a48d711ce232645ec8b2115127424e049e91c5e39667430eb59df23b9a794902620b33d687c64fc01fe940aa87b1126a2b0462a84b50c61b0a35a26c10d661af635aa6ba91bda2e03ae67768e009cd23a466d2cdbd9b3437966eb4d9c22c7390471f4e1d9b7f38686e30da91b1736646d78d579abf34b46920d0f19f335426a18d531a7a355a697cd241a1e342667acce6185c30c661d4c46188031266120c209516228845cc8d99a8334ca68ecd1119fc33da671ccc0195932906488c8118f4318062b4c71989f31ea6348c601a1533da6760cd9999333088f8922524b34a3a8a1117c249046f28f1515ba292484891c520a25874be6997d36623f94882916d1cb23b447388d5519b22fb46da8f8922c24d04b6495212e022b045989535197a4e74a648c613432639482291591e7a3c1485c9a8d39ba75b46fc8f39207aac554128f9d236245b488291a91efa3d347da8f5123da421483c8a99140a31a45fa8a4116ea36646d48cf11bd226d44f48e5931d262444a2921d2e9a5cc4af29ac938227234d1689e5135a4c44c9c99d9384237f477e8e0116aa2b8449c8a41167a28d418484c10d02212439688e90b321fa42c686c10f8a22042ca88b90e7210c42a486a110ca226446086d50f8222d42f68835125a1c4425e81f903aa0c1420a82990e8214843b687750432089443e890d1162082418a849509d2178437085e50b2a16442f6713ce6a1d603346678ccdd1ec434806a20d801ae237b27814f84a0353c027c69030a07240e073f4ff21f9e3f727764f6d206a333665dccb2981527804f4ca0511e424724aa09cd931a26fe637cc5f182830506160c1f184031706270c4e182d2f5e5f41274a5704bfe93dd25425884c3c94ed2e9a6924ce09cbd365a7695178ae4922ba4a5503097cd27f2a7958c4933175427304d2aa6d14fe25e84d5e939d23c24b153329d1127a25b74cf09505303a7874b169b25328a714520aa4314d42937539aa4c14e429ed4fa0a14947ba8e74f9ea67d439280a522ea2b9471a9bf52aaa7f53b3a9f0546ea8c15342a5a547ea9295372a5c4ee6a985534a9f453aca6d54dba93c521aa3f9535aa8b51cca56d4a9293e5426a85d532aa49526ca94d5302bf659a8a9a94cdaa5254d2ae8d5e22d5b5634aa315a5aad058bca9495afaed65e64bb8990d2aaf55a4acb15a82bcd5752ae15833aadd54acd0519dc2e025226a52551929a54e5c9f392efa9895232a669277a85d48b2a33d3a029b850649efd47027ea5196a30942ca99851dea40d3e0a8905184a29146229395254a7414c42ada56b6a87d5952bd25930b25d6722c0e51dea41d4802c5e5894b4f549ba986527ec5617d732af6bdcc42d76ab01c5ba8b6cd7632cd759f2b78d7892eee63c0b59d7b1b3df5da6d6d193db0106104cafd830a23b436084ad112a1a842148659091a100444684790aba1af42888cdd14c231e452c842d11ea33c455e8cbd091a2ab422a84511d9243a44c6895d154a2f4450e8ecd1252257457287450d7223642588c7120da14545f68ee9093a1a443488675169a1a143548309063a0e641f083f50012005404a8025006200b4034806900aa077408080a9016a06b405c80cd030a05040ac8169025a0403ffa7ff8fff2000372079d0df31c9b37ce7bc8e9a1f1f37b067b4d9a9475291a5010a2093e8289452a8b8295143000605d0612092462c8e311c1a3ce41d290050db20e441c08a1915e2350431a87c10a7a19f474c8d8d09d224f41ac85011e9238142087ca902a9fd140927a5cfa21c012e145388a6397e62bec55bd0159a6c40a281c4d80180b304a5448a5896762ace55e0af32080407278ecf06a1b53fc67db922622fd440e8be1061a1fb400c85ccf3ea02e3dddf4bbe969f0c40a2846fe9621393a567488d5897cd2b40575cb4897662c465a48b5197bc2df65b74b677d2bfa545c1cb85170f2e545cacd4717aa2e5e5cfcbab181d32787170cb31ee8381e91650b02a835610ae3d7db2fca6408d1f165c2d835d08b9e5709b0a5635abc9597833e16356d7018382dc25e6cbfe582d315564b6cc359e134466900d499ae7b6146d72b82578130036218c769976b4046a40d8fdb602eeb6236d4ddb72b7617016e9edcc4b7be717edd85ce1bac970c8e549ba2396b7684f5f1f36c1bf885c92a128625434b489f01342270d554ca7bd52daaea56faafa163cad25526aa4454ee28775d4ebc9d5912c2559acb4d56ddadfa5cfaabb95d62cb05cc8c3558a81a8034946f80ce9987331cc6574db81bcd3ae878c4fb8a1073b2499b5175204941627b30f981f843cfa7088de99c8b39c674cd7272df75e206d38dc621c03cb49ce93d4250e494293a50f72817510ca3d94b3a85151e0a52d2b3a65c4d8c8f48dba9ad7681ad02195733a36d42dcedb24b166642cd951be535876c76e1c595eb27c6414ca418d2b21d668eceb19bdb4496952d581bd7b75473d8ebd157bb3de58a8ae9d6262c5a58c0b1c96362c5d7272e76dc82391d75dac1ad856b7346f04cf497322e3d5e7e62f0c9918c232706698d0e9a5337a86f08c24185036ca79a911d9ebc3d7272d4e3a1e84398a7b9529121b6424c7ce0fcd20a54ebaa0d9596aa5655c6add55eda16f3f58876d172a382481c92bcf411ee63cf87b30de49b80370e7060ded9c2a390e76ece35a9d75492aae95962912554aa84d5fd2cc95b32b9b1457293f53e0a7a14d4aa495128aa3567cabf559d6b2496c4ae0b5cf4bc6d3e1a7ef5022a1153c5a7b24a7e9cb53dc28494b0897813a8a4a849dc9229266a51c4a2492d9232a47043848680f2a1a6454d2ac55590aaa959d2b6215dbaac256aaad6d5fbac4f59d0b61171eae975c9cb8a56f82e015d96c89991631da5ee0c05585ead0e5a1cb2a56612d675ad8ca6d6d0adc362cec6818b2b20e65f0c96d6aaade159e6b42d684b7c16f18e1e9c56b9627ddcc1758a6305361aac9198bbb3496ae8d671a9234aa68e8d18dacf31596334c1cda5f3736668ed1a9b27b56b6b76e6cdc0f3c5355c0ab015772af055feb22d67a2c6e559cb24d55faacd5e02ab5553f2e235b8ebded7652dee30da6258c2598ad318a6378cd71a2434b478d8f1f275945fc987d35b26214d7485f10b9226d489493b137da57d488e93ad2be9f2640c881c5180a0fa41e09925165a208442e804903e213b46568f1919d23d545428abfe94a0d13fcc7fd7e9425b94cbe7b20e641cd83b747854f349ec65e7ec0516492d755cb4bd1d82131c06530c3a577ead125be0b9197f3b0f75db4b589904adf25b80bcfd82f2cd759f0b84575a2acf575ea9d957fac6a56b8af915432afe570ab1c55f2ac6c53e09f654e82978fa4e8d0cfa99d3a38046c04ea91edc3814c0998c83190621acbc592532f0637ccaad7dcb1f56046c431ba2af5e5e2ebff995b2fbb60c0cc419f6b5d86c4eccfd9dfb6956b2ecec9a3335276beadb319d32f556290ca2d8cbb2dc66ead4a5a77b3d16a36deb1a12b3d47128e7f1ba1b5716ccedbb16342c5d5a00b701679ae9f5daab0097182c2d582ab3516862c945a64b88175f2ef45ba4b9d17792e995d5ab93d754af055d78abd55c4aae756f2a80d549a88e57e8a68d477a917544ea0f13cf279750409eb940a27a350389ad1330a73a49626c4cd3c36847766e44de063e8f6ea8db11d25b9d474aadfa5c41391f7380da21b5fbb3976d0ea41d7d3ab97d56ed5dd913a647566ec2d70c2e205c4ab8b56e7aded5afeb47569a2d315a3ab2f5695ac5b5cbac9e594632a46586cae5978b38469aebc25b16b3a25deada358eeafeb61c0c9999b3346c6d0edc25b5cb6e870e4db25abbb8c56eacde25ba4b7dc7198e351c4eb85e7126dd4dc03b8a27212e609ca0b92671d8e5bdc9539ef722ee539d42bb2471e6f28dd56bb237678e649ca9b8da74fcebc9d5d3a4374aae9adfc139027544eb2dbab37066f250b51ddebb0f7588e1d9ccdba0e8230fbe1d9cbb107274e8e1cfab8406f30de69c12b7c571b8c4b9a0ab45668d0d6f5ad834706cb4d909b1d361d6c7cd8cdb22b5c46d0cd985b7ab6f66de8d78dae9b66169c2d6fdaf03b3c716eeb59cd3bc9c7854e6a236f453a813efd0dc1ebe937540d021a03348568ced3ada1137986c3ad21db67b4ee69e2d949f363dd58b0ef465dfe392573fafca2005c4508a250732255bf047f9d17b1ee9bce776c2f56a076c26c8d6716ca2f3c6b544289a916bc3840738cee71ea5bf1e8178fbf9f8fbd2d7cb9052de3b3d227ceeff51ef2c1f184df04ddde9429f79bcf7ae0ed4352891f16c6327467d8ed5207e1944339890d175a206c7298a71238e43fc86591f6c0e58b932b167e8def1c5637be777aee3109b24db470092c14c6aa374832a10d476303162de9e891c3a17575e4eff5ec9bf3c81b50a6d9b433706138b681a2534746f4ce962063c0ec815aff69f1fbdb078fef145e88bda68199078221c427d87cb1761d893786774515b614349167790f055fbd35f65da6ab895c0a7f65136a4dd07ea4b246b89f113afa382480ad49198f32a867d4e391b29b6615fe4c2b5901ac805bb6837daff36da6f6ae249b233bbe7b0ceb61d23bb676f6aded5c75406d7b8f026211d406783630a21c7139f27480e8cdd9bbc7e770aefcdde53b9b77fafb19e8b3f9c81cafef5fca3eee802d0529e38bd1d7b9afa05f9bbff0850f17a61e340ab7a3ef8ade1e473c8fb926565423f3b809b058619dbebe834b27ae441450587111931fefc34e911d198e236485e98d323063adc49d877884153d7aa844886a7714f4aa925148a5097acad954ffdf49920ab5b7fa4af0958a92da457f3f493e91a715569a83cd1b2a3826868d531b32b7807138e6e9d6c3bf76b32d099b0a43b586e2f675818b10a62b6c8b17c1afea5932cbad92632f35b90c00fe913a4f77eaf34ddad3e3f7f5aede9e0bbd977b77010a09abcb8792ae5a9d16b9237334e0cdbfb38e76f96e40dc083a21747ce811f973f4e7eb8fdfe1113f107ba5032a135bf49821d109a168411f865d14aa0b04727931b0b4dfc040f87f54f7ddf9c40f77c00fafdfc4c05c826f05ee1223e397e0b03b210d417282410901dda3c607b3af575f023ed97ecb0081ffbbfa081330752068439a8ac5152e29fbf1280bd06b21b444508b630f0629043cc8433088a39748ff924d0cfe15548b2865f0c3647643fa90c0f169ea13c2d7a98f929f36bf8f816d029a28c478b8635058a29048fb9f350fda45542c481c70cd2467ca5a873945a26bbc33794d7422e5354a6b921938ae4f8c63786511caa272c7ab8c731baa4044ad09ac112de0cb4358961b2bf26f9c9599759300d4e5aff860aad3363d04d529b6d8833106620cc4198833106620cc4198833106620cc4198833106620cc4198833106620cc4198833106620cc4198833106620cc41988322fb4792967331c274eaacc5b6cd9a9572275359cad76286ed2fbaa9b148a2e344956c88f96e0a636eb69a89ce59583770684cfdb1abd3d4b717efa2a257477d91a302da58ac22590e31976258c69190e5209a5afc52090e731064ec4b0c958f39b67e9d0aaa58d2cc2754d310b013522ac76e20ca5ab511a84a58b1b0eb8833106614dc418d2d1f1735f56ffb2ad651e7d218205f483e8ffd1e6d46ecffe8ea9e6601cc6698a52a865b36aa83e8e3048633ec70989ab034c4192cfe5634afc933b257e4a14e3aa5b34c36705c6fe8dd112ce24d3de77bfade11a1d3c247901083a30f3cc3840ff46ea8bd128ac5d8833106620ca1fd88329ccd240a21b8833106620c9563295a595cad08e0923a7e8d4c179a0d37fa77ed002a0fd8833106620cb9cd60d6626d729c4198833106620cc4198833106620cc419367b106620cbffb8833106620cc419814310636fd731ada0f106620cc4198833106620cc4198833106620cc4198833106620cc4198833106620cc4198833106620cc419883310639647afd1fc621fb870c41940beb29620cc4198833106620cc4194fa3106620cc4198833106620cc4198833106620cc418dc65ca03d566cbaf45e02c3781ac978832abdc74a867b1bd7e8ccf199e7bf463e8be20cb1a551b7106620cc41963c295b53f1c4198833106620cc4198833106620cc4198833106620cc4198833106620cc4198833106620cc4198833106620cc4198831fcdc59f7b378833106399d83d7374695447b481c38833106620cc4192d0b10651cefa2d5cb3106620cc4198833106620cc4198832589c5d694b6fed1ebbbfd5c4198833e8accd2fa29f44f106620cc4198833106620cc4198833106620cc41988331064d09a08118d283c4c21960b8832c1a44eb8c1327427fed875c41934bebfee20ca15159cf106620cc4198833e897d11c419f442e8652c0c4195cb71065241ab9b8833106620cc4198833e87d941c4198832cafe20cc4198833106620cc4198833106620c520896012c025804b0087f12c025804b0096012c0258043f887f10fe290443f881b10fe21fc43f887f10fe1d0952087aa90361eaa3d5481b1036206c3d547aa8f55206c40d881b1036206c3d547aa8f551eaa3d547aa8e67a28b45629a75321a5b35950b1059efab2862fccda1e5c3c338ea8e4ba11ec6b2c4198832cebccffc4187aa948229043d547aa8f551eaa3d547aa8f551eaa3d547aa8f551eaa3d547aa8f551eaa3d547aa8f551eaa0fae2008415885310fa229c45408cf11ec24744a2898f136a27704db8a0314542a5455f0a9a15be2de05de8be0185231c865e0d0e1aaa348c6ce8de51d01f43be86fd0c1d19f42fe857d09fa11f41fe837d051d0c3a1c74b0e951d263a487440e8d1de83d7480e9211285e5a3ce862acc62a09c3dc8c42589a863ae47580ea61d423a647510eaf1dcc3b5c7630ef6b4a588307b00f48202c3fa883d10482162446489110e822d846908ef8f1e1e103cc87df0ee31da63b0c75b8ea81d3c3a6474c8ea320c040b87ff0fd3206e40107ec10952438432c87d914e220644008681066213446148849153237e47ec91b118a238848007980f1c1e0c3bd07a30ee91f523c907870efa1ea03ce07d60ed81d923af07570ea41d3e3a607470e8c1d1a3a4c7500eaa24b04b1498e12a524764bf4955937926b04ecc9ea169931044c089af13b82ce059e0c2c185f35647534d411a8b3a327489590271d4ec89ca956b2ae062b4c6c5cc131697244e4be16ac26184eb35326e5daefc4193572d2dda6ec41988331067d04fa07f40be80fd00,0x834846c88f30b515b9bd3e12b932c67349c5bca4878d085b6275a052bc94c3b95fae428c450979d95cc89b3adaa4222b50028ff60b72b72d09970f61deb95ccda4e80554742cea76fe271ad4291d1ae5ae194786789a07ef894b8311d0d1edffcad2925a488e8202cf4cb5a5302b0ad67334ea4cb19285fc29a3f349c2a2c6d35dba5b58e666b4cb6e14858a0777b5c9413e9e3ff031c8b8d60777b535e116ca6a1c2a5101e5863916d100eef69d8222d94c1c44aad10a5004fa7d09013e9eaea03bbdb78409f4f326818e45eb9,0x2e25d9d0a92651ca0248193ca491a781b264522d0ee90e9e6c4a422c65378a03d92b626942ed289463e3de239dc31b8888a350208058cb681a295b6e050f210080e4fac960218b54979feed301e6807ee4794152425e38a132e7883b7549c676a6ed713edc449c3803b3770814156da66ccef6693c6646da3766340687ecb5958662f7006139f0491836c8b49607c555b964dde92d58d8acd4961e77d775135044d94358db5b50776960124ca394048d3c0d9121d3cd8940d14adb501c9f59238700766cc1b645a4,0xc3dee5391b20a41bf6a8317c7c398c20212d943bd0f3e8bfbd1bb97f35a16467b7bd34af76b1812a4726f710d36e7181f1f6da51eec869eb50d3169eb50d3066b9c4bd46498bcaeb63cc59a95638838a7762bbd5a205dad627f85dad627f75bd07b72d5b48396f259af7364458e3105ec5816ad59556c208504556d6347252c419350523bd731651b3952dc4ce9430d04ca5220b44ca5220b34c61010974b949e03f4b0c5c0054ac83afe84ac83afe7497395f57492f74f3a492f74f3947528de6e470e6ce5145fde8ddd44ed64d68446522d2e4398bfcd742cc5cc8041fff9c29413396bd140ef75bb4406733b7a3f9ad0b233ece6dacc3e020aa753dbde9a573d35a7a1d3cf186a013cf186a003c25239a93be10298c3b149f9353a8c5d8fb3a483c8de397bd98863937b886938f39784d38af7682f386b5581236d28f764368e6e747364a4d72a35c20b6f0357dea6d3357dea6d234f5a8699342945641335ce25ea32d4a05af32907f59332907f59232083d55831c41c53c313bda502313bda50130f7b94e4306f774ab2fa3144532f5ef34362f1ad24192e92903df2e4e6f3c22d3deb34d2cb5a93142c71882f72c71882f62c2d672d92be9462bc2a94a122b2a508020d2a0c5f1f12a0c5f1f0293ffc19a293ffc19928fbdb17c287399143287399142282f7812527a7360eb2763150ce271ef40b026529105925ca4f01f25862e00325862e00224fdebfc82475a9f8f2475a9f8e23ed67f54236525f1a236525f19232104efd22dce3ee02298c2ec22254a1ea6221080e8821cc5fe6b21883ee4e21441de3220fffce1420bbdbdf820bbdbdf72077baddb2077badda203399dbd1fab57d831f6736d661f2315d491edef4d2c1e9ad3d0e1e56b2cf11e1291cd51dce70cb71d462ec7e1d462ec7d1d020dc601cbdecc431c79cbc261c35aac0a1c35aac091bf189bec1bad68bcf1b6947bb21b6947bb11b2526b951ae105b781ae105b771a9ce4b5b1a9ce4b5a1a58c3b3e1a58c3b3d1a14a2b211a14a2b2019d081b0419d081b03198c60ae7198c60ae619483faca19483fac919041eaad19041eaac18bffda9018bffda8f187bdca721837bba561837bba5517af79a1b17af79a1a176b589fe1727379e11727379e016e3169c416e3169c3169ef59a7169ef59a6165ad498a1616b396d1616b396c15d29295015d29294f158e71933158e71932154a50916154a5091515062f8f915062f8f814c20e8db147ded8bf147ded8be1439cc8a113f5ab88413b18a86713b18a866136d6984a136d6984913294882d13294882c12e52781012e52780f12a1067f312a1067f2125ce57d6125ce57d51218c47b91218c47b811d4a379c11d4a379b11908277f11908277e114c61762114c6176111084074511084074410c41f72810c41f727107ffe70a103bdd6ed0ff7bc6d00fb39b6b30fb39b6b20f6f7a6960f6f7a6950f2b596790f2b596780ee73865c0ee73865b0ea31763f0ea31763e0e5ef66220e5ef66210e1ad56050e1ad56040dd6b45e80dd6b45e70d92935cb0d92935ca0d4e725ae0d4e725ad0d0a515910d0a515900cc6305740cc6305730c820f5570c820f5560c3dee5390bf9cd51c0bb5ac4ff0bb5ac4fe0b718b4e20b718b4e10b2d6a4c50b2d6a4c40ae9494a80ae9494a70aa52848b0aa52848a0a610746e0a610746d0a1ce64510a1ce645009d8c543409d8c54330994a44170994a44160950833fa0950833f9090c623dd090c623dc08c8413c008c8413bf0884203a30884203a2083fff38507fbde36807b7bd34b07b7bd34a07739c32e07739c32d072f7b311072f7b31006eb5a2f406eb5a2f306a7392d706a7392d60663182ba0663182b9061ef729d061ef729c05dad628005dad627f0596b52630596b5262055294246055294245050e73229050e7322804ca5220c04ca5220b0486311ef0486311ee0442101d103fdef1b403b9ce19703b9ce1960375ad17a0375ad17903318c15d03318c15c02ed6b14002ed6b13f02a94a12302a94a1220265291060265291050221080e90221080e801dce70cc01dce70cb0198c60af0198c60ae0154a50920154a509101108407501108407400cc6305800cc6305700884203b00884203a00442101e00442101d,0xcfcb869d5cfcb869d48daf9991d46dad27331545e0aa912e973a1001e995c2a01e995c290170b327201221fdba00dfa339500a93d402007eedf02007eedf010060b5494004887f6f00305aa4a00182d525000c16a9300060b54a00060b549,0x0⟩
def a9v : Nat → Bounds := fun i => Bounds.aaS (if i < 7422 then
  let t := a9w
  let k := if i<9 then 0 else if i<422 then 1 else if i<605 then 2 else 3
  let v := t.anp i 3
  let u := t.anp i 4
  let w := t.anp i 5
  let g := t.aDU i 3 v (t.G v)
  let z := t.a9j i 605 617 v g
  let tick := t.tick i
  ⟨t.left i, t.right i, k, t.G (t.anp i 0), t.H (t.anp i 1), t.J (t.anp i 2),
   g, t.aDU i 4 u (t.H u), t.aDU i 5 w (t.J w), z,
   Nat.sub (ahk.a9f.rad 20860800000000 z) (Nat.mul 28 z),
   tick, t.fee i 7, ahk.a9f.rad 20884543837888 z⟩
  else ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩)
end ahk.Certificate.a9e.a9c
end
section
set_option backward.isDefEq.respectTransparency false
namespace ahk.Certificate.a9e.a9c
namespace gaL
def d4m(F:ℕ→Bounds):List Bool→ℕ→ℕ→Bool
 | [],n,x=>fSn F n x
 | _::_,0,_=>false
 | b::bs,n+1,x=>
  let a:=F x
  decide a.ready && (decide (a.l=0) ||
   (decide (a.gan (F a.l)∧a.gan (F a.r)) &&
    d4m F bs n (if b then a.r else a.l)))
theorem glue(F:ℕ→Bounds)(bs:List Bool)(n x:ℕ)
  (p:d4m F (bs ++ [false]) n x=true)
  (q:d4m F (bs ++ [true]) n x=true):
  d4m F bs n x=true:=by
 induction bs generalizing n x with
 | nil=>
  cases n with
  | zero=>simp[d4m] at p
  | succ n=>
   simp only[List.nil_append,d4m,fSn,Bool.false_eq_true,if_false,if_true,
    Bool.and_eq_true,Bool.or_eq_true] at p q ⊢
   refine⟨p.1,?_⟩
   rcases p.2 with h|⟨a,b⟩
   · exact Or.inl h
   rcases q.2 with h|⟨_,c⟩
   · exact Or.inl h
   exact Or.inr ⟨⟨a,b⟩,c⟩
 | cons b bs ih=>
  cases n with
  | zero=>simp[d4m] at p
  | succ n=>
   simp only[List.cons_append,d4m,Bool.and_eq_true,Bool.or_eq_true] at p q ⊢
   refine⟨p.1,?_⟩
   rcases p.2 with h|⟨a,b⟩
   · exact Or.inl h
   rcases q.2 with h|⟨_,c⟩
   · exact Or.inl h
   exact Or.inr ⟨a,ih _ _ b c⟩
private theorem gao:d4m a9v [] 16 0=true :=Kq
private theorem gaI:d4m a9v [false] 16 9=true :=Kq
private theorem gaJ:d4m a9v [true] 16 9=true :=Kq
private theorem gaK:d4m a9v [] 16 9=true:=
 glue a9v [] 16 9 gaI gaJ
private theorem gaq:d4m a9v [false] 16 422=true :=Kq
private theorem gar:d4m a9v [true] 16 422=true :=Kq
private theorem gas:d4m a9v [] 16 422=true:=
 glue a9v [] 16 422 gaq gar
private theorem gav:d4m a9v [false,false,false] 16 605=true :=Kq
private theorem gaw:d4m a9v [false,false,true] 16 605=true :=Kq
private theorem gau:d4m a9v [false,false] 16 605=true:=
 glue a9v [false,false] 16 605 gav gaw
private theorem gay:d4m a9v [false,true,false] 16 605=true :=Kq
private theorem gaz:d4m a9v [false,true,true] 16 605=true :=Kq
private theorem gax:d4m a9v [false,true] 16 605=true:=
 glue a9v [false,true] 16 605 gay gaz
private theorem gat:d4m a9v [false] 16 605=true:=
 glue a9v [false] 16 605 gau gax
private theorem gaC:d4m a9v [true,false,false] 16 605=true :=Kq
private theorem gaD:d4m a9v [true,false,true] 16 605=true :=Kq
private theorem gaB:d4m a9v [true,false] 16 605=true:=
 glue a9v [true,false] 16 605 gaC gaD
private theorem gaF:d4m a9v [true,true,false] 16 605=true :=Kq
private theorem gaG:d4m a9v [true,true,true] 16 605=true :=Kq
private theorem gaE:d4m a9v [true,true] 16 605=true:=
 glue a9v [true,true] 16 605 gaF gaG
private theorem gaA:d4m a9v [true] 16 605=true:=
 glue a9v [true] 16 605 gaB gaE
private theorem gaH:d4m a9v [] 16 605=true:=
 glue a9v [] 16 605 gat gaA
end gaL
open gaL
theorem f9w:aEj a9v:=
 ⟨gao,gaK,gas,gaH⟩
end ahk.Certificate.a9e.a9c
end
end
section
section
namespace ahk.Certificate.a9e.a9c.aAy
open ahk.Dual
def pct(t b y:Nat):=
 if (100-t)*b<100*y then b else if t*b<100*y then y else 0
def j4o(x:Quote)(a:Lot):=
 if a.steps<100 then x.j4o a else
  x.size*a.weight*pct (a.steps-100) a.denom (x.one a.anp*(a.stop-x.time))/a.denom
def score(x:Quote)(s:Scheme):=s.main*x.q+(s.fE9.map (j4o x)).sum
def n40:Scheme:=⟨761987251,[⟨0,5050000,0,2360994811,29169213091625781⟩,⟨1,4800000,0,1985284044,30847894753358726⟩,⟨2,5100000,0,252303381,48062856887915000⟩,⟨3,4950000,0,77254767,46587027096065000⟩,⟨4,3950000,5,5325755065,18512894770020000⟩,⟨4,4100000,2,746124307,19256384519820000⟩]⟩
def n41:Scheme:=⟨552060542,[⟨0,4800000,121,4506927094,22249769117835000⟩,⟨0,5000000,7,3660567651,23220315208035000⟩,⟨1,4800000,0,2382751032,30008359828691330⟩,⟨2,5200000,0,247000805,50583466873315000⟩,⟨3,5150000,0,78087995,50076110134365000⟩,⟨4,3550000,4,1171530563,16530255437220000⟩]⟩
def n5c:Scheme:=⟨506685097,[⟨0,4950000,5,4973869404,22977678685485000⟩,⟨2,5250000,0,240850110,50485111637010000⟩,⟨3,5150000,0,80102066,49482428188410000⟩,⟨4,4300000,124,668115668,20247704186220000⟩,⟨0,5065000,0,1344217404,23576538758467211⟩,⟨1,4465000,0,2761462191,16465533322294639⟩]⟩
def n5n:Scheme:=⟨462293581,[⟨0,5115000,0,1605170520,23866176897917211⟩,⟨1,4465000,0,3857771056,15187077157014653⟩,⟨0,5050000,2,517942097,23489690440051945⟩,⟨2,5665000,0,220114266,56865181901075556⟩,⟨0,5115000,144,429302895,23866176897917211⟩,⟨3,5465000,0,73973283,51592639439250000⟩,⟨0,5115000,6,305039317,23866176897917211⟩,⟨4,4665000,2,114614861,22056862577400000⟩,⟨4,4365000,150,78486358,20569883077800000⟩,⟨4,4665000,3,308668657,22056862577400000⟩,⟨0,5115000,146,1109199284,23866176897917211⟩]⟩
def n5y:Scheme:=⟨445938265,[⟨0,5100000,145,541269445,23779285456082211⟩,⟨0,5165000,0,1200124806,24156419011407111⟩,⟨1,4515000,0,3068013674,16083643718648228⟩,⟨2,5765000,0,215590149,57375010859760774⟩,⟨3,5565000,0,72359264,51824594842950636⟩,⟨4,4715000,6,46547236,22304692494000000⟩,⟨4,4715000,144,742843751,22304692494000000⟩,⟨0,5065000,5,632800876,23576538758467211⟩,⟨0,5100000,2,101463745,23779285456082211⟩,⟨0,5015000,6,183682526,23294514848592641⟩,⟨0,5165000,136,638472635,24156419011407111⟩,⟨0,5100000,4,287248221,23779285456082211⟩,⟨0,5165000,122,1386084502,24156419011407111⟩]⟩
def n5z:Scheme:=⟨436072783,[⟨0,5165000,0,1566223321,24156412609168650⟩,⟨1,4515000,0,3122246331,15823873413189878⟩,⟨0,5165000,142,1046740631,24156412609168650⟩,⟨0,5165000,146,333757481,24156412609168650⟩,⟨2,5765000,0,215554364,56225186453536842⟩,⟨3,5615000,0,71601520,52180059903180678⟩,⟨0,4915000,2,118132745,22807833119700000⟩,⟨0,5165000,126,242544912,24156412609168650⟩,⟨0,5165000,132,1001162139,24156412609168650⟩,⟨4,4715000,128,254359461,22304692494000000⟩,⟨4,4715000,3,395146548,22304692494000000⟩,⟨4,4665000,5,190317649,22056862577400000⟩,⟨4,4715000,145,105520783,22304692494000000⟩]⟩
def n5A:Scheme:=⟨429854028,[⟨0,5200000,148,196996224,24359284790831115⟩,⟨1,4515000,0,3292104773,15685959151518953⟩,⟨2,5815000,0,213225910,57188986199891133⟩,⟨3,5615000,0,71921597,51767382825874276⟩,⟨0,5200000,142,322438981,24359284790831115⟩,⟨0,5115000,150,746293489,23865864152913120⟩,⟨0,5200000,136,613680552,24359284790831115⟩,⟨4,4715000,6,744897468,22304692494000000⟩,⟨0,5200000,118,3116731549,24359284790831115⟩,⟨0,5200000,116,1010452147,24359284790831115⟩,⟨0,5200000,120,474100775,24359284790831115⟩]⟩
def n5B:Scheme:=⟨431999741,[⟨1,4565000,0,396747874,17124850983250692⟩,⟨2,5865000,0,211122730,58263102193092993⟩,⟨0,5215000,140,198503910,24439316485105323⟩,⟨0,5215000,144,444323666,24439316485105323⟩,⟨3,5615000,0,71809827,51581382174000000⟩,⟨0,5215000,118,714250376,24439316485105323⟩,⟨0,5215000,116,2163033513,24439316485105323⟩,⟨0,5215000,124,494691203,24439316485105323⟩,⟨0,5215000,128,2413452445,24439316485105323⟩,⟨0,5215000,130,202087317,24439316485105323⟩,⟨4,4715000,146,56682824,22304692494000000⟩,⟨4,4715000,149,23149728,22304692494000000⟩,⟨4,4715000,145,39682224,22304692494000000⟩,⟨4,4665000,149,733178938,22056862577400000⟩,⟨4,4715000,6,211556257,22304692494000000⟩,⟨1,4515000,0,2328681805,15568043517850692⟩,⟨0,5215000,0,12147342,24439316485105323⟩]⟩
def n5C:Scheme:=⟨428845222,[⟨0,5215000,126,779967398,24419398786176369⟩,⟨3,5665000,0,70764164,52078069722661185⟩,⟨0,5215000,114,856011570,24419398786176369⟩,⟨0,5215000,132,1308679893,24419398786176369⟩,⟨4,4715000,142,672767518,22304692494000000⟩,⟨0,5215000,60,586048345,24419398786176369⟩,⟨0,5215000,142,109459763,24419398786176369⟩,⟨0,5215000,145,595572713,24419398786176369⟩,⟨0,5215000,140,84493682,24419398786176369⟩,⟨4,4715000,16,204058203,22304692494000000⟩,⟨2,5715000,0,160648199,53306326663411185⟩,⟨2,5765000,0,56584248,54629532591694542⟩,⟨1,4515000,0,2879974225,15436042723852808⟩,⟨0,5215000,118,1496003695,24419398786176369⟩,⟨0,5215000,116,229715601,24419398786176369⟩,⟨0,5215000,120,152118356,24419398786176369⟩,⟨0,5215000,124,514250851,24419398786176369⟩]⟩
def n5D:Scheme:=⟨426338142,[⟨0,5215000,0,566840241,24391267231848450⟩,⟨1,4515000,0,2915720316,15323112885212937⟩,⟨0,5215000,142,530249417,24391267231848450⟩,⟨3,5665000,0,70891077,51695124429400000⟩,⟨0,5215000,122,2661217115,24391267231848450⟩,⟨0,5215000,118,380576747,24391267231848450⟩,⟨0,5215000,126,606145532,24391267231848450⟩,⟨4,4715000,142,862641022,22304692494000000⟩,⟨4,4715000,5,231250195,22304692494000000⟩,⟨4,4765000,5,31217758,23468981262801690⟩,⟨0,5215000,4,165888598,24391267231848450⟩,⟨2,5665000,0,222305003,51695124429400000⟩,⟨0,5215000,130,236556347,24391267231848450⟩,⟨0,5215000,134,476515841,24391267231848450⟩]⟩
def n42:Scheme:=⟨439072439,[⟨1,4515000,0,2906522535,15272190060558790⟩,⟨0,5065000,6,810764226,21583467267078485⟩,⟨0,5215000,140,1207979737,22428772994328485⟩,⟨0,5215000,134,1904950404,22428772994328485⟩,⟨0,5215000,120,1346842513,22428772994328485⟩,⟨0,5215000,126,949305036,22428772994328485⟩,⟨2,5715000,0,218154947,52721831111554098⟩,⟨3,5715000,0,69240796,52721831111554098⟩,⟨4,4715000,118,860067933,21457671417000000⟩]⟩
def n43:Scheme:=⟨434684289,[⟨1,4515000,0,3107807094,15198710033519138⟩,⟨0,5065000,6,872629519,21583467267078485⟩,⟨0,5215000,140,1196496257,22428772994328485⟩,⟨0,5215000,134,1596778195,22428772994328485⟩,⟨0,5215000,120,2099915916,22428772994328485⟩,⟨0,5215000,126,102742599,22428772994328485⟩,⟨2,5715000,0,218069435,52517733543868320⟩,⟨3,5715000,0,69436702,52517733543868320⟩,⟨4,4715000,118,914195927,21457671417000000⟩]⟩
def n44:Scheme:=⟨433617616,[⟨1,4515000,0,3174860114,15120081810912631⟩,⟨0,5215000,140,1559300296,22428772994328485⟩,⟨0,5215000,134,1181839813,22428772994328485⟩,⟨0,5215000,120,647791172,22428772994328485⟩,⟨0,5215000,126,507648489,22428772994328485⟩,⟨0,5215000,124,1746233042,22428772994328485⟩,⟨4,4715000,126,49226259,21457671417000000⟩,⟨2,5715000,0,218046555,52295356327756347⟩,⟨3,5715000,0,69484997,52295356327756347⟩,⟨4,4715000,118,985174599,21457671417000000⟩]⟩
def n45:Scheme:=⟨431673571,[⟨1,4515000,0,3260634860,15114689238700000⟩,⟨0,5215000,140,1523181403,22428772994328485⟩,⟨0,5215000,134,1217056587,22428772994328485⟩,⟨0,5215000,120,480846470,22428772994328485⟩,⟨0,5215000,124,2724059033,22428772994328485⟩,⟨2,5715000,0,218006367,52041103030683819⟩,⟨3,5715000,0,69574935,52041103030683819⟩,⟨4,4715000,118,596771255,21457671417000000⟩]⟩
def n46:Scheme:=⟨427054203,[⟨1,4515000,0,3353553577,15114689238700000⟩,⟨0,5215000,140,1376788674,22428772994328485⟩,⟨0,5215000,134,1194891108,22428772994328485⟩,⟨0,5215000,120,1553070896,22428772994328485⟩,⟨0,5215000,126,1826198943,22428772994328485⟩,⟨4,4715000,126,191264999,21457671417000000⟩,⟨2,5715000,0,217911535,51826279385790936⟩,⟨3,5715000,0,69793292,51826279385790936⟩,⟨4,4715000,118,254281289,21457671417000000⟩]⟩
def n47:Scheme:=⟨424121555,[⟨1,4515000,0,3336461081,15114689238700000⟩,⟨0,5215000,140,1098409561,22428772994328485⟩,⟨0,5215000,134,1389648165,22428772994328485⟩,⟨0,5215000,120,2346870380,22428772994328485⟩,⟨0,5215000,126,723570922,22428772994328485⟩,⟨0,5215000,124,506673162,22428772994328485⟩,⟨2,5715000,0,217848280,51583356445547043⟩,⟨3,5715000,0,69936242,51583356445547043⟩,⟨4,4715000,118,340689008,21457671417000000⟩]⟩
def n48:Scheme:=⟨430807449,[⟨1,4515000,0,3327478620,15114689238700000⟩,⟨0,5215000,140,1478988709,21937507140170286⟩,⟨0,5215000,134,1134854475,21937507140170286⟩,⟨0,5215000,120,104347576,21937507140170286⟩,⟨0,5215000,126,2437509184,21937507140170286⟩,⟨0,5215000,124,644296517,21937507140170286⟩,⟨4,4715000,126,186793969,21171791061000000⟩,⟨2,5715000,0,218010898,51480936991000000⟩,⟨3,5715000,0,69563539,51480936991000000⟩,⟨4,4715000,118,149590916,21171791061000000⟩]⟩
def n49:Scheme:=⟨427366695,[⟨0,5265000,130,1141538375,22497554630598455⟩,⟨0,5265000,138,200493807,22497554630598455⟩,⟨0,5265000,142,1009493837,22497554630598455⟩,⟨4,4665000,4,75439712,20936548938100000⟩,⟨4,4765000,4,37685161,21510224594385973⟩,⟨1,4515000,0,3167923083,15114657010200000⟩,⟨3,5765000,0,68708108,52215104390635241⟩,⟨0,5265000,4,820427598,22497554630598455⟩,⟨0,5265000,136,594373994,22497554630598455⟩,⟨0,5115000,134,294952599,21360204168770286⟩,⟨0,5265000,124,1326185135,22497554630598455⟩,⟨2,5765000,0,215828768,52215104390635241⟩,⟨0,5265000,126,7715928,22497554630598455⟩,⟨0,5215000,6,24149308,21937507140170286⟩,⟨4,4765000,3,413211630,21510224594385973⟩,⟨0,5215000,8,407402500,21937507140170286⟩]⟩
def n5a:Scheme:=⟨421658289,[⟨1,4565000,0,547485399,16183801905822133⟩,⟨0,5265000,130,72795733,22226158625870286⟩,⟨0,5265000,138,256166460,22226158625870286⟩,⟨0,5265000,142,558928509,22226158625870286⟩,⟨4,4765000,4,338801359,21407033183900000⟩,⟨1,4515000,0,2602103043,15112363304200000⟩,⟨3,5765000,0,68973402,51897148264502033⟩,⟨0,5265000,4,173032773,22226158625870286⟩,⟨0,5265000,134,518429777,22226158625870286⟩,⟨0,5265000,136,746617259,22226158625870286⟩,⟨0,5115000,134,242095075,21360204168770286⟩,⟨4,4765000,138,80617703,21407033183900000⟩,⟨0,5265000,124,244550832,22226158625870286⟩,⟨2,5765000,0,215712200,51897148264502033⟩,⟨0,5265000,126,1966498698,22226158625870286⟩,⟨0,5215000,6,271110059,21937507140170286⟩,⟨4,4765000,3,101390291,21407033183900000⟩,⟨0,5215000,8,754992214,21937507140170286⟩]⟩
def n5b:Scheme:=⟨418817275,[⟨1,4565000,0,1397468970,16090523130551672⟩,⟨0,5265000,130,875890658,22226158625870286⟩,⟨0,5265000,138,509450570,22226158625870286⟩,⟨0,5265000,142,660867643,22226158625870286⟩,⟨4,4765000,4,83493432,21407033183900000⟩,⟨1,4515000,0,1756052155,15104321814000000⟩,⟨3,5765000,0,69109922,51560746184703667⟩,⟨0,5265000,4,961463422,22226158625870286⟩,⟨0,5265000,134,857331722,22226158625870286⟩,⟨2,5765000,0,215651753,51560746184703667⟩,⟨0,5265000,126,1175230680,22226158625870286⟩,⟨4,4765000,3,517536941,21407033183900000⟩,⟨0,5215000,8,619494120,21937507140170286⟩]⟩
def n5d:Scheme:=⟨412755844,[⟨1,4565000,0,2953291365,15926929439549506⟩,⟨3,5765000,0,69411896,51159344377862974⟩,⟨4,4765000,4,232050986,21303028565000000⟩,⟨0,5265000,122,3554545821,22057287282793746⟩,⟨4,4765000,1,327744785,21303028565000000⟩,⟨0,5265000,138,365452742,22057287282793746⟩,⟨0,5265000,2,1426250432,22057287282793746⟩,⟨4,4765000,138,289657835,21303028565000000⟩,⟨1,4515000,0,184039853,15089062094400000⟩,⟨2,5915000,0,209072343,54683633603141039⟩]⟩
def n5e:Scheme:=⟨414812912,[⟨1,4565000,0,3288157261,15815771956662976⟩,⟨0,5265000,130,961611304,21373420817088027⟩,⟨0,5265000,0,1226033856,21373420817088027⟩,⟨2,5765000,0,215567524,50671978477666494⟩,⟨4,4765000,146,462879456,21000139365061150⟩,⟨4,4715000,138,311639567,20763117422561150⟩,⟨0,4965000,2,272617156,19639333473742206⟩,⟨0,4765000,2,505439102,18524117352411080⟩,⟨0,5265000,145,23401342,21373420817088027⟩,⟨0,5215000,140,620954093,21082229718438027⟩,⟨3,5765000,0,69287128,50671978477666494⟩]⟩
def n5f:Scheme:=⟨414326177,[⟨1,4565000,0,3196845454,15687800180435258⟩,⟨0,5265000,130,1017828002,21373420817088027⟩,⟨0,5265000,0,1248587093,21373420817088027⟩,⟨2,5765000,0,215552592,50166216805760651⟩,⟨4,4765000,146,362073728,21000139365061150⟩,⟨4,4715000,138,371322181,20763117422561150⟩,⟨0,4965000,2,346665043,19639333473742206⟩,⟨0,4665000,2,371915492,17976068663611905⟩,⟨0,5215000,140,713590395,21082229718438027⟩,⟨3,5765000,0,69311563,50166216805760651⟩]⟩
def n5g:Scheme:=⟨420919937,[⟨1,4565000,0,2878279249,15551489905260141⟩,⟨4,4765000,2,142364616,21000139365061150⟩,⟨4,4765000,146,473008282,21000139365061150⟩,⟨4,4765000,140,332414617,21000139365061150⟩,⟨3,5815000,0,67992927,50808997269871929⟩,⟨2,5815000,0,213620765,50808997269871929⟩,⟨0,5315000,140,540868021,21664611915738027⟩,⟨0,5315000,144,65898502,21664611915738027⟩,⟨0,5315000,132,1640823496,21664611915738027⟩,⟨0,5315000,0,804413896,21664611915738027⟩,⟨0,5315000,118,1195387298,21664611915738027⟩,⟨0,5315000,149,20767682,21664611915738027⟩]⟩
def n5h:Scheme:=⟨419026886,[⟨1,4565000,0,2939941685,15506667971139471⟩,⟨4,4765000,2,158301623,21000139365061150⟩,⟨4,4765000,146,295241178,21000139365061150⟩,⟨4,4765000,140,345136859,21000139365061150⟩,⟨3,5815000,0,68079343,50571691114288590⟩,⟨2,5815000,0,213582229,50571691114288590⟩,⟨0,5315000,140,645639740,21664611915738027⟩,⟨0,5315000,132,1858350926,21664611915738027⟩,⟨4,4765000,122,77241171,21000139365061150⟩,⟨0,5315000,0,779096833,21664611915738027⟩,⟨0,5315000,118,461490394,21664611915738027⟩,⟨0,5315000,128,501600903,21664611915738027⟩]⟩
def n5i:Scheme:=⟨412698288,[⟨3,5865000,0,67399268,51308837257100000⟩,⟨0,5315000,0,1022268139,20900119001663412⟩,⟨0,5315000,144,221617712,20900119001663412⟩,⟨0,5265000,149,195860351,20614598172263412⟩,⟨0,5315000,130,1942226102,20900119001663412⟩,⟨0,5315000,132,63924936,20900119001663412⟩,⟨4,4815000,138,184770772,21602200015153993⟩,⟨4,4815000,136,332410003,21602200015153993⟩,⟨2,5915000,0,209318780,52369201961090091⟩,⟨4,4815000,144,136530355,21602200015153993⟩,⟨1,4565000,0,3155928693,15448113284116002⟩,⟨0,5315000,140,588370474,20900119001663412⟩]⟩
def n5j:Scheme:=⟨401863580,[⟨3,5865000,0,67856778,51097218744500000⟩,⟨0,5315000,0,1409572213,20900119001663412⟩,⟨4,4765000,138,346211043,20579078857908690⟩,⟨4,4765000,145,89423551,20579078857908690⟩,⟨0,5015000,2,800131927,19199374084606287⟩,⟨0,5315000,2,889903713,20900119001663412⟩,⟨0,5315000,144,403992378,20900119001663412⟩,⟨4,4765000,0,4457667,20579078857908690⟩,⟨0,5265000,6,71025486,20614598172263412⟩,⟨2,6165000,0,199191383,57835122247357650⟩,⟨1,4615000,0,3058686400,16646114395644257⟩,⟨4,4765000,146,289998834,20579078857908690⟩]⟩
def n5k:Scheme:=⟨403309821,[⟨3,5865000,0,67784710,50995342910850000⟩,⟨0,5315000,0,1235926136,20900119001663412⟩,⟨4,4765000,138,297460871,20579078857908690⟩,⟨4,4765000,145,272300046,20579078857908690⟩,⟨0,5015000,2,710979460,19199374084606287⟩,⟨0,5315000,2,955938003,20900119001663412⟩,⟨0,5315000,144,496987561,20900119001663412⟩,⟨4,4765000,0,74230144,20579078857908690⟩,⟨0,5265000,6,321574192,20614598172263412⟩,⟨2,6165000,0,199219106,57521417674302036⟩,⟨1,4615000,0,3008529299,16576344002142027⟩,⟨4,4765000,146,81502394,20579078857908690⟩]⟩
def n5l:Scheme:=⟨424182350,[⟨3,5865000,0,66894417,50448398259666732⟩,⟨0,5315000,0,607381203,20900119001663412⟩,⟨0,5265000,6,200682601,20614598172263412⟩,⟨0,5365000,2,130514764,21892465946187801⟩,⟨0,5315000,130,2313692565,20900119001663412⟩,⟨0,5315000,128,41867044,20900119001663412⟩,⟨0,5315000,132,172074462,20900119001663412⟩,⟨0,4915000,2,190295716,18637988713306287⟩,⟨4,4815000,138,330333369,20811348423408690⟩,⟨4,4815000,136,325233017,20811348423408690⟩,⟨2,5915000,0,209527885,51468089701228284⟩,⟨4,4815000,144,452616757,20811348423408690⟩,⟨1,4565000,0,2744805510,15244556686664534⟩,⟨0,5315000,140,199728299,20900119001663412⟩,⟨0,5315000,142,234783771,20900119001663412⟩]⟩
def n5m:Scheme:=⟨422965967,[⟨3,5865000,0,66946125,50139360292704735⟩,⟨0,5315000,0,785294284,20900119001663412⟩,⟨0,5265000,6,51539070,20614598172263412⟩,⟨0,5365000,2,653949178,21185639831063412⟩,⟨0,5315000,130,79665966,20900119001663412⟩,⟨0,5315000,128,603565832,20900119001663412⟩,⟨0,5315000,132,601229047,20900119001663412⟩,⟨0,4915000,2,309452228,18637988713306287⟩,⟨4,4815000,138,237259031,20811348423408690⟩,⟨4,4815000,136,511537670,20811348423408690⟩,⟨2,5915000,0,209503364,51135056312480140⟩,⟨4,4815000,144,295049190,20811348423408690⟩,⟨1,4565000,0,2812648963,15176387329596013⟩,⟨0,5315000,140,629284554,20900119001663412⟩,⟨0,5315000,142,84579189,20900119001663412⟩]⟩
def n5o:Scheme:=⟨429927927,[⟨1,4515000,0,3033916453,14802955896900000⟩,⟨0,5115000,2,289277557,19042804492425153⟩,⟨0,5215000,140,391909385,19623377977125153⟩,⟨0,5215000,134,913680232,19623377977125153⟩,⟨0,5215000,126,2354403580,19623377977125153⟩,⟨2,5715000,0,217961257,46766669262500000⟩,⟨3,5715000,0,69584128,46766669262500000⟩,⟨4,4715000,118,21034220,19801049769863218⟩,⟨4,4815000,136,844378491,20272503448063218⟩,⟨4,4665000,1,8937862,19565322930763218⟩,⟨4,4815000,149,555479,20272503448063218⟩,⟨0,5365000,144,31095595,20494238204175153⟩,⟨0,5365000,142,267102010,20494238204175153⟩]⟩
def n5p:Scheme:=⟨423007730,[⟨0,5215000,140,202001247,19623377977125153⟩,⟨0,5215000,134,639503748,19623377977125153⟩,⟨0,5215000,126,3138355274,19623377977125153⟩,⟨4,4715000,118,50026820,19801049769863218⟩,⟨4,4815000,136,665452424,20272503448063218⟩,⟨0,5365000,144,102894761,20494238204175153⟩,⟨0,5365000,142,173443255,20494238204175153⟩,⟨2,5815000,0,213634293,47491046892800000⟩,⟨4,4815000,134,187738207,20272503448063218⟩,⟨3,5815000,0,67898800,47491046892800000⟩,⟨1,4565000,0,2955167692,14856886474350000⟩]⟩
def n5q:Scheme:=⟨404263484,[⟨2,6215000,0,197536730,52968951245762643⟩,⟨3,5965000,0,65908501,48426153166500021⟩,⟨4,4865000,2,208863755,20508230287163218⟩,⟨0,5465000,142,57204381,21074811688875153⟩,⟨1,4615000,0,3097387845,15546775646181016⟩,⟨0,5465000,126,341657356,21074811688875153⟩,⟨4,4865000,138,297453348,20508230287163218⟩,⟨0,5465000,128,3022482251,21074811688875153⟩,⟨0,5465000,140,67935837,21074811688875153⟩,⟨0,5465000,138,672155171,21074811688875153⟩,⟨0,5215000,1,38484128,19623377977125153⟩,⟨0,5465000,145,29707592,21074811688875153⟩,⟨0,5465000,144,60139336,21074811688875153⟩,⟨0,5465000,146,21312002,21074811688875153⟩,⟨4,4865000,136,138244445,20508230287163218⟩,⟨4,4865000,134,149482189,20508230287163218⟩]⟩
def n5r:Scheme:=⟨415127626,[⟨2,6215000,0,197714350,50795739061533568⟩,⟨3,5965000,0,65445111,47291608084750000⟩,⟨4,4865000,2,1030665904,17550372569891791⟩,⟨1,4615000,0,2547164382,15104122049951961⟩,⟨0,5465000,126,1571733562,17767474252591267⟩,⟨4,4865000,138,408451038,17550372569891791⟩,⟨0,5465000,138,2446676512,17767474252591267⟩]⟩
def n5s:Scheme:=⟨399504294,[⟨2,6215000,0,299655018,50536142248817313⟩,⟨3,5965000,0,66124392,48344009396000000⟩,⟨4,4865000,2,624444641,17550372569891791⟩,⟨1,4615000,0,2649593173,14667550701680777⟩,⟨0,5465000,126,2964851819,16720222718786600⟩,⟨4,4865000,138,723303059,17550372569891791⟩,⟨0,5465000,138,920481782,16720222718786600⟩]⟩
def n5t:Scheme:=⟨384143065,[⟨2,6215000,0,436219487,50928377142000000⟩,⟨3,5965000,0,66892218,48806361427750000⟩,⟨4,4865000,2,659526311,17550372569891791⟩,⟨0,5465000,142,1590215674,16609762232061207⟩,⟨1,4615000,0,2497706216,14104725360000000⟩,⟨0,5465000,126,1911660604,16609762232061207⟩,⟨4,4865000,138,543275047,17550372569891791⟩,⟨0,5465000,138,466397942,16609762232061207⟩]⟩
def n5u:Scheme:=⟨387336656,[⟨1,4615000,0,830740657,13689843560800000⟩,⟨2,6315000,0,194234405,51360539486283350⟩,⟨4,5065000,138,324813492,21167012987858211⟩,⟨4,5065000,136,258617268,21167012987858211⟩,⟨4,5065000,13,18359606,21167012987858211⟩,⟨4,5015000,16,6281691,20934408398408211⟩,⟨4,5065000,16,48248692,21167012987858211⟩,⟨3,6315000,0,60801707,51360539486283350⟩,⟨0,5865000,142,356088907,21100530092400000⟩,⟨0,5865000,144,681468910,21100530092400000⟩,⟨0,5865000,134,1915983663,21100530092400000⟩,⟨0,5865000,126,1342020626,21100530092400000⟩,⟨1,4715000,0,2312880704,15501943605972866⟩]⟩
def n5v:Scheme:=⟨385543530,[⟨1,4615000,0,128363765,13456863252800000⟩,⟨2,6315000,0,206179073,50965239184074648⟩,⟨4,5065000,138,641429627,20658327180822560⟩,⟨4,5065000,136,313220366,20658327180822560⟩,⟨3,6315000,0,60898723,50965239184074648⟩,⟨0,5865000,142,1493519213,20376007709900000⟩,⟨0,5865000,134,257583540,20376007709900000⟩,⟨0,5865000,126,2185312391,20376007709900000⟩,⟨1,4715000,0,3035740929,15114784295420160⟩]⟩
def n5w:Scheme:=⟨381785462,[⟨2,6315000,0,310605659,50571108458923668⟩,⟨4,5065000,136,882996045,19897934187348870⟩,⟨3,6315000,0,61041786,50571108458923668⟩,⟨0,5865000,142,1199553243,19399190521200000⟩,⟨0,5865000,126,3033454240,19399190521200000⟩,⟨1,4715000,0,2682052630,14599577053722171⟩]⟩
def n5x:Scheme:=⟨372401532,[⟨2,6315000,0,434042127,49667736159166300⟩,⟨4,5065000,136,1590165796,17626193810338005⟩,⟨3,6315000,0,61418836,49667736159166300⟩,⟨0,5865000,142,352004194,17220230205750000⟩,⟨0,5865000,126,3001842044,17220230205750000⟩,⟨1,4715000,0,2758858149,13473354345610941⟩]⟩
structure hHR where
 ag9:avX
 flags:Nat→Nat
 hL6:Bool
namespace hHR
def aA8(m:hHR)(p:Part)(k:Nat):Bool:=
 m.ag9.aA8 p k ||
 (decide (3<k∧k<9) &&
  let w:=m.ag9.aEe p
  let a:=m.ag9.dQN p.tag
  let c:=m.flags p.tag
  (decide (w.time<c/16) ||
   (c.testBit 3 && m.hL6 && decide (w.time≤900001)) ||
   (c.testBit 1 && decide (w.J<a.J)) ||
   (c.testBit 2 && decide (w.J<a.H))))
def agx(m:hHR)(p:Part)(k v y:Nat):bGG:=
 let a:=m.ag9.ticket p k v y
 if 9≤k∧k≤11 then
  let law:=m.ag9.law
  let n:=gbM (m.ag9.top p k)
  let u := «over» (law.tax.gbK k*gb1 (law.tax.L₀*n)) n
  let fee:=if k=9 then 417619641 else 265*unit
  let sz:=max (aos unit fee) (aos a.q (law.hi*500000))
  let b:=max a.direct (u+times (p.lo/2) sz)
  {a with direct:=b,h:=if k=9 then 0 else b,fee:=fee}
 else a
def extend (x : Quote) (z zOne : Nat) : Quote :=
  {x with rate := fun i => if i=4 then z else x.rate i,
          one := fun i => if i=4 then zOne else x.one i}
def m8x(k:Nat)(a:bGG):=
 if k=10 then {a with g:=0,jet:=0} else a
def bid(m:hHR)(p:Part)(k v y:Nat):Quote:=
 let a:=m.agx p k v y
 let upper:=m.ag9.law.hi
 let b:=a.quote upper
 if 3<k∧k<9 then
  let t:=m.ag9.dQN p.tag
  extend b (max t.g («over» (times t.G a.q) (upper*500000))) t.G
 else if k=10∨12≤k then extend ((m8x k a).quote upper) a.g p.lo
 else extend b 0 0
def leaf(m:hHR)(p:Part)(k v y:Nat):Bool:=
 m.aA8 p k || (m.ag9.a7W p k v y &&
  decide (10000000000000000≤ score (m.bid p k v y) m.ag9.rate))
def run(m:hHR)(s:Script):Nat→ Part→Nat→Bool
 | 0,_,_=>false
 | n+1,p,i=>
  let c:=s.op i
  let t:=c%4
  if t=0 then m.leaf p s.kind (c/4) (s.root i)
  else
   (decide (t=1∨9≤ s.kind∨3<s.kind∧(m.ag9.dQN p.tag).l≠0) &&
    m.run s n (m.ag9.child p s.kind t false) (i+1)) &&
    m.run s n (m.ag9.child p s.kind t true) (i+c/4)
def fits(m:hHR)(s:Script):=m.run s 30 (m.ag9.hHU s) 0
def free(m:hHR)(stop:Nat):=
 let p:bGG:=⟨stop,m.ag9.law.pay (stop-215000) 0,0,0,0,0,0,0,265*unit,0,0⟩
 extend (p.quote m.ag9.law.hi) 0 0
end hHR
inductive aEg(m:hHR):List Script→ Prop where
 | nil:aEg m []
 | step {s:Script} {l:List Script} (fit:m.fits s=true) (tail:aEg m l):
   aEg m (s::l)
structure nUC where
 core:hHR
 stop:Nat
 scripts:List Script
structure cdr(c:nUC):Prop where
 free:10000000000000000≤ score (c.core.free c.stop) c.core.ag9.rate
 rows:aEg c.core c.scripts
def pick(b v w d i:Nat):Nat:=entry w d (entry b v i)
end ahk.Certificate.a9e.a9c.aAy
end
section
namespace ahk.Certificate.a9e.a9c.aAy
open Finset ahk.Dual
def amv(α b y:ℚ):ℚ:=
 if (100-α)*b<100*y then b else if α*b<100*y then y else 0
theorem dWz{ι:Type*}{I:Finset ι}{f:ι→ℚ}{α b:ℚ}
  (hb:0≤b)(ha:α≤50)
  (h:∀i∈I,0≤f i)(cap: ∑i∈I,f i≤b):
  ∑i∈I,amv α b (f i)≤b:=by
 classical
 by_cases aaS:∃i∈I,(100-α)*b<100*f i
 · obtain⟨i,hi,hi'⟩:=aaS
   rw[sum_eq_single_of_mem i hi]
   · rw[amv,if_pos hi']
   intro j hj hj'
   have sub:({j,i}:Finset ι)⊆I:=by
    intro a ha
    simp only[mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact hj
    exact hi
   have both:=(sum_le_sum_of_subset_of_nonneg sub (fun a ha _=>h a ha)).trans cap
   rw[sum_pair hj'] at both
   have small:100*f j≤α*b:=by linarith only[both,hi']
   have lo:α*b≤(100-α)*b:=mul_le_mul_of_nonneg_right (by linarith only[ha]) hb
   rw[amv,if_neg (not_lt.mpr (small.trans lo)),if_neg (not_lt.mpr small)]
 push Not at aaS
 apply le_trans _ cap
 apply sum_le_sum
 intro i hi
 rw[amv,if_neg (not_lt.mpr (aaS i hi))]
 split
 · exact le_rfl
 exact h i hi
theorem nYl{α b y z:ℚ}(ha:0≤α)(hb:0≤b)(he:y≤z):
  amv α b y≤amv α b z:=by
 have pos:=mul_nonneg ha hb
 unfold amv
 split_ifs<;>linarith
theorem nYm{t b y:ℕ}(ht:t≤100):
  budget (pct t b y)=amv t (budget b) (budget y):=by
 have hi:(100-t)*b<100*y↔(100-(t:ℚ))*budget b<100*budget y:=by
  rw[←Nat.cast_lt (α:=ℚ)]
  unfold budget
  push_cast [Nat.cast_sub ht]
  constructor<;>intro h<;>linarith
 have lo:t*b<100*y↔(t:ℚ)*budget b<100*budget y:=by
  rw[←Nat.cast_lt (α:=ℚ)]
  unfold budget
  push_cast
  constructor<;>intro h<;>linarith
 unfold pct amv
 simp only[←hi,←lo]
 split_ifs<;>simp[budget]
def collect(a:Lot)(r:Entry):=
 if a.steps<100 then a.collect r else
  value a.weight*amv (↑(a.steps-100:ℕ)) (budget a.denom) (a.pay r)/budget a.denom
variable{ι:Type*}{I:Finset ι}{r:ι→Entry}{a:Lot}
theorem total(h:a.Full I r)(hd:0<a.denom)(ht:a.steps≤150):
  ∑i∈I,collect a (r i)≤budget a.agx:=by
 by_cases hs:a.steps<100
 · simpa only[collect,if_pos hs] using Lot.total h hd
 have hp:0<budget a.denom:=by unfold budget;positivity
 have hh:(↑(a.steps-100:ℕ):ℚ)≤50:=by exact_mod_cast (show a.steps-100≤50 by omega)
 have hu:=dWz hp.le hh h.1 h.2
 simp only[collect,if_neg hs,←sum_div,←mul_sum]
 apply(div_le_iff₀ hp).mpr
 apply(mul_le_mul_of_nonneg_left hu (Dual.gcn a.weight)).trans
 rw[Lot.agx,if_neg (show a.steps≠0 by omega)]
 change value a.weight*_≤_
 unfold budget value rat
 push_cast
 exact le_of_eq (by ring)
variable{x:Quote}{e:Entry}
theorem lower(u:x.gih e)(hd:0<a.denom)(ht:a.steps≤150):
  budget (j4o x a)*e.N≤collect a e:=by
 by_cases hs:a.steps<100
 · simpa only[j4o,collect,if_pos hs] using Quote.lower u hd
 have hp:0<budget a.denom:=by unfold budget;positivity
 have hh:budget (x.one a.anp*(a.stop-x.time))≤a.pay e:=by
  have hx:value (x.one a.anp)*value (a.stop-x.time)≤a.pay e:=
   mul_le_mul (u.base _) (Quote.nkk u) (Dual.gcn _) ((Dual.gcn _).trans (u.base _))
  rw[←show value (x.one a.anp)*value (a.stop-x.time)=budget (x.one a.anp*(a.stop-x.time)) by
   unfold budget value rat;push_cast;ring]
  exact hx
 let n:=pct (a.steps-100) a.denom (x.one a.anp*(a.stop-x.time))
 have hm:budget n≤amv (↑(a.steps-100:ℕ)) (budget a.denom) (a.pay e):=by
  unfold n
  rw[nYm (by omega)]
  exact nYl (Nat.cast_nonneg _) hp.le hh
 rw[j4o,if_neg hs,collect,if_neg hs]
 apply(le_div_iff₀ hp).mpr
 have hu:=Nat.cast_le (α:=ℚ) |>.mpr (Nat.div_mul_le_self (x.size*a.weight*n) a.denom)
 have hl:budget (x.size*a.weight*n/a.denom)*e.N*budget a.denom ≤
   (value x.size*e.N)*(value a.weight*budget n):=by
  have hy:=mul_le_mul_of_nonneg_right hu u.nonneg
  unfold value rat budget
  push_cast at hy ⊢
  linarith only[hy]
 apply hl.trans
 apply le_trans (mul_le_mul_of_nonneg_right u.count
  (mul_nonneg (Dual.gcn _) (by unfold budget;positivity)))
 rw[one_mul]
 exact mul_le_mul_of_nonneg_left hm (Dual.gcn _)
end ahk.Certificate.a9e.a9c.aAy
end
section
namespace ahk.Certificate.a9e.a9c.aAy
open Finset ahk.Dual
def row(r:Entry)(z:ℚ)(j:ℕ):Entry:=
 {r with J:=if j=4 then z else r.J}
def hHT (x : Quote) (j : ℕ) : Quote :=
  {x with rate := fun k => if k = j then x.rate k else 0,
          one := fun k => if k = j then x.one k else 0}
def gih(x:Quote)(r:Entry)(z:ℚ):Prop:=
 ∀j,(hHT x j).gih (row r z j)
def a7W(s:Scheme)(upper limit:ℕ):Bool:=
 s.valid upper limit && s.fE9.all (fun a=>decide (a.steps≤150))
def charge(s:Scheme)(r:Entry)(z:ℚ):=
 value s.main*r.Q+(s.fE9.map (fun a=>collect a (row r z a.anp))).sum
variable{x:Quote}{e:Entry}{y:ℚ}{s:Scheme}{l:List Lot}
variable{ι:Type*}{I:Finset ι}{r:ι→Entry}{z:ι→ℚ}
theorem n8p(u:gih x e y)(h:∀a∈l,0<a.denom∧a.steps≤150):
  budget (l.map (j4o x)).sum*e.N ≤
   (l.map (fun a=>collect a (row e y a.anp))).sum:=by
 induction l with
 | nil=>simp[budget]
 | cons a l ih=>
  rw[List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
  rw[show budget (j4o x a+(l.map (j4o x)).sum) =
   budget (j4o x a)+budget (l.map (j4o x)).sum by unfold budget;push_cast;ring,add_mul]
  have ha:=h a (by simp)
  have eq:j4o (hHT x a.anp) a=j4o x a:=by
   simp[j4o,Quote.j4o,Quote.steps,hHT]
  have hh:=lower (u a.anp) ha.1 ha.2
  rw[eq] at hh
  exact add_le_add hh (ih (fun j hj=>h j (List.mem_cons_of_mem _ hj)))
theorem nmk(h:∀a∈l,a.Full I (fun v=>row (r v) (z v) a.anp))
  (ok:∀a∈l,0<a.denom∧a.steps≤150):
  ∑i∈I,(l.map (fun a=>collect a (row (r i) (z i) a.anp))).sum ≤
   budget (l.map Lot.agx).sum:=by
 induction l with
 | nil=>simp[budget]
 | cons a l ih=>
  simp only[List.map_cons,List.sum_cons,sum_add_distrib]
  rw[show budget (a.agx+(l.map Lot.agx).sum) =
   budget a.agx+budget (l.map Lot.agx).sum by unfold budget;push_cast;ring]
  have ha:=ok a (by simp)
  exact add_le_add (total (h a (by simp)) ha.1 ha.2)
   (ih (fun j hj=>h j (List.mem_cons_of_mem _ hj)) (fun j hj=>ok j (List.mem_cons_of_mem _ hj)))
theorem cover(u:gih x e y)(h:∀a∈s.fE9,0<a.denom∧a.steps≤150)
  (hc:10000000000000000≤ score x s):e.N≤charge s e y:=by
 have hb:1≤budget (score x s):=by
  unfold budget
  exact(one_le_div (by norm_num:(0:ℚ)<10000000000000000)).mpr (by exact_mod_cast hc)
 have hp:budget (score x s)=value s.main*value x.q+budget (s.fE9.map (j4o x)).sum:=by
  unfold score budget value rat;push_cast;ring
 rw[hp] at hb
 apply le_trans (le_mul_of_one_le_left (u 0).nonneg hb)
 change (value s.main*value x.q+_)*e.N≤_
 rw[add_mul,mul_assoc]
 exact add_le_add (mul_le_mul_of_nonneg_left (u 0).child (Dual.gcn _)) (n8p u h)
theorem gjz{upper limit:ℕ}(hs:a7W s upper limit=true)
  (hgrid:∀a∈s.fE9,a.Full I (fun v=>row (r v) (z v) a.anp))
  (hrow:∀a∈I, ∃x:Quote,gih x (r a) (z a)∧10000000000000000≤ score x s)
  (hq:(∑i∈I,(r i).Q)≤rat 200 upper):
  ∑i∈I,(r i).N≤budget limit:=by
 simp only[a7W,Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
 have ok:∀a∈s.fE9,0<a.denom∧a.steps≤150:=
  fun a ha=>⟨hs.1.2 a ha,hs.2 a ha⟩
 have hc:∀i∈I,(r i).N≤charge s (r i) (z i):=by
  intro i hi
  obtain⟨x,u,h⟩:=hrow i hi
  exact cover u ok h
 rw[←hs.1.1,Scheme.agx]
 apply le_trans (sum_le_sum hc)
 unfold charge
 rw[sum_add_distrib,←mul_sum]
 refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hq (Dual.gcn s.main))
  (nmk hgrid ok)) ?_
 unfold budget value rat
 push_cast
 exact le_of_eq (by ring)
end ahk.Certificate.a9e.a9c.aAy
end
section
namespace ahk.Certificate.a9e.a9c.aAy
open Finset ahk.Dual
variable{x:Quote}{e:Entry}{z:ℚ}{g G:ℕ}
theorem hHS(h:x.gih e)(hg:value g*e.N≤z)(hG:value G≤z):
  gih (hHR.extend x g G) e z:=by
 have hz:=le_trans (Dual.gcn G) hG
 have pos (k j:ℕ):0≤coord k (row e z j):=by
  have h₀:=le_trans (Dual.gcn _) (h.base k)
  by_cases he:j=4
  · subst j
    match k with
    | 0=>exact h₀
    | 1=>exact h₀
    | 2=>exact h₀
    | _+3=>exact hz
  simpa only[row,if_neg he] using h₀
 intro j
 refine⟨h.nonneg,h.hLi,h.child,?_,?_,h.count⟩
 · intro k
   by_cases hk:k=j
   · subst k
     by_cases he:j=4
     · subst j;exact hg
     simpa only[hHT,hHR.extend,if_pos rfl,if_true,if_neg he,row] using h.slope j
   simp only[hHT,if_neg hk,show value 0=0 by norm_num[value,rat],zero_mul]
   exact pos k j
 intro k
 by_cases hk:k=j
 · subst k
   by_cases he:j=4
   · subst j;exact hG
   simpa only[hHT,hHR.extend,if_pos rfl,if_true,if_neg he,row] using h.base j
 simp only[hHT,if_neg hk,show value 0=0 by norm_num[value,rat]]
 exact pos k j
structure dPq(m:hHR) (k:ℕ) (P:ℕ→ Prop) (e:Entry) (z:ℚ):Prop where
 split:∀a,3<k→k<9→ P a→(m.ag9.dQN a).l≠0 →
  P (m.ag9.dQN a).l∨P (m.ag9.dQN a).r
 cap:∀p:Part,p.aMy m.ag9 k P e→9≤k→e.G≤value ((m.ag9.aEe p).cap k)
 active:∀p:Part,p.aMy m.ag9 k P e→m.aA8 p k=false
 dSc:∀(p:Part) (v y:ℕ),p.aMy m.ag9 k P e →
  m.ag9.a7W p k v y=true→ gih (m.bid p k v y) e z
variable{m:hHR}{k i n:ℕ}{s:Script}{P:ℕ→ Prop}{p:Part}
theorem dPq.high(h:dPq m k P e z)(hp:p.aMy m.ag9 k P e)(hk:9≤k):
  e.G≤value (m.ag9.top p k):=by
 unfold avX.top
 rcases le_total p.hi ((m.ag9.aEe p).cap k) with hl|hr
 · rw[min_eq_left hl];exact hp.far hk
 rw[min_eq_right hr];exact h.cap p hp hk
theorem dPq.branch{t:ℕ}(h:dPq m k P e z)(hp:p.aMy m.ag9 k P e)
  (ok:t=1∨9≤k∨3<k∧(m.ag9.dQN p.tag).l≠0):
  (m.ag9.child p k t false).aMy m.ag9 k P e∨(m.ag9.child p k t true).aMy m.ag9 k P e:=by
 have ha:=hp.order
 have hb:=hp.stop
 have h₀:p.i≤(p.i+p.j)/2:=by omega
 have h₁:(p.i+p.j)/2≤p.j:=by omega
 by_cases ht:t=1
 · subst t
   rcases le_total e.t (value (m.ag9.tick ((p.i+p.j)/2))) with hl|hr
   · exact Or.inl ⟨h₀,h₁.trans hb,hp.before,hl,hp.path,hp.aN9,hp.far⟩
   exact Or.inr ⟨h₁,hp.stop,hr,hp.after,hp.path,hp.aN9,hp.far⟩
 by_cases hk:k<9
 · have hx:3<k∧(m.ag9.dQN p.tag).l≠0:=
    (ok.resolve_left ht).resolve_left (not_le.mpr hk)
   simp only[avX.child,if_neg ht,if_pos hk,Bool.true_eq_false,if_true,if_false]
   rcases h.split p.tag hx.1 hk hp.path hx.2 with hl|hr
   · exact Or.inl ⟨hp.order,hp.stop,hp.before,hp.after,hl,hp.aN9,hp.far⟩
   exact Or.inr ⟨hp.order,hp.stop,hp.before,hp.after,hr,hp.aN9,hp.far⟩
 simp only[avX.child,if_neg ht,if_neg hk,Bool.true_eq_false,if_true,if_false]
 rcases le_total e.G (value ((p.lo+m.ag9.top p k)/2)) with hl|hr
 · exact Or.inl ⟨hp.order,hp.stop,hp.before,hp.after,hp.path,hp.aN9,fun _=>hl⟩
 exact Or.inr ⟨hp.order,hp.stop,hp.before,hp.after,hp.path,fun _=>hr,h.high hp⟩
def n4Z(m:hHR)(e:Entry)(z:ℚ):=
 ∃x:Quote,gih x e z∧10000000000000000≤ score x m.ag9.rate
theorem dPq.sound(h:dPq m s.kind P e z)(hp:p.aMy m.ag9 s.kind P e)
  (hc:m.run s n p i=true):n4Z m e z:=by
 induction n generalizing p i with
 | zero=>simp[hHR.run] at hc
 | succ n ih=>
  rw[hHR.run] at hc
  split at hc
  · simp only[hHR.leaf,h.active p hp,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at hc
    exact⟨_,h.dSc p _ _ hp hc.1,hc.2⟩
  simp only[Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases h.branch hp hc.1.1 with hl|hr
  · exact ih hl hc.1.2
  exact ih hr hc.2
theorem aEg.mem{l:List Script}(h:aEg m l)
  (hs:s∈l):m.fits s=true:=by
 induction h with
 | nil=>simp at hs
 | step a _ ih=>
  rcases List.mem_cons.mp hs with h|h
  · subst s;exact a
  exact ih h
def igA(c:nUC)(e:Entry)(z:ℚ):Prop:=
 gih (c.core.free c.stop) e z ∨
 ∃s∈c.scripts, ∃P:ℕ→ Prop,dPq c.core s.kind P e z ∧
  (c.core.ag9.hHU s).aMy c.core.ag9 s.kind P e
theorem cdr.kRt{c:nUC}(h:cdr c)(he:igA c e z):
  n4Z c.core e z:=by
 rcases he with u|⟨s,hs,P,hp,hq⟩
 · exact⟨_,u,h.free⟩
 exact hp.sound hq (h.rows.mem hs)
end ahk.Certificate.a9e.a9c.aAy
end
section
set_option backward.isDefEq.respectTransparency false
namespace ahk.Certificate.a9e.a9c.aAy.gil
open ahk.Dual
abbrev Score:=Quote→(ℕ→ℕ)→ℕ
/-- The extra linear term and the base hold simultaneously. -/
def gii(x:Quote)(u:ℕ→ℕ)(e:Entry)(z:ℚ):Prop:=
 aAy.gih x e z∧ ∀j,value (x.one j)+value (u j)*e.N≤coord j (aAy.row e z j)
def gij(score:Score)(e:Entry)(z:ℚ):Prop:=
 ∃x u,gii x u e z∧10000000000000000≤ score x u
/-- A binary certificate on the time window and the degree interval.
    The final two arguments of quote and legal are the two leaf witnesses. -/
structure gik where
 afq:Span→ℕ
 quote:Span→ℕ→ℕ→ℕ→ℕ→Quote×(ℕ→ℕ)
 a7W:Span→ℕ→ℕ→ℕ→ℕ→Bool:=fun _ _ _ _ _=>true
namespace gik
def top(a:gik)(m:avX)(p:Part):=min p.hi (a.afq (m.aEe p))
def child(a:gik)(m:avX)(p:Part)(t:ℕ)(right:Bool):Part:=
 if t=1 then
  let j:=(p.i+p.j)/2
  if right then {p with i:=j} else {p with j:=j}
 else
  let d:=a.top m p
  let h:=(p.lo+d)/2
  if right then {p with lo:=h,hi:=d} else {p with hi:=h}
def leaf(a:gik)(m:avX)(sc:Score)(p:Part)(v y:ℕ):Bool:=
 let w:=m.aEe p
 let d:=a.top m p
 decide (d<p.lo) || (a.a7W w p.lo d v y &&
  let q:=a.quote w p.lo d v y
  decide (10000000000000000≤ sc q.1 q.2))
def run(a:gik)(m:avX)(sc:Score)(s:Script):ℕ→ Part→ℕ→Bool
 | 0,_,_=>false
 | n+1,p,i=>
  let c:=s.op i
  let t:=c%4
  if t=0 then a.leaf m sc p (c/4) (s.root i)
  else a.run m sc s n (a.child m p t false) (i+1) &&
     a.run m sc s n (a.child m p t true) (i+c/4)
structure gaT(m:avX) (p:Part) (e:Entry):Prop where
 order:p.i≤p.j
 stop:p.j≤ m.n
 before:value (m.tick p.i)≤e.t
 after:e.t≤value (m.tick p.j)
 aN9:value p.lo≤e.G
 far:e.G≤value p.hi
structure Valid(a:gik) (m:avX) (e:Entry) (z:ℚ):Prop where
 cap:∀p,gaT m p e→e.G≤value (a.afq (m.aEe p))
 pay:∀p,gaT m p e→ ∀v y,
  a.a7W (m.aEe p) p.lo (a.top m p) v y=true →
  let q:=a.quote (m.aEe p) p.lo (a.top m p) v y
  gii q.1 q.2 e z
variable{a:gik}{m:avX}{p:Part}{e:Entry}{z:ℚ}{s:Script}{sc:Score}
variable{n i:ℕ}
theorem Valid.bound(h:a.Valid m e z)(hp:gaT m p e):e.G≤value (a.top m p):=by
 unfold top
 rcases le_total p.hi (a.afq (m.aEe p)) with hl|hr
 · rw[min_eq_left hl];exact hp.far
 rw[min_eq_right hr];exact h.cap _ hp
theorem Valid.branch(h:a.Valid m e z)(hp:gaT m p e)(t:ℕ):
  gaT m (a.child m p t false) e∨gaT m (a.child m p t true) e:=by
 have h₀:p.i≤(p.i+p.j)/2:=by have:=hp.order;omega
 have h₁:(p.i+p.j)/2≤p.j:=by have:=hp.order;omega
 by_cases ht:t=1
 · subst t
   rcases le_total e.t (value (m.tick ((p.i+p.j)/2))) with hl|hr
   · exact Or.inl ⟨h₀,h₁.trans hp.stop,hp.before,hl,hp.aN9,hp.far⟩
   exact Or.inr ⟨h₁,hp.stop,hr,hp.after,hp.aN9,hp.far⟩
 simp only[child,if_neg ht,Bool.true_eq_false,if_true,if_false]
 rcases le_total e.G (value ((p.lo+a.top m p)/2)) with hl|hr
 · exact Or.inl ⟨hp.order,hp.stop,hp.before,hp.after,hp.aN9,hl⟩
 exact Or.inr ⟨hp.order,hp.stop,hp.before,hp.after,hr,h.bound hp⟩
theorem Valid.sound(h:a.Valid m e z)(hp:gaT m p e)(hc:a.run m sc s n p i=true):
  gij sc e z:=by
 induction n generalizing p i with
 | zero=>simp[run] at hc
 | succ n ih=>
  rw[run] at hc
  split at hc
  · have hl:p.lo≤a.top m p:=val_le.mp (hp.aN9.trans (h.bound hp))
    simp only[leaf,decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true] at hc
    have ok:=hc.resolve_left (not_lt.mpr hl)
    exact⟨_,_,h.pay p hp _ _ ok.1,ok.2⟩
  rw[Bool.and_eq_true] at hc
  rcases h.branch hp (s.op i%4) with hl|hr
  · exact ih hl hc.1
  exact ih hr hc.2
end gik
end ahk.Certificate.a9e.a9c.aAy.gil
end
section
namespace ahk.Certificate.a9e.a9c.aAy.kRX
open ahk.Dual Finset
abbrev S:ℕ:=100000000
def ngu(s b r u:ℕ):=max (r*S) (b*s+u*S)
def mgU(w d m j s r:ℕ):=
 max (w*s*j/m) (w*(m+1)*r*S*j/((j+1)*d*m))
def clipped(w d t s b r u:ℕ):=
 if (100-t)*d<100*b then
  max (w*s) (w*r*S/d)
 else if t*d<100*b then
  max (w*ngu s b r u/d)
   (min (w*s) (w*u*S*(100-t)/((100-t)*d-100*b)))
 else 0
def aas(x:Quote)(l:ℕ→ℕ)(a:Lot):=
 let δ:=a.stop-x.time
 let b:=δ*x.one a.anp
 let r:=δ*x.rate a.anp
 let u:=δ*l a.anp
 if a.steps=0 then a.weight*ngu x.size b r u/10000000000000000
 else if a.steps<100 then mgU a.weight a.denom a.steps (x.steps a) x.size r
 else clipped a.weight a.denom (a.steps-100) x.size b r u
def pay(s:Scheme)(x:Quote)(l:ℕ→ℕ):ℕ:=
 s.main*x.q+(s.fE9.map (aas x l)).sum
section
variable{d j w s t m b r u:ℕ}{y N:ℚ}
theorem floor_le{a:ℕ}{q:ℚ}(hd:0<d)(hn:0≤N)
  (h:(a:ℚ)*N≤q*d):((a/d:ℕ):ℚ)*N≤q:=by
 apply le_of_mul_le_mul_right _ (show 0<(d:ℚ) by positivity)
 rw[mul_right_comm]
 have hq:=(Nat.cast_le (α:=ℚ)).mpr (Nat.div_mul_le_self a d)
 rw[Nat.cast_mul] at hq
 exact(mul_le_mul_of_nonneg_right hq hn).trans h
theorem ngv(hn:0≤N)(hs:(s:ℚ)*N≤S)
  (hr:(r:ℚ)*N≤y)(hu:(b:ℚ)+u*N≤y):
  (ngu s b r u:ℚ)*N≤S*y:=by
 unfold ngu
 rw[Nat.cast_max,max_mul_of_nonneg _ _ hn]
 push_cast
 apply max_le
 · convert mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg S) using 1<;>ring
 have hq:=mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg b)
 have ht:=mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg S)
 norm_num[S] at hq ht
 linarith only[hq,ht]
theorem nkj(hd:0<d)(hm:0< m)(hn:0≤N)
  (hs:(s:ℚ)*N≤S)(hr:(r:ℚ)*N≤y)
  {k:ℕ}(hj:j≤k)
  (hy:((m:ℚ)+1)*y≤((k:ℚ)+1)*d):
  (mgU w d m j s r:ℚ)*N≤(w:ℚ)*S*k/m:=by
 unfold mgU
 rw[Nat.cast_max,max_mul_of_nonneg _ _ hn]
 have hmq:0<(m:ℚ):=by positivity
 have hj':(j:ℚ)≤k:=by exact_mod_cast hj
 apply max_le
 · apply floor_le hm hn
   rw[div_mul_cancel₀ _ hmq.ne']
   push_cast
   have ha:=mul_le_mul_of_nonneg_left hs (show(0:ℚ)≤(w:ℚ)*j by positivity)
   have hc:=mul_le_mul_of_nonneg_left hj' (show(0:ℚ)≤(w:ℚ)*S by positivity)
   norm_num[S] at ha hc ⊢
   linarith only[ha,hc]
 apply floor_le (by positivity) hn
 push_cast
 rw[←mul_assoc _ (((j:ℚ)+1)*d),div_mul_eq_mul_div,div_mul_cancel₀ _ hmq.ne']
 have hs₁:=mul_le_mul_of_nonneg_left hr (show(0:ℚ)≤(m:ℚ)+1 by positivity)
 have hx:=mul_le_mul_of_nonneg_right (hs₁.trans hy) (Nat.cast_nonneg j)
 have hz:=mul_le_mul_of_nonneg_right hj' (Nat.cast_nonneg d)
 have hw:((m:ℚ)+1)*r*j*N≤(k:ℚ)*((j:ℚ)+1)*d:=by linarith only[hx,hz]
 convert mul_le_mul_of_nonneg_left hw (show(0:ℚ)≤(w:ℚ)*S by positivity) using 1<;>ring
theorem ngw(hd:0<d)(hn:0≤N)(hs:(s:ℚ)*N≤S)
  (hr:(r:ℚ)*N≤y)(hy:y≤(d:ℚ)):
  (max (w*s) (w*r*S/d):ℕ)*(N:ℚ)≤(w:ℚ)*S:=by
 rw[Nat.cast_max,max_mul_of_nonneg _ _ hn]
 apply max_le
 · rw[Nat.cast_mul,mul_assoc]
   exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
 apply floor_le hd hn
 push_cast
 convert mul_le_mul_of_nonneg_left (hr.trans hy)
   (show(0:ℚ)≤(w:ℚ)*S by positivity) using 1<;>ring
end
end ahk.Certificate.a9e.a9c.aAy.kRX
end
section
namespace ahk.Certificate.a9e.a9c.aAy.kRX
open ahk.Dual Finset
variable{d w s t b r u:ℕ}{y N:ℚ}
theorem ngt(hd:0<d)(hn:0≤N)(hs:(s:ℚ)*N≤S)
  (hr:(r:ℚ)*N≤y)(hu:(b:ℚ)+u*N≤y):
  ((w*ngu s b r u/d:ℕ):ℚ)*N≤(w:ℚ)*S*y/d:=by
 apply floor_le hd hn
 rw[div_mul_cancel₀ _ (show(d:ℚ)≠0 by positivity),Nat.cast_mul,mul_assoc]
 rw[mul_assoc (w:ℚ) _ y]
 exact mul_le_mul_of_nonneg_left (ngv hn hs hr hu) (Nat.cast_nonneg _)
theorem ngs{k:ℕ}(hd:0<d)(hn:0≤N)(hu:(b:ℚ)+u*N≤y)
  (hk:100*y≤(k:ℚ)*d):
  ((w*u*S*k/(k*d-100*b):ℕ):ℚ)*N≤(w:ℚ)*S*y/d:=by
 have hy:0≤y:=le_trans (by positivity) hu
 by_cases he:k*d≤100*b
 · rw[Nat.sub_eq_zero_of_le he,Nat.div_zero,Nat.cast_zero,zero_mul]
   positivity
 have hh:=lt_of_not_ge he
 apply floor_le (Nat.sub_pos_of_lt hh) hn
 rw[Nat.cast_sub hh.le]
 push_cast
 have ha:=mul_le_mul_of_nonneg_left hu (show 0≤(k:ℚ)*d by positivity)
 have hb:=mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg b)
 have h:(u:ℚ)*N*k*d≤y*(k*d-100*b):=by linarith only[ha,hb]
 rw[div_mul_eq_mul_div,le_div_iff₀ (show(0:ℚ)<d by positivity)]
 convert mul_le_mul_of_nonneg_left h (show(0:ℚ)≤(w:ℚ)*100000000 by positivity) using 1<;>ring
theorem ngr(hd:0<d)(ht:t≤50)
  (hn:0≤N)(hs:(s:ℚ)*N≤S)(hr:(r:ℚ)*N≤y)
  (hu:(b:ℚ)+u*N≤y)(hy:y≤(d:ℚ)):
  (clipped w d t s b r u:ℚ)*N≤(w:ℚ)*S*amv t d y/d:=by
 have hb:(b:ℚ)≤y:=le_trans (le_add_of_nonneg_right (by positivity)) hu
 have h0:0≤y:=(Nat.cast_nonneg _).trans hb
 have hp:0<(d:ℚ):=by positivity
 have hv:((100-t:ℕ):ℚ)=100-(t:ℚ):=by rw[Nat.cast_sub (by omega)];norm_num
 have ho:(100-t)*d<100*b→(100-(t:ℚ))*d<100*y:=by
  intro h
  have h':((100-t:ℕ):ℚ)*d<100*(b:ℚ):=by exact_mod_cast h
  rw[hv] at h'
  exact h'.trans_le (mul_le_mul_of_nonneg_left hb (by norm_num))
 have hm:=ngt (w:=w) hd hn hs hr hu
 unfold amv clipped
 by_cases top:(100-(t:ℚ))*d<100*y
 · rw[if_pos top,mul_div_cancel_right₀ _ hp.ne']
   split
   · exact ngw hd hn hs hr hy
   split
   · rw[Nat.cast_max,max_mul_of_nonneg _ _ hn]
     refine max_le (hm.trans ?_) ?_
     · rw[div_le_iff₀ hp]
       exact mul_le_mul_of_nonneg_left hy (by positivity)
     apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left ..)) hn)
     rw[Nat.cast_mul,mul_assoc]
     exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
   rw[Nat.cast_zero,zero_mul]
   positivity
 rw[if_neg top,if_neg (mt ho top)]
 split
 · rename_i ht'
   have hl:(t:ℚ)*d<100*b:=by exact_mod_cast ht'
   rw[if_pos (hl.trans_le (mul_le_mul_of_nonneg_left hb (by norm_num)))]
   rw[Nat.cast_max,max_mul_of_nonneg _ _ hn]
   refine max_le hm ?_
   apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right ..)) hn)
   exact ngs hd hn hu (by rw[hv];exact le_of_not_gt top)
 rw[Nat.cast_zero,zero_mul]
 split<;>positivity
end ahk.Certificate.a9e.a9c.aAy.kRX
end
section
namespace ahk.Certificate.a9e.a9c.aAy.kRX
open ahk.Dual Finset
variable{x:Quote}{e:Entry}{a:Lot}{l:ℕ→ℕ}
def flow(a:Lot)(e:Entry):ℚ:=a.pay e*10000000000000000
theorem nki(h:a.pay e≤budget a.denom):flow a e≤a.denom:=
 (le_div_iff₀ (by norm_num:(0:ℚ)<10000000000000000)).mp h
theorem nkl(hd:0<a.denom)(h:a.pay e≤budget a.denom):
  ((a.steps:ℚ)+1)*flow a e≤((a.units e:ℚ)+1)*a.denom:=by
 by_cases le:a.steps≤a.units e
 · apply(mul_le_mul_of_nonneg_left (nki h) (show(0:ℚ)≤(a.steps:ℚ)+1 by positivity)).trans
   exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right le 1) (Nat.cast_nonneg _)
 by_contra! bad
 have hi:=Lot.nkh (i:=e) hd (show a.units e+1≤a.steps by omega)
 have hc:((a.units e+1:ℕ):ℚ)*budget a.denom<((a.steps:ℚ)+1)*a.pay e:=by
  unfold flow at bad
  unfold budget
  push_cast
  linarith only[bad]
 have:=hi hc
 omega
theorem nkf(h:x.gih e)
  (hl:value (x.one a.anp)+value (l a.anp)*e.N≤coord a.anp e):
  (((a.stop-x.time)*x.rate a.anp:ℕ):ℚ)*e.N≤flow a e ∧
  (((a.stop-x.time)*x.one a.anp:ℕ):ℚ)+(((a.stop-x.time)*l a.anp:ℕ):ℚ)*e.N≤flow a e:=by
 have hp:0≤coord a.anp e:=(Dual.gcn _).trans (h.base _)
 have hr:=mul_le_mul (h.slope a.anp) (Quote.nkk (a:=a) h) (Dual.gcn _) hp
 have hu:=mul_le_mul hl (Quote.nkk (a:=a) h) (Dual.gcn _) hp
 rw[show coord a.anp e*max 0 (value a.stop-e.t)=a.pay e from rfl] at hr hu
 unfold value rat at hr hu
 unfold flow
 push_cast at hr hu ⊢
 constructor
 · linarith only[hr]
 linarith only[hu]
theorem nke{t d:ℕ}{y:ℚ}:
  amv t (budget d) y*10000000000000000 =
  amv t d (y*10000000000000000):=by
 have g (c:ℚ):c*budget d<100*y↔c*d<100*(y*10000000000000000):=by
  unfold budget
  constructor<;>intro h<;>linarith only[h]
 unfold amv
 simp only[g]
 split_ifs<;>norm_num[budget]<;>ring
theorem nkg(h:x.gih e)(hd:0<a.denom)(ht:a.steps≤150)
  (hpay:a.pay e≤budget a.denom)
  (hl:value (x.one a.anp)+value (l a.anp)*e.N≤coord a.anp e):
  budget (aas x l a)*e.N≤collect a e:=by
 obtain⟨hr,hu⟩:=nkf h hl
 have hc:(x.size:ℚ)*e.N≤S:=by
  have hv:=h.count
  unfold value rat at hv
  norm_num[S] at hv ⊢
  linarith only[hv]
 have hn:=h.nonneg
 by_cases hm:a.steps=0
 · have hw:=mul_le_mul_of_nonneg_left (ngv hn hc hr hu) (Nat.cast_nonneg a.weight)
   have hu':(((a.weight*ngu x.size ((a.stop-x.time)*x.one a.anp)
     ((a.stop-x.time)*x.rate a.anp) ((a.stop-x.time)*l a.anp)/10000000000000000:ℕ):ℚ))*e.N
     ≤ value a.weight*a.pay e*10000000000000000:=by
    apply floor_le (by decide) hn
    rw[Nat.cast_mul]
    unfold value rat
    norm_num[S,flow] at hw ⊢
    linarith only[hw]
   simp only[collect,hm,show(0:ℕ)<100 by decide,if_true,Lot.collect,aas]
   unfold budget
   linarith only[hu']
 by_cases hm':a.steps<100
 · have hs:=nkj (w:=a.weight) hd (Nat.pos_of_ne_zero hm) hn hc hr
    (Quote.nkh h hd) (nkl hd hpay)
   simp only[collect,hm,hm',if_true,if_false,Lot.collect,aas]
   unfold budget value rat
   norm_num[S] at hs ⊢
   convert mul_le_mul_of_nonneg_left hs
    (show(0:ℚ)≤1/10000000000000000 by norm_num) using 1<;>ring
 have hu':=ngr (w:=a.weight) hd (show a.steps-100≤50 by omega) hn hc hr hu
  (nki hpay)
 unfold flow at hu'
 rw[←nke] at hu'
 simp only[collect,hm,hm',if_false,aas]
 unfold value rat
 norm_num[S,budget] at hu' ⊢
 convert mul_le_mul_of_nonneg_left hu'
  (show(0:ℚ)≤1/10000000000000000 by norm_num) using 1<;>ring
end ahk.Certificate.a9e.a9c.aAy.kRX
end
end
section
namespace ahk.Certificate.a9e.a9c.aAy
private def n4H : ahk.a9f.a9d := ⟨ahk.a9f.hKK,0x1ec351903f1,0x200080200002002bd4551101111010200080200002002bd45514044410122484205210200080200002042f8baa2232222020202000cf802002a0000ba52d4a5290a28b28a28a68a020008120010200202000c000000800202000c02b845402092000802142008020008070000490202000c000005550202000cb8b8cfc061b638180631b5ad48049265935924b49123265e19020059024920200202000c00004484020200ae0212010c1040380100400200020008f824a2000702003f50565333b8f055080202000c000134681ae690c434034e444184b88a80b8824800b8bfcfd584888111b8b8cfc002b88a80e3fe00830f038120b88a80b8824800f0f8dfa2313322020202000c020f006e00029a000000a90a00000004a68a5e017806628d0a2f712f00330a800a020008020000200202000c000000800200084004002007b8457f404444842008421224020008020000200202000c00000080f8401000b80200081400200140000200005000000880f82000f85124000d409ac028223000f8421008f840ff009648005414a580000245510269b610000708a6767722120202000c02b8aa8049253c7b9ef528ea3e13cf28a1ca1e8510f442838a0545620269b70cb80500d10600315107f8a9400202220c182020419085a489bf1008050c0061f8b875404744450540d871400202000cbe5a1863c8c6006064f6597000c0075508020000a20d02003b0000032302b88a8002b8454c209220080210ac8bf8aa80b82092920742aa8c5255506007f8557f07b8aa80b6da00695ad6800048548d48000024c490d24892a21231120d12224b22090c4240d5e0889622f220000510005140ad74514844410107016abd209324b807cfd530335888681ad6a92aad9180b88d380002b8454c876780300202000c0202000c00003883dcf800e041139e4001c0075508070000610702aa842222201002f85540020f005db6da59294a528521020008020000200202000c000000800202aa04b8020008db6028318c60020059659600068064ccb406400d000f00221f00150c0202000c040008380202000c0212020c00203803002040f0120208120040200502003b40404424a802002a0202000c100018010000314c0040000212a107456a0200012440b875401311188802b88a800202000cc36c2032cc634210bf9a80e024809207f89a8051524666a802200402f865408a480020884239ce5c25d75ce38e4409122450c74322025a2222445e44400015260880484098416a100112529800e000c00500220001240000001084402000400400801be8a4404244400064f875400205001dbe80612a8a00050144a4514412010d11260200011c0202000c4444007002f855800dd092c044260010402180084065400271b608c0f8556278717202f802ffc40202000cfc00287c1e9780a04d245350014026b0893280150002000802000020b8020008000000800202000c0202000c0000380000000200020008020000200202000c000044340205001d0205001100007900000005610000004512d1120208120040201212030c000800801212030c0212012e00109a0000100862020008020000200212010c00010080020508910202000c00016540100414854404404531132200880224d6931170550011446e44551c0aa0008910dc442a870154000444457044bd1024404c040098c0e80062406400d88495a880a8db40f8b68084528000410a240000c08145c024009badc05cfb51343323c0f85548c0f855482492106a56c580403492cc2c0080f8aa90019248019806e8148288814098c0e00012a88480fa080081a1080000e80895054a0841c012f98463848545021289a69812e1046851ae72c05818a6857861846446425d0a14218886a98892648a08402dd0aec022323040762f8cb6e4f0f500d39c00528ea30000120208120040201202030c0008008012894042a8a8c6c0a22a0628082400066db102200006c0a000129114081212030c886360302d128df7c02f0aaac124928404210842a8888000000000000000004004400000000000000000000000000010002000861200008000428440054200286521656565080028c02414441000401202ab0428240010020008020000200202000c444440305c56d48060124648126016081212030c0005005012c0980002f89a80d748004150420000222204111011020008f84524000202000c6566603002f85540b8b84548b6da10294a528160020008f82492000202000c555550300202aa84e012020a00202a00002001620000020112d101100020045111a88880a8820800a8a8ccc084303000a8020208a8a8ccc061e6308306818100a88880a8820800a8c05000110400400000a00000000000da4820498842008084650450010000000000000000000000004400000017f89b8000020004d400203140000080005510006d80c000000000777447401212030ce4003c300d80f800c6000ce00030c04511d1000c18022443910088030011116611772a9dcee77044cc11034550e065b6c040f8554811717020f8aa8000924810f836ffd48388811052a0a80420981000120c100801fa554447154050bdbdc7d10736a99751144b13c41620286db85b848488c0a004bf2092593fd09fcc213330300740aa8036250411db6c41318c630561c0a540e0908000b812e10438040040c088f080bebf455e20926208021084825c05c15c11022ef4bbd2ea822af88295128940081212030c86684030f8f2f5c4f898ffc06db60418dc31a008d0a640c08446001212a104220870401212030c12c0ab808a38002291020000514210100000f88095058008dbbdd05133810187771205002ed0c0fb809234002108380000045540d06c1000c0b8fa8073222404c0f65628b8f8efc076b6007ad4a500003cb28a8514511e2c50a42888a25b815b815b6e11220210004204201040a87a68132212201288434c88c050002400380ac0000140120208c02400001212010455040040121283840107002700010b0000001023000000004043ba1000ba20a4120302aaa422222210f888ffc000002000fffe0051d4a50000e4a800029224080700000f880004540202aa840202000cdb6c2884108400a06d86db6c014044891224400280120208c0240000a8a8ccc05534304088c05000a8a8ccc075c6206946c18180a88080a820a21000c0900021000000000000000002aa848a48085250840020796208200040a88880a8808800a8a8ccc030303000a800000003f8a5408892005882108000f88a85f828c20040e0740056505000f8f8556200449aa04525a6138421188670e08208610680381020418206666666666606490633425c6667181892061990938c6638d22125220cc424718661c648824922f88891f88a2800c0d8f94083818040400555d025b6dbd098714015771070096270a5a9e8a895d02410db40d2ba8453252010e8d0ddc0e8d0ddc0e5de006ad4d50000356298280780766860d0661600e4c8dc8275352002d200f8a202020004ff0d8e7b4cd519061252009a6c42089aa8c7cc7718305012128984a800c2c06056287bc10181a080f5d06d73575ee163a585c6971202081200402012360514001801101212030c1212030c0070380001000120120041124826102552113761417414a8a8ccc0a8a8ccc0618600725897b00c44944944c00cf6a208983142a212a88480581856869ac0d000a8e0dc00e5c0203c07000080a80104a820b2188812c2c830073020a8a84e6812a8474c20e2305802f580c06210612c054066859a166b8aae737c337e332e152e120208a8410400a8a8ccc060606000a88880a8820800a8a8ccc0303430407a46418080a8888088202210f036f59433115110021289841212030c00502802d290252000b255009540120208120040200288a24022081000a8a84648a8a8c4c060e63052906480c0004440126016081212030c0045045000120208881202080060300000d001a06db0170005c0366c0374401b80a88880a8820800a800e000320400000000000000008a888148205a8442008000000000482000009a41446601101000c092009a000000d400003140000000185000000000a89000008d241000bfa5558211111100c09000000000001400000140000000005000006d2410c000fa883322202000000000000000009000002100000000456011000000225801100000005f164411660000007e41578115e0000000075540d8259210c0c0d28055052060989480988d9800020500918770814141cee405e1020008020000200202000c000000800202000c0202000c00003840008400e065861f6401c01202081200402088120126000102121202030c1212012600108a0000100822d0a400989014000507a0152800044412a8888012a88880410400540401000029044045301376e88c1224d493988284020040182df85df311414303a800e0c0c012faa46d25081a44211020980015034124cba8f8dec03132370700078a95b8f8dfc0c76d45304c63140519a186185485f8aa80b8924800a888404080088044a8a8eec0f8a8446ae0eea28211080882a88880b88a2800f8a8ffc086868000b898cfc0b8b8cfc061b62083a0e8210884e42184854842f08214221a087f7e55212108340812020812004020a812cdc44041401040003000a8a8ccc09e080021c802000012020800480000a8a8444066141040a800c2c0404418280501140044001044001080004444a88880c0240000a8a8ec605234124088a8c6c8c0a8f6486ca21068c2c48040124440a8688200e488428a70042042c0a8f440a8a84440208b240810052084040480691104448c9224445984406544d0301000d09af1443801101000000000000000000000000400000000005104000c00009abf45551711111100000000ad0020080800100080000040021000000080a8888088202210a8a846485042502000bf455500008aaaa15aaa2a045288a20245400008001000bf45551011441400401000002404101480404942900520245049001240130c0890004480666701090001090083c18020954804120041d06004092a40102400c0200107012451c002300844060020124248b8209220b8020004000000806b52f481001256404265808ac040d00071004006f898ffc82fb8457fff92f379d0860cc33c768869118326000802480008f000ff80663320000036251407ba85849ad808718ab20100050126c0243404050702195547044107c050330512023bb440e32940440c897d7004203109625de0478cc209c0a000009104009a00c3cc886330300246121c3612030c80683c841cb200e4054562f8249200b8b8cfc05535304098050019f4b87f782e437008c84095808617dc545300005540c065b690c012f10473777010c0c0f000002da65148a261789e278481120208a849440003f855406161600488f8dac01b1201cf006724701c67108c81381338410c404d0136e1020c201320483704480c054562b861b61002d2510c1401006012b8898012a88880c35c004b0c9300000755400700009207bf8abf40424333fb07ffe5f8f8ffcaefbe1260d8362d6b30330330b2cb164668b820c220f800f0005300000088120208980000e28208826ac80208024065400171b691f840dfc03833300007b88a8cb8f8dfc0c76c00304c6320001811861930130c943250cb56ad054540c06400000502003b75000424b8070015f8c0ffc09249402108421400075400f824920012bf475d5015144400b8898007070015d35c496a12d48421555555541041120208120040201212030c40084030fea8fffcf8f8dfc067b6001850360000be0a29b840c42003f85a4011281080bc00cfc852f8b980effe0048d47480005122942400006eddbb76e000004a374a694a717171250dc9469251c4e271ba9a88a88e48208812c9c4878880809a8688a820c22012128984502850808c231882209a8288a8810880a8a8ccc08434300002c09200c0a8f880ce080030c8c200008a1122100880120208b820c220d2a8f74c33531480a8a8ccc098a8cbc0614600581a4480080000041249240836b8474c6616103012b8474ca8a8ccc0a28a00701204a008380255248008890c4c4122220805012600483018a8a8ccc066474474a800e0004000baaaed24927398260842422008001000004000ba882322202003b88a8fb8b8cfc061b63f52d4a521477df28a288287a88880a880a80088a8464810121020a8a8ccc012a84440e38e004812048000a8818412811808a8a8ccc08065805000c0600000000000b840202a00400080688004000100830562c580160088412c2c2c002c00b88a95008a4818b8bac5c436113070a8a84648f8a8ffc06db6001b869181e0a8888098202200a8a8ccc050405400a800c0c0a800eec869c620688686808051f51a500100e0a000129120903612030c8806006012b8898040403000d000008400000000005540426db610a8f8ddc07777746400008aaab8b84540c36db67bcc6318c63e14514464466d0489122188860245400268000812f855407614100005b88ab300401000d36c007b8cc300000545620269b6084098714073077050c007001a3600a000924800210842200810410410800844654001100091b8baedc438313010c000300000fa9a885e4924140842108403000ab8492400b802cfc46666601000f8aa80f8bcffd0db6c40318c6304004e15555555554c993264c54a952626262626151515130984c26132202a880982656c2656c880548804c098ad8262b62200a88802602615b4ab15b08848e0880245510261b6cb0707001d00007757f8aa04bf20929ababf455510151676080250c0f00201080d0002411212030c000305351212030c1212030c0070380200b0016000800b0212e112020812004020b802cfc8404840201212030cf802cfe682788a200902094207002a0200012407baaa4c22221838b8b8cfc0b8b8cfc061b6005294a4800054a5615400002a28aad4400000404555406586c31240130c0104774712028b840202000cc37c28324c77bcaf4000150508005900028aaa40444525b8b8cfc0b8b8cfc061b6006206c600005c80cc800000120208120040201212010c000100801212030c1212030c00703800009002000545621261970c1212030c707378381212030c120288a682088a781e07c0303c044045005072a88ae2289122392a112e11222222f0aa401292160812a8474c88151050120208f845140012000022000004440000051084f8aa841292480812d2530c8888803012a8474ca8a8ccc061f63884210800e04104506d51d5120208a848c4002f05003f6000634312a86440b8b8cfc0baba00718a372d8bf8a20412911408121221048801001040a8b88012f89b805d440084104400007d02147dc75c3e404143edceb7120208000040200d028af720424313b802cfc40202000c0000285018a62cab020108b820b220129b434d1007108102894041c0b8f540ac9a0548c214800524304124001cd2a651bd81c6c312f8998084282000e8f8f540adf8eec0fdd60039c6518100c0a4401291968ac0b8f54083717606c012fa8412050022000c82001e07b80e6003c03d165156947a35644c912b254c232b7b197b158949823159ed567ba90896564818dcd0f8f74033438700ad89a61282391cd04210260100027263000008e2f8aa8098924800a812cdc4888880100202000ca8020008924810840902212075d451448240120208120040201212030c0008048012f89980a8984148231d140810141044a8808000882000a8a8444086404000f000f38036b8afb05e750011c88110004876486550157efd9b36654015f80095404800001200002266040242f812ffc41212030cfc311c3b80c01184120208bf411449a8f45610146505501212030c12b88980821800231cd235a061f39d10d3401240401260261000a8aa40224270001212030ca8a8ccc08188005286078100a88880b882280088b8c9c0302130400098416206b8aa80b25a0059149580006db5098000007504a3f4c000008383143f77590059891000a84d04001212030c6764603012a8446eba12cfcca2ca3873dc4700e0055540e46db64040a874407717100044b87570a8a8ccc07d87e07bd2f49c803cf7cf7c7111a880801201209001988a8320222603b888cfc0a888c0c0e3fe005014a5380b124641d869960036ad44517070740402f8998024240410d4804079420784003c50403c100062c40b18204000466540b871b600b888cfc07873700012d09100f0a8f4406cd2007c1eb78000125640026dc01012f6551c77184130f001f00142b88aa24125257804212485800802811111a8808000810800a8f85560111112000042102ac036f9949648482148420420402000f8511400b8b8cfc068656000f8b8ffc800062014fffe7071dcd704c0556555541180848a115840430075224515854506003a88938157f9140c004f022270154f04501800d80015984812c3d2d2d38466055010125208d86d4200f840fc003330000018c6002409d00215c02400001200000e5500403242a8764c8888c0c07c06006b4081800034d0080da01a8901863600904ce812f1263305025212c05380d00130290e0d2400d004288a120208120040208840d2c831023080121281848812c2c8c02c103240a3020045464a65b41b5ebcc8a4a6c81ba80104d02514001212030c5565603012f85562040200041401a60140002168005540266db6481288434c7777705098f855480212020cb6da18294a5281a0145445159359024140126936081236071c7667713026fc557c0602000c00003c000000256402414002000010a8f8dec041444000f800cceab8b84540f3ce00390e4380001c44444400000e108844eec03b73735d4e693b003b406400007024109a07c3dd7806316112120126b8ba454880d8287c025201c0f8a2048891449a123605148868611098c058e2c000f000ac018684000019264104805512514060004070201007b8464c784240301205031d051289b74114cb7c04160c2312020812004020f8b8f54033181000f812ffc407368a94fd746859d27484a02e12527414806485a126ecc933d02000121020081236071c0816015012f09900a800c0c0d408003400e20000025100d22510900512a104520540140512a2040000a200d820006980d6000036100d300440000104d0443018001209a6604142121200030c1212010400703870187628eac0a54012903010a81202088807006012f8ab80b8b8cfc0db7c008410f400007d12182000005f0d1185c00000766522562e0000007dbedca561730c00c3c0a100c0843412881202080502002600444016619648bef8554211111052085214a4af01455200618604b805001100000108f812f12440123104fc100839d014243049220121a050c02000121020101200030c48464030a8a8444002b88680a2ca006418460000a801040040040012a844621044144212a88880a800c0c06046201800c1818a0e10150c044a68d1523540088ad2a20898301200d8b8fbe8332334440012a1041200030cd830185ad4b58060b8000498202218b802002a50065272b8b8456a8800c8c06107b668040699e671c09c346506065000986c1210b8030009770000210600a200c000000a0209240010041149c0a140ba909688b805c3d188033101f888f3ca0007aa154a2f31809023a4c14026511c96c17c092115e24d813e026e116e441b4e02000802000020001201260041021242a8744ca8a846483cc23841d84428ea0744621261970ca8c0dcc071307008a8a8ccc04012b184ef9e0838ce1380301c31c11db610bd8aa2000800100002aa842242441400b9aa41a8070c26db6a8a318c62892203051af82892c0ba00000250555744bc07cfd50200aa805124006904d6818c5c45d75936932e10b972cf4d32b88a8000000010b802000840404424b8b8e54024008ebafadad2620a528c4224000000412482bfbf455510111141b80000280000000000003000000000c075958058018040200000100000f8f855404844400000000020a824eed069a6401c06218400b88a80000000100000000000000060000000000000000000000000000000005215005000007eedc0070000005b4838003800000063121ec007b0000000318483d8004fc000000018c1207b00027e000000000d55a20700090cad07001900000858f02015125114db1205001100006707000003441112020812004020b802cfc4404840100202000c02ad445182084160190604013003105e2022120208020040201207031d40484131b802cfc812f099a2e79e8260581624091246401261c608bd42d304710370101212030c021201a602188a7a48b789223c910b3c24421e2420b1e088c4054462f0259704f8a8f7485575702012bd49a21202ab84ab5d8e6b4cd318260d44a2a86189041212030c7073883812f8a780bf2d04f3c08d24300203108419e040197497075540a82082921202888450505616a812cdc400d851402452280840808120a80104120030181288404010001000b800efc0b8b84540fbfe00499074800048620748000024184072400039124d080712000039c0a1042690b048c02df659335715510744620261a70c1200ab8022237808631d052008a80095124810081201000166004004050000330d06aad4894848738446042038e0846d9059faaa881292482005d0910088080000a8a8ccc0faa8ffc06db62018c63420889a0019f824a42036128fbc2556248002a888801205001dc30c59300c0332011801801994190c012007aed1bba88880128218081236051480858110a8b8cec0a812cdc461e7241806d1a524b88085a88108034012b98423242047f812ffc412a8474cfffe2839d4c5218050728c51a300b89a80128e48101212838c878880301212030c12a9444120820183e1082001020008f824a2200202002e55565232bdb8cfc340409aa2e574a2685ae6a96284184e8592d2420560e6cf05922101680e817f0b7f10804d00e4da25127ff8aa8498904218f812f30883435424520451004800c312401000014047478b08021c879982861201409ca800022a000202721298414c12401000a45a382840a281e089d54a1583d81202083600c0602df89df3213833032f16aed4a8020004db8f4c519605942488010416003058bdf85df311313303f8f857400606001cb6fa584a569584602497097160d588fdbac4e58195f88a95e02480009888c8e2552032020200a20c4012b984ce65386b5465a8eaf8aa94f830c2d84000b00058085000a8a84648a8a8464820a210081026a10879e6d7348208f8aa80129248081288434c8888803012a88b80a8bacdc46196208421080080988284120140981200030c40084030bc36cfd4f8fcdfe865f6a860510608a03212103025408085e905ea8aaa88217b106b5a47594065540071860212be4556787171121207001503058aad4145697c1e4794a10745480061b620050000330000040412b8454c12120104a2da3840105430ec82180580c1cc050022124924089812012a60666252b8b8474812b84540a09a00280212a80a0045440000009a3636071c444441304000b08036b88fb0de3cc031c83324085871035894482d0c2272c25488f82011a85104c31212898428212017a8f8dee01200030cf7ee185154650060406555a8308200121b034d58545441b8a8444a12120104a2ca086c1ac68020350357340500c0210405513441c003faa56827254100c05028a8f05ee0b5c8802954423409f8aa80bd824841c046f21433820540bdb8cff3babf456d2393d95820a434685806ca55e0da2c0178a5e7819a1600480a5a4d034c0b002060a79b8806e14c80040d1f3cce2668e1020059020006e3020f006e40407737b88a801282481007b88ab32028236310048140d0a8888000000092b805cfd13043466605bd4651b8b84540a2eb45581866380e2c03064e1021000451f82596c305f85980117170004205ba9105b8aa88cb2c10489e9780400f44a20700010c12d0530c114308580d12013712d85340245200085854401069331a8104d0348862840411102d5980c024008206268ab655444312d8f8d7c8d098f380f434003958362d2ad0a451c085860300c09a8021727407f800ffc21200000efffe1a39dea7b06f1c774a75c69bf8aa800592484105b889b38888830300a8446206368694b2ca6084210804802d5980896c08029a12232c020304362d000cc028591142041304004010b00e0010010520110005f817ef803d00013f013f3e003d9892049821149a0d02a2c454656010f8c0f308f802ffc4fe780869dc772028f8aa8400100018d000f3803803207000d2520826078c95b668495c08b504212d010b2990599804952f40a849e0c0fca2335085050000a200c0d059282611145ada881044160008f82514800700a20c2502004007f8a54036d2610c2810205350a4008028d78a855115143530a58ec23bf0aa45d29216081212010488857010f800f3c00002aa845d2420140421012036020800004020121281842008208005521137121201048259ef2008521ca74e14d34c7147f8aa80009248002d000cf3003034442d0000c3001b0145021f0f020813b18c07042af825a2200600020c5576508000521208002d0451020904000802200800054061d01d0001a8030a402900006a00707f007f00000d489381fd107f0d55a205000104b8a8cfc030434808054540b8619682b8a8cce270757202601ac6c4110004514245a608b8a8cfe2607374042d058ed107fa55b7249ecb0842138d030410411c3222f8a280f8849882c0f8fa8033522606f8e85ce205f866402baf86089a25390ea80081b820a803b8b8cde23036820740b8ba80a82dccd1c30d04300ce3110418078e6df21f0c00f0e367d51ff8a8912d908241bdf8ddfb883433230000a880d0003000db4c00841645ad4bd0a65500904018d8f85540114144040088aa40fabdffdd6f3b2418d836308c0c370371c11c402000005124101200ab8c22636434b800efc80100aa884bae10109c27304cb88a910582484100b846488088802005b8454802bd455120924180210804014007d07dd01d2001f107cf803e10003e523e3e6e3e0d00260749050c01b8464b10126028bdd0513b120088a24209c74808071c07f8a284d890128252e074001340564640fa5984fa40dfc0673c00185836b80e0c131134e44ed0a640bd91c6414006b21488720545e804fee0bdf8ddc0fde60039de64340d0000000001048252b87b601363660600d2510452a888a2a25902281c57380e14080565e01e0a01033327999e0d00a605410904d805f0d134003101d8f859e22d000cf3030f86000c03990607046a0649a70c12062014060008580000220800f8aa804a28001090244010082202210010f80001f824a210c88948e2102032022d240cf3f8020ce6038e8a000e83890af8aa919830120307128ab728222313000008a2004918610502810404008801010080042001009010002080010044020001020001002200400008080001001110099a00402664010004440119a002009de00100011100219a0010024450010000444004d35000800888a0011240401202080030d81202089820122010011080024140b820920000000000410400606060005814058000b88a80024540209200b88a80b882480060666500b88a80b8824800b88280b880c8109019902080210800408007d5800080020108a888806106001202089820122010751550a889800000001000041000000000000000005822058000b88a80b8824800000000000000000000000024000000000000000000000000000000000000000000007c09407c00003e012803e00000000000000000000000000410000180c0003003000000000000000000000036009048001501500002a0354000000000010080000410000020100002002000000000000000000000000000000000000000000000005005405210000001041200000000002400000000000000000000000000000000000004100000000000000000000000000000000000002010000000000000000050050000000000010080240000000100800020020000040008000000800020007a01f007a080003d003e003d02000000414016062800c0d09882800080480040094870000000984024000000009840240020072050100131022000000006000048980614004044d8200426600000000001009098828012001090000102200000e00a00000027002940988280000414a0da4800414000010090a02aa220000000982012002608280000012000000540000000158000000000000000000410000180c000300300000410000180c0000000000100800020020000040008000000800028000000150000a700000000004140201200064148982112a0102112409882800081080000414098201200900590504800b4b1c000000000000000a88890008208c040504300000000000000000000000000000000000000701e0701407405007402800044400004108208400000000000000090909000000000000100800004100000000000000000982609800000000024010080000000000100800020020000000000000000000000000000000000000000000000009c09c09c00008c01e808c00000520054005200000029000a8002900000000202000c0202000c0000380202000c020008000030000700e002a8444000060014a04a480202000cb88a80412400207b2880100eb1210002028a8c02b8454c2092380202000cb80004000030000000e00202000c1202000c00003802a8444c120208003030000300e000003003a0000943026980060200042600000c00002802008280000014000058000001c0020200042612023c02212800984a68880104805828400540c020005203600202000c0298414c2012180298414c980414008070001001600202000c26020c3c0180d80236051c00444022433010441aa0080840c2a0040104050e40020020402431000202000c0202000c0000380202000c020008000030000000e098020828980208288148900202000c0200080000300000009000000003a0a8b8cec002b8454ce3ee1802b8456cb88a8081483040244060a8a84448a8b8454820921002b8454c9800040000308088806098113980c04c02134c0ec0128843401236051400f0481212030c12000801e0f0008e08801212030c8826041800f0780612093c360208604630300e30e01801d182e0980600141298818040142800000208988280405428200820c0981603140012010402716800000000160208002010000e00c00001700360000017000d4000000170003b80000000170000da000200080200002000000000000090500552200600280600006000041400000018000000900000000180,0xa16078450b04422858341142c1c0aa160f0550b080229584c1142c2808b16008850b0a822858581142c350aa161b8450b0e4228585c1142c3008a16190550a82432858761142c3d08a161f8450b10422a58841242a017ea16220488a805a2854201962c0d10b16078858b04442c58262162c1510a150b0658b05c42c58322142c6e08a16390450b1d822858f21142c7d0aa163f8450b20c228590e1142c8b08b163a0858b1dc42c58f62162c7f10b16418858b21c42c59162162c4510b160d8858b07442c583e215aa1e0cb16100858b08842c58482162c2510b16130858b0a042c58642162c3512b161d8858b10c42c58822162c3f12b161e8850b23c22859261162c8f10a164c0450b27022c59262162c9710b164c8858b2704a859421142ca608b164f8858b28842859561142cb108a165b8450b2f022c594c2162ca910b16568858b2c442858d41542c670ab16378858b1c04ac58e42142c5d08a162d8458b1944a858c61172c6710b16348858b1ac42c58da2162c4e10b16260858b12842c58902162c4710a16250450b120228588c1142a460ca162c8450b15c22858aa1142c5308a16278450b144228589c1142c4c08b162b8858b15442c58a62172c5110b16278858b16c42858be1162c5910a95288658b17442c58be2162c6112b16318850a97832854dc1982c711ce15381a50b02422858161142c0d0aa16098550b054228582e1142c1908a16110450b0902285016114280d0aa14078458b0a842850221142a260cb16160858b0c042c585c214281308a140a8450a05c2285032114281a08a140e0450a0782285040114282208b161b8850a8d03ac5872254282408a14140450a0982285054114282c09315004a90b0060445408ee42a037d11600b680a839844540cea22a036901502b08ca801d405406c622a0275015063080a80582c580e2162c0310a14048480a8498405428c222a0668d15189468a8f8aa8584a154282508a95038680a82582ad4021946a030ca95028654a830334540051a2a0e28c16068e61b004744544cd222a127531500cf88b035c44581ee202a2261015103080a8798445428ea42a038931501cf90a8122445806e242a0689215044488b049c445828e622a0c7531600c888a839d405430c222a107521500c488b005c445410ea22c0165115063480a841840542cc14261108a13048450982c2284c1a154260f08d15261570a928d3058b639c2a5a34e153a1a60b12c7b854586a02a2461035133180a8a18405454c202a25610150d3080a8b18405460c202a3161015173088a859d405438c1c2a06351150c3a88b025c3854286a22c1070d150e1460b0b073a54026a02a005921601c088b00db3454085202a0458c160c8e60b01475058136262a18951150e3a88a8bda44543cea62a029525603c08ca851ac4580ae222c076d215054498a82674c54193a82c01b141605d8a0a806a5058034a82c03b10151a3088a869d284c58114262a08a1314045098882a84c4811426260aa13128450984c2284c2a114261708a130c845098682284c38114261e08a131004708804f404402c1c220b3ce11069e80880d838441e7a0220560a12048450902c2b8442079c22123d01103b070880cf28481a154240f08a12088470881cf284826114241508a120b845090642284834114241c08a120f04509080228484411c22143ce110b1f5090902a8484a114242808a1213045090a8228485811c2a8c351163bb288a969a445494d262c4f910151c3080a8e98405478c202a3e610151b3080a9018405484c202a4461015233080a921840549ec202a5563015253080a931840549cc202a516101529b088a8f1a445440ee22a2275115123a98b1024cc58552262a3495315204a88a8add44545aee22a2f751151b3a80a8796445830e222c16711160d3888b071c4c543d2a22a2575115133a88b079c445452ea22a317711513ba88b081c445844e222c247111612b888b099c44581ada42a077d015062c98a84274854291262c059131502ce98a81a5445812ca82c0fb141602d890a83a24854311282a05ab41603d298b042448581b0281e13a130f0ac6a0786684c002b1a61e1b8d4000cd098006e3503c3f468001fa134f10469800823c03830aa000185540f12d088708994c3c4d1a81c01a940f07d098784634c00231a80013a120e00be987836350001f427000d8cb0f0088900005f443802d22000168b0f068858783c42c3c222161e1310d0e0096708860f444400ea0220c61111013a888811d38443479c221c3ce110f1e708880f40441cc20221061111033a8088258c04424c2222087730e004a787835240383ca9e1e0b48b0f0e885878644ac3c362161e1710a0e0b8460700482c3c062161e1510a0e068450702422838161541c0f08a0e088450704c228382a11c22223ce11121e708894f38444c79c22283ce11161e7088a8f38445c7dc22303ce11191e7088d4f38446e79c22383ce111d1f7088f0f38447c79c22403d0110a318088598404430c20221a610110e30888829d444418ea2220e75111083a888849d444428ea0221e611110b3a8088898404448c202220611110c3a708938f38449e7dc22513ce11299e708954fb844ae79c22593ee112d9e708974fb8448c79c22483ce11251e708930f38448479c22443d0111e308088f9840444cc2022286101117318088c18404462c202234610111b308088e18404474c20222a6301116308088958c44434ea2221c751110f3b888881dc44444ea600308d40012d09878f634c004d1a4002a7940f1751a000ba8483854f221c286540f24d19800d63503c774280049a14001dd19878c2348386af2400357910014329879063483882f2700418d40f275098793e34400baca4004179400275098013e3443864ca01c2e5510e1f328070e95440064ca0002e551001f328200e955000016a600009520f00c090700df4800030281c18a54000c5290000dfc83828fa89c1ea54000f52907069f3c003e91e1e1d48f0f0fa578007523c00269201c4254f0e1c22907099f3c385889e1e214b20e103e78789523c3c4691e5e2448f0016227800e113c004291e00234910e1334880099abc004891e00254910e393290013de48389ef22004c6700e28aa8071ed54838c2f221c5d66f0e2da278015513838e069e1c554510e263280010953c388c89e004644d0e261458799442c3cce2161e6910b0f35895879b442c3cde2161e7010b0f39085879d042c3cc22161e6310c0f388e6030ec83038764181c3920c061c906030dc8503cbf4261e618ef0f25a478791d23c3c9291e1e3f48f0f20a478790d23c3c8a91c1c4a34f0f1ea47878a923c3c5891a1c3e28c0e1b906870c4a3c3c509181c3520c0e19106070c0830385c4181c2c20c061a906030c88301860418002c20c0e1410607098830384a4181c2420c0e151060309483018484180c22211001132800079540384aaa0002554f0f0ba478786523c3c369161e2612b0f140858787c4ac3c402161e2210b0f120858789442838321141c1a08a0e0e0450707823c3c2291e1e1548f0f09a478003d23c002291e001548f000ba478006523c003691e000b48f0006a478783d23038264181c0f20c0e08906070348ac3c0e2161e2c10b0f17085878c042c3c542141c2608a0e10045070882a838481541c2508b0f19085878d443018584141c3008a0e15045070a0228385c1141c2c08c0e0a1062705883038304181c1a20b0e0c0a58704052c38242961c1416b0e0b0a6070708b0383c4161c1a14b0e0e0a60708082c383c2981c2220c06151058797c42c3cba2161e5b10b0f2c8858795c42838ae1141c5508a0e298550714422838b61141c590aa0e2e8450717c2a838dc1541c6a08a0e338450718c22c3c9e2561e4e10b0f260858792842c3c902161e5310b0f2888587954428389e1161e4710b0f228850711822838881141c4e08a0e26045071282a838901161e4310b0f20885878fc42cbc7a2161e3b10a0e2104507104228387e1141c3d08b0f1b885870e852c3c722141c3208a0e1d845070e4228386a1541c3708c8617106030a082c385c2965c3014b0e160a5870e052c386e2961c3514b0e190a58708052c38442961c2414b0e128a60309882c38542961c2814b0e130aa03806b50007d6a81e01ad44f01d798700664c38032640c0187a1000e290300e150005b6a600039920001c2903016148000b0a80018b512600b8880005c441806e681c25a740012d29800aa440382eba01c195cf0f13248030657400032b9e00264920f0dc098704a548003702600129700e0aae90002e1440006e220c057130e01cc90700e148380b0a41c078530e014aa007ae15018076280c01b110605b8a0000ec5000b16e600029520000c488002dc44181ae22000d7120600c49070061c43806e221c017110e02b880700d844380ee221c016500e02b080701d844000ae200c056300601b08000058400006c201c0757700f530b80007050385d4a41c2a7d40017527878dd23c3c7291e1e2e48f0f18247878c92bc3c6a9281c3ba520e1a3e980062544385ed281c1ea930e0c4b907856048002b0221c0d7100e0730827031844181ee200c0a611060838883049c401818c200c0e6300e0a318070598403830c201c1a6100e083080704983c382889cdc1435111123a8070016443800ea21c0f7110e013a887835b483c070261c019d10e023a887041cc43824e261c0e9730e01cf907006244380cea21c0964e0f009ca03016c50380b6241e078130e02ce887029d5038036241c048920e01c4907005e4818071220c007520602448c7051c443810ea21e036d00e022c787805244380cd221c0c6900606ae880019a40181ebe2000c6900006ae80304d7401822ba0000f5f00008ae8030557400026ba00c175d0000aae80005d73c182c9a01c0d5d00e07ae8070457403826b9e0c114ef0609a67830513bc00269de00144cf0e07a678704533c001e99e00114cf0e06a68030058403802c322001c110f00b688700da403802ba200016d10001b480700556003d2b9e1c0144f0e03a2c000071bc181a99e0c0f4cf0006a678300533c000299c0c013ce00009e80300573c380299c1c013cb0e068a58703c534380051a1c032cd060096680004b2c38022965c0314aae008655700c328380a1941c070caae048754702833c382699e1c144cf0e0b27787061338383079c1c203ce0e0f1e707070fb8383479e0c184cf000b267800613b8183479c0c223ce06101e703078f38183879c1c163ce2e0a1e703048f38182c79c0c143ce060c1e700058f3800287980c1420c060e1060306883018304180c1620c06101060307882838201941c160ce0e091e707040f38381e79c0c103ce06079e700048f38002079c000f3ce00069e707034f38381679c0c0d3ce00059e687038a3818167980c1320a8e0906787815238380c69e000744d0e0e14607834738380269a1c0428d0e039660780472c38122951c0c0cc0e019158701453018224180c0f20d00001460701c8480122f60007b5520030bc88018594000a2aa600618d000322a80719153c00b68a8805fa1200303ea001d68503ceb42600768d30f3b469071d9e4838ecfa400767920e55bc8071f554438eeca61e918d20e48bd9802463440120ca20076650003eaa787291138391869e1c7044e0e3a1a780291138011869e007044e003a1a7001c0d34390451a1c582ae0e2d1a680160a3401045181e751cd0e361460316c83400d851800751cc06331060019883018ba4180c6320c002e9060018c838009469c005a34c062b9060714c83000ae4181c5520c062c9060016c83000b24181c5b20c0e2e9060715c83038b24181c6320c0e2f9060317c83000be4161e7f10b0f4188587a1c42c3d162561e8f10b0f4988587a5c42c00fe2161e9910b00418858021c4ac0116216008f10b00498858025c42c0132216009c10b0f3b885879ec43000e2396007710b003d885801e06303cb639a004c28c002d8e58317452c18b62960c5914b062b8a58017452c00b6296005914b002b8a6800f8a303c96398004b1cc0e2790603138830189e4180c5120c00279060013883038a24180c5320c062a9058312853000aa418005320c00289158313052c389e2961c4e14b0e288a58715452c38a62d61c5714b06270a58313c52c18a22d6804e14b00260a58315452c18a6296004f14b00288a5801545ac00a6296006110b0031885801944ac00be216805d12b002d8958016442c00ae216005512a062b8450315422818a61140c5108a06278450015c22800aa114005308a00288450317422818b61140c5908a0e390450317c22c00ce2140c6708a002c8450318c2a838fa1141c7f08a0e3b045071e422839061541c8708a0e458450723c2ac00d2216006b12b0036885801bc42c00e0216007210b003a085031c822800dc114005d08a002d8450018c22800be1140c6e08a0635055001a822800ce1140c7d08a063c845031d822800e4114007608a063f8450320c2a8190e1140c8b08a003e845001e422800fe11400830aa06478450021c2280116114008f08b0027885801384ac0098216004a10b00240858014c42c00a2214004f08a0027045131302a818941140c4808a0623045031382280090154004c08a00250458011c42c008a216004310a00230550011022818881140c420aa06208450010822c007e216003d10b0020885030fc228187a114004108a001f845000f42300076418003920b001b885800ec42c0072218003720c001a905800d442c186e298003020c0017106000c882c00642160c3514b0018085830c852c005c2160c3a14b061c0b5030dc22818761140c3908b001d0a5000dc228007611400390ab001c0a5800dc52c006a296003214a061a845030c8228006a11400320b4001dd2a00102a4c006b2681c40a9300204898713e448389efa6004f9120027bea07a36850011b42600609110e2534880129abc3cc291e1e634af002fa4880131b3c3c9e91e1e5148f0f29a478795523c3cae95e1e5948f0f2da47879752bc3cbe91e004f48f0028a478014d23c00aa91e005748f202ca478016d23c00ba91e1e6548f0f33a47879a523c3cd691e1e6d48f0f37a478018523c18ae99e0c594cf0031a478019523c00ce91e006d48f0034a47801ad2bc00ae9de00594d30e3049907181f4438b4d201c4a59000252c900189f4800c3022005a691002fb778314d33c18aa99e0c514ef0627a678014d33c00aa99e00514cf0027a67879352bc009291e004b48f0026a478013923c008e924002a7d2001a3e8800bda3c3c9c91e1e3b48e071e9c7000f4e440078d1e0c3c4ce0f1a9c7078f4e383c8e75c0e4738f0620267070e8f3c187c99e0c464cf062226783109338187479e0c484cf00232670011ce3c008899e00424cf0020267800f9338007479e1c4a4ce0e261e707128f38389079c1c463ef06262678312933c189c99e00484ce0e221e707108f34388c59a1c3d2ce07289c683118b38188879c0c423cf00272678013133c009499c0c4e3ce06261e700144e3400a259a0c512cd002316703128f38189079c0c463ce00211f700128f38009079c00463ee00221e7800dd23c007291e003b48f001ea47800fd23c006a91e002a48f0014257800b123c005c91c0c253ce06121e700090f38004479c00203ce200f1e700070f3c008291e804348f0022a46030f8830007c4180c4220c06201060010883000804181c3e22c0e1e106030f08b0007841e003048e00129e7800c923838586981c4c20c0e2510607120830389c4161c4814c06251060312082c38982961c4a14c0626106001188300094458004822c00261158011852c0094296004814c0e221164711883038844169c4414b0e210a60311082c388c2980c4620c00221060710082c387c2d61c4014b0e1e0a6830f4b34186a59a003d2cd001a966800c4a300050418002a20c0013115800b0530004a4160c2a14b06140a5800a852c18602d60c2e14b00180a5800b85ac1858296002c10b0015085800a04300048418002220b00140a58309852c004c2160c2516b00130a5800944ac004a298002020c000f106000708b00034456002410c000c1058309052c00442160c4616b06220a58310852c1890296004414b06200a5830f852c0084296004014a0618055030b822818581141c3c0ca0018045000b82281878194003c0cb06110a58009052c00442940c2a08a06140458308052c0040216001f10b00100b5800f852c00782960c3c14a0013045000b02280054114002808a0613049871024483880fa4002e81200203ea000d2a443878d201c2e5d00e182e8030e57403854ba01c2c5d006182e8030d57401864ba00c375d0001aae8000c9740006eba81c2aa940e1a549870aa45038495261c299540015549800a655000495260024954000f5498003a54c383d2a6001e9500e12ae90787e0483c4b024001f8340002d8a0301ecd0000f62600039d30002ce98001e74818111240c06892000344a0381eb50000f5a4000a89206064490302e148181512400088920006c388784db443818ea21c0e752060744883031d443828d221c107500e0d2c887049d440026da4000c892000744880031d440028d220c0e75106083a883049d5000a35200c485d000232e8031197400088be01c3d5d006212e8031117400084ba01c395d00e1dae8030fd73c38909a0003d5d00620ae8000fd7400082ba01c3c5900e1aae8070c9740386eb9e1c394ef0e20267870f933c387899e1c3b4d0061dae8000e57c00078b20003b5d0061eae7871093bc388c99e1c444d40720d6a00106b4c00692e81c42a930e204aa0010aa4c00812a400358120020c09870d25483c6b0241e2a8110f1436a03896b50004b5a200326d20012c08070fd7403882be01c425cf0e1ba77870d5340384cb2200226f10014368000996441840e22001e711060f388000696403848c220c22711001038880089c5038115681c07b140e01d8a07826b5000115261c0a9d30e064e98703a744383cea21c227510e123a887081d44383ce221c1a7110e0e39887061c44382ce281c01a540f02d698780634c380b22a1be899400f3a3a83f9abd403cb22a0000b960ef254a03026cd03c034281c07a560ef1ca90701df5000075a600069740006d9a0387eb501c335a8001fad4000cd6a03036c4c001f3240c14892000a44883081d44003cea2002075100113a887081c440038e240c10892000844a00026c4c00193a600099930e084898002674c00213a4001185300084890003605000075280074b540005d6a0001e9d0381b6281c09b140705d69078360cc381b3261c099d30e04cc98701e7483816f251c0d8520e044490702a24838191241c068920603c2883021d5800037a41c098510e04b888781db40380eba400078120003c288301dc480016f22000771100073a880041d440024ea6000599106053a880029d440010ea200076d00603ae80301d840000eba000076110e0a3a887059d443830ea21c1a7510e0e3a883051d44182cea20c18751060d3a880051d403840c201c226100e0f3090703a2443c2eda40c0f84f0e03a6880061d441834e220c1c771000d3a880069c441838e22001c751060f3a803081844002cea20c16711060c38880061c44002ce200c1e610060e3078001d3441828e22001d6f0060f2e8030897401840be00c245d000112e8000797400040ba01c225f006132e8030957401858be00c285d000132e8000a17400048ba000255d00e142e8030a9740185cbe01c265d00e122e7830b933c185899e0c254cf0612268000b97400060ba1002c5cf0017268000a973c005899e00254cf0012267830c133c186499e0c354cf061ca67830dd33c386499c1c3c3ce0e201e7070f8f3c385c99e1c2c4cf0e15267870a133c386099e0c2a4cf06142678309933c187699e003b4cf001e277030f0f38187c79c003c3ee06201e700100f38007c79e00304cf001aa67800e533c006e99e00324cf0015267800a133c004c9a200176d10007b8880041c383c5871c002c34e0e181e7070b8fb8385479c1c283ce000d1e700060f32002c418001420f000a22600044834184c59a00262cc00099058007442c00362160c1e14b000c8860003c82e0026216001710b000a8852706832c18382960c1a14b060c0a58007852c0038296001a14b000c0a7070e0fb8386e79c1c353ce061b9f7030d4f38187079c00353ce001c1e7000dcf38006479c00303ee00171e7000b0f38184c79c00283ce00151e700098f3838647dc1c2c3ce06191e707098f38185879c0c303ce06171e7030a8f38185079a0c2c2cd0016166078b072818441140c2508a061204500094228004812200147110006b690001df401834ba0001a5d00e0e318030717400034c60001c5d00e0f2e8070697403840ba01c1c5d0000e3078307133c004499e001c4cf0e12a678709133c384499e1c264cf06112678708133c383c99e1c1c4cf0e0d2678308133c183c99e0c1a4cf000d2678008133c003c99c0e2c38e00161c880049c401820c2000106100609308130518400024c200c16610000a308000598400018c20000e61000053080001d534001c518000d20c0606905800344401830c20001862d0e0d16700050d34003851c1c253ce0e121e707088fb4384c596001110b0007895830585ac002c2960c1414b06090a58005052c00242e4000389200024490000e0440000ea2000275106013a883011d440008ea000005910004b2880019d44180cea200036d00601ae80000d7400008b1e00015100e062c8070258403806b9c1e0538e0f069c8000316381c3675c1e1b38e000d9c78700d33838067de0c034db0000e478000d33c180e99c0c033ce00019e780015238380e79c000634d0e079670301cf38000e79c000134d000099680010a380000818000124b00000c5800044301802418000120c2f028e5830405303c3239a0c1a2cd000d1658004052c001e2960c0f14b06068a58302c52c001a29a0c032cd00019660003472c001629900011cb06028a58001452c98062946cbf08a166b0550aa9832854fe1942a920cd15441470aa60d34555451c2ab835116493368a960a3058ea3a02a5761115383488aa8da44595eca02a6e61115443480a96584054b4c202a5e61015313088a8e9d445470ea22a3c75115213a88a919d4054ccc202a6a61015383080a9d184054eec202a7b610153fb080aa0d8c4547cea22a4075115223a88a921d445494ea22a3475116183888b0c9cc4586ae622a4c7511527ba88a941d4454a4ea22a4e77015252c88b0ddcc45870e202a2b59116143888b0a9c445858e222c2e711160bb698a8527445844da22c2864a16038450b01422ad8061142c0108a14038450a0142285006114280109116773280aa1984c54e92e62a4e971152a3b88a959d4454b0ea62a5e951152d3a88a971d4454c0ea22c3a73116203889b0f1c44587ce622c42711162238a0a832a4c541d2a82c12b1116193690a892248582b0242a147d4150854a0a852a284c0e114260508a130184509804228480e114240508a12018450900423844be79c22603ce11311f708990fb844cc79c22683ce11351f7089c0f3844e879c22773ce113d9e7089fcf38450679c22873ce11451e748a38fb8452479c226c3d0112cb180895d84044a6c202255610112631808939840449ec2022516101122308089198404490c20224a610112031808909844444aea2222676b4f5888507298228b9421141c9808a0e4e045072ac22839621141cbc08a0e5b84587a984ac3d522161ead10b0f510850724c22c3d382161e9f10c0f538f607a3473c39108981c7920c0e3e906071c883038ec4181c6620c0e35106071b882c38f22961c5d14b0e310b5871a852c38cc2961c7d14b0e3b0a5871c852c38dc29c22963ce114c9e708a70f2c38b62961c5914b0e2f8a687144b383ca271c1c4e3cf0f38a47879cd23838b27dc1c573ce0e2a9f70714cf3838a279c1c4f3d10e49328072216c03930a9e1e7548f0f3b247879dd23c3cf291c1c643ce0e331e80716963838c079c1c5d3ce2e2d9e70717cf3838c479c1e5f38d0e2f9680897984044c4c2022666301137308089a98c044b4c22223e751111d3a8888f1d44445eea2222d7511114ba8888add444462ea22234751111b3a8888e1d444488ea2224875111253a888939d444498ea2224f75111283a888949d5038c9522224075111213a888919d4c38213a81c10b130e0a4e90705224838230a2222774f0e27268070958403888be21e1f6ef0e27a678714533c38989941c220d20f30c08070a9844384aea01c2660f0e2aa68070a183c38a69941c2c0d10f2eb678716533c38ae9a01c465d00e242e9079060443c7eda01c386100e1b308878c9b403868c201c2e6300e18b08070b18403860c221c227120e084480734d5400110b261eab8d2004b3c8872bd9503d4f4261cab9110e51b4787a0523c011089e007148f003aa57879ed23c3cfa91c1c9834c0e4e107879fd238391479a1c8828c0e439060720c83038fe4180c7f20c063e906031e483018e44180c7620c0e459160723883039244181c9820b0e450a58721c52c391c2961c9214a0649845032602281938114009808a004e04503284228194c1140cab0aa06588458028842c014c216009f12a0049845831f452c18ec2d61c8314b063c8a6031b883018d4418006a20b06330a58019852c18c42d60c5f16b00310a58017c53000dc4160c6e14b06350a5801a852c18e42961c7f14a0e370650717834838eefa21c70693003b488071c163c38cc99e1e8348f0f42a47871b933c38d49a21e916cf0f47a4787a1d23c3d1691e1c704cf0e3a267871dd33c38f699e0c5f4cf0631a678018d33c00be9a0005a58f06372678319933c18d499c1c6c3ce0e3d9e7071fcf38390679c1c873ce0e3a1e7071dcf3838e079c1e6f38e0e341e7071a8f3818be79c0c603ce06311e78316d33c00b699c0c5b3ce00271e703190f3818cc79c0c683ce06351e700174f3800b67dc00593ce002b9f703164f3818ae79c0c553ee06289e70313cfb818ba79c00553ce00299e700144fb81cbe71c005f38e06299e70013cf3418be59a1c6e2ca0e288650711834c38ed226005e9700e2cb080715d84038aac601c4f5d00e28ae80714d74038aaba01c4c5d00e272e80714d840389ec201c516300e2bae80716574038b6ba81c51a940f255698713a54c009d2a45e4f8110f2636807131840389cc201c4a611401fb68070f98403888c201c3c6100e24308071198403884c201c406300627ae8031397400098ba00c515d00629af8071297401874c201c3a610061c308030d98401868c200c316100018308030c1840185cc200c2c63000153078717d33c38c69a00c4a5cf0e2da6700130f400090ba00c4c5d000252e8000b98401854c60002c6100012b05030b032800441140c2008a0010045030782501c6b5a61c419910e15388830b1c441850e221c267510613388830a9cc4004ce220c247110612b9880091c401850c2200257100613308400a1840004cc281e25ad40f15568870b9c443860e221c327310e1238887095c48004b0a21c2c7140715568870a1c44384ce6400188940f0cd69870926503c3f5a81e0dad00612b08030918400048c200c22610001130800081840003cc640c18890060d3090305214800290e61c119920e0c44900041f38001a71c000138e07029c703834e34181e59a000f2cc00028e59000c52818181d40c0a0ca26048650301c3381c027141c0108a0e028450700c22c1802296000114a06028650701c2c439dcca000d35710075b2807315640018ab5e1ca844e0e5c1a7802a11b801706e200a36910055b38002d15403968a9e00a44910066327802bd23c015291c0ca23d40053d09002cde50018f4281ec7a2f065226787a5d23c3d3491e0c9f4ef004fa6787a4d2b8393279c1ca23ce0e4e1e70727cf38193879c0c9f3ee004c1e607acc730194c4180cab22c0053106032c4834019651800b31cc0055906002c483039424181ca620d0055146002848400130a9c009834d0e5514703264fbc00ee91e007b48f803fa578020d23c010e95c1c8e3ce06439e78022d238191479c1c923ee0e4b1e703238fb8192479c0c963ce00461e700240f3801287940cbc08a065b845002f022c016221400b708a005085500298228015611400b108b0054885802b4430014e396009b18b00580c58328452c193829600a114c00461260023472c010e296007d14b06418a58321c5ac19142960c8e14b00450a58727052c19242980ca120b064c0a58023852c01242d6009814b004e0b60322c830191c458008b20b003f8a58020c52c00e4296007616b003c8a5831fc530011c4180c9220c064c1058726053001244180c9c20c004c1060027083019064180c8722c003f9060020c8b0010e418007d20c003c906001d882c00dc29a008828c0039106831b8b3400dc5940c6e0ca062f065001b832800bc1a600909110048b678720d33c192099e00904cf0e43a678325933c012e91e00964cf0f4e24787a7d23c391699e1c904cf064da678026923c013699e009c4930e48489001ddf440110d241c927d200483e80316d74018baba0005b5d0062fae8072296400114b621c886900e37309001de04400ecda00c6e6100037309871d25c83cef0201c6a6110f3b368071c184038baba01c626300e333080318d74018aac200c576100630ae80316584000babe00059630002ab080015d84400cce22006a7110037388801c9c4400ece22007971006372e8001a984000d4be200627100031ae80017d74000c2ba00c675d006353080019d74018d4ba2007069000382c7801d133c18e899e00774cf063ba67831ed33c00f699e0c834cf063fa678020d33c00fe99c0c7f3ce063d9e7031dcf3800f679c00773cf0643a678322d338190679e1c7f4ce0f449c78023d23c010e99c007d3ce00409e78024d23c011699c00853ce00441e703a24e38011271a0c7f2cd003f967801b933c00d499e00704cf0638267031d0f381cde71c006f3900027ae800145740009cba000535d0062aae80015574018aeba00c595d0002bae80016573c00cc99c00643ce00311e7001a0fb800d879c0c703ce06361e7001c0f3800e879c005f3ce00301e68017cb2800a21940c510ca06230650011832800581a41e638110f30b680718d74800c702200616d006333080017984000c4c2000666140729d6a0014eb50008b5a80035ad40722d698013e64c38bd2a81e5dad30020cc80719d74400a6e220c537110628b8880145c4438a0ee20c4f7110027b8880139d4c38af3640c4f8510e273a88713dd48009f0a20c4e75100253a880131dc8009f022004e6d00023308031298400098c200c466100624308031318400090c600c446100621318001118400084c208c3e610062030800101840007cc200c516100627b080314d840189cc60004a6100e2fae80718574038bcc201c5a6100028b080014d840009ec20004e61006313080317984018b4c20005a613001acc90310214800810a21c3c751001e38a0712ac44007cea21c427710e203a9030d6148006b0a20c37711061c388800ddcc40070e220c3a711001d38887111d44387cee21c487510e263a883109d441880ea20c4073106223a883121d440080ea2004071100223a880109d441894ea2004875106233a880119d5000555e81e3dad10e1b3a8870e1d441870ea21c3a7510e1bb88830f1c440078ea6002a9930e1acc8830d9d44006cea81e30ad30e154ca0309ac50004d6281e4cad30e244c880109c441878ea20c42711061f3a8830f9c44007ce22003a7520e20428870e1c441874ea20038754061859a000c2c443874e241c358510617388830c1c44186ae220030711001ab98830c9cc40064e221c2b7710616ba90007a144184cea20c277510612ba8870a5d44384eee20c2b7510614bb8870d5c443868ea21c317510e16ba8870bdd441868ea20c317520615428800a5d440068ea200317510017ba8800b5d4800550a20c2f7710013ba8800add441844ea40c18852000c42883091dc40048ea80c10b340008589800466cc002b3280c20b140010589070aa14c003d3a200267510012bb90307a14838491261c15993000a4ea0306ac4c383d3a41c188540f07d6a07042a501c1b5a8000dad4000d58a03052cd000215280014b33000c4e980092748183d124001e890001d308000e1840006cc200c3c610001e308800a9cc40050e22002c7110017388000d18400062c18002c1cc000c8e50007822818381140c220ca0011065000702281834114001a08a060b0650005832818321148c1a0ca000c8452006832800181d4000a0ca060b84503054228002e114001508a06098450004c238000a71a0c072cd00039660300c8b000064180c0720b06038a60001c82c000e2950c120ca00090650302c2281812116000710b000188500024228180a11440090ca8003865000143280022114000f08a06088450303c228181a114000d08a00058450001c228180e114000508a0601845030042280006114000108a16768458b36c428557e1962cb310d15659468aba8a3855ae6d82ce91ce15779a88b33993059663a02aa4610154db180aa7d8405520c202a9661015453088a9ddd4454c8ea22a6875115363a88a9c1dc454e8ea22c627111629b888b145c4458aae222c4671116243888b13dc4458aee622c4a71116263888b139c4858490222a78751153e3a88aa01d445508ea22a8675116333888b1a9c4054e0b222c7971116373888b165c4458b6e222c5d711162fb888b181c4c54313a42a1e89115453a88aa39d4458fae222c72711163b3890a8aa24c54492a82a18a8e11511e708aa4f38455c7dc22b43ce115d1e708a7cf3845487a02270610113a31607b4873039784581cb62110e67326072c483039564161cb014b0e5e0a5872d85a8397e1141cd608b0f59885872ac52c39422961ca614a0e3f86507248338457e7a0229f610114db0808a198404506c20227f610114530808a41840452cc2022a461011543078725933438fe59c1ca43cf0f512478726d3c038eec20227b631113f3b8089dd84444f4ea2227775111333a8889d1d4444c8ea2226875111423a888a01d4444d8ea2227075111463a888a21d44451cea01c74611112b3a888951d4444b0ea2225a751112e3a888979d4444c0ea222627510e293a887129d44388ce940c0e0ca00070651300c32a980219440030ca20008668732ca3039884181cc920c06609060733483439d45181cd020b0f6d88607354828197e1160cbc14b065b0a5832ac52c19602980cb620c065e1058329852c014c29e1ce844f0e652280736d538396879c1cba3cf0f5324787aa523c3d5a91e00a44ce0e6b9a7072b8f38395279c1ea638c0e609070026cf2818fe1d41ca60d00e52ac787ad523c3d7291e1ebd48f0f6024787ac52bc394899e1c9f4cd0e4e168072198403906c201c7f6100e3db0887a55b403936c201c966100e48308071a974018e4ba00c70611003eb88001b974018e8c601c8a6100e3cae8071f574438fcea21c807510e3d3b8871ddd4038dcba01c725f00e3b2e887199d4438bcea21c5c7510e2d3b887159d4438b0ea20c55711062bb8880155c4418b2e221c647510e303a887189d4418b6e221c747510e383a8871a1d4438d8ea21c547510e27b8883141dc4189eea20c4c7520630c2883159d4418a4ea20c547520e2fc2887155c4438a2e221c537110e2bb8887165c4438c4e621c5b7340e2ed9a0312ac48389d0a21c5d7310e2fb8887101c443884e220c447110623388870f1c44387ce221c447110e2338887121c443894e221c4c712061244a0706ac5038416281c26b140e1858987096748383d0a40c248520e0f449070aa24c38313a81e11ad40f0ad7a03846b4c38492e41c248540e0a5598706664801e2f2000db54f0074227073bcdb801de6a400d27af0061a478031d23c019891c00d734d007114780329134197e59a00bf2cf005aa47802ed23c018091c00ba3ce07531c700290f38015279c0ca93ce06571e7002b8f38014c71c0cb43ce005a1e7032e8f38197e79c1ec438e07621c78035123c01b091f00cf48e00621c603324830199a4180cd020c00669060335482c01b621800d520c0068105803206a801ac11800d21ca005f8450335822c017829600b614b00580a5802cc430198841800c122c0062106003248b019b241800d920c00609270027cf34013a61800b620b20558a6002f08a8014c194007f0ca0649065002483a8194c1a400aa7d10058b69002ae0480196fa00ca46100e642c800321640395cc2000a4631004838880255bc0193ec20009f6310f58b68072a1840393ec201ca46300052ac78028923c3d8491e1ec348e0e5f9e78027d238194879a0c9c2cd004e168032418401914c200c9b630064b308002418400114c20009b610004b309002460440118e2200887110040b8880215c4018fec200c8361006433080020d84018eec200c7b610063cae8031d974000fec20007b610003bb18001e57c43930e220c98711064e38887271c443942e220098711004e38883285c440142e200086610063eae8001f57401902be200927300040ae883249c40392cba60081991003b3a883205c4418e8ea20072751063cb88831f5c4400dcea20c70751063138883199c4400c0e2300667510635398801a9d4418dce220c6c75000392e8001d184000ecba00c855f00042ae8001c184418c0ea20c5e771002e3a88015dcc400b2e62005a751002db8883175c4418bee22005d711002fb8887249c443918ea21c887500e40ae8072157403912ba00c895d10642b8883221c443908ea21c817110e473a887215c4438f2e621c7d711063bba8831c9c401928ba000915d0004a2e883241cc41918e2000895d00646ae8002357401922ba40c9085106413a880201d4400f8ea20078751063f3b8831e9d4418ece240061851063038883171d4418b4ea20c58751002b3a880161d4400a4ea2005475100283a88013dd4c00af3220c4a711002238880119c441890e62004871300354d8831a9d4818ed0a20062751002f3a8871a9c4438dce221c72712003b42887199c4438c0e220c6675106313a883131c44189ce22004a731002638a0012ac4c00813a6004e9d100273890310224c38c7324004e8910e273890313a2501879628003cb140e265898712274800811240034893001a4e9030d22cc00553e40c2a89200154490009224c00333281c3cb130e174e9800926483869166001e994070ad6a00056b5000295280011ad4000c5498707a65038315142cfc0aa16888460b3fc73455f251a2b0f28a156a8650abb032c59e821c2b0235115493a88b249c445902e222c8573116443880aaa16405550c222c9871116483888b231c4458eeda22c4e6d4153554a0b17e95058af6282a4aa94162152a0b0eac5054555282c25b13151a4ea0b096950543d5282c1ea54160c58a0b062948595b0242a907f215474498aa0a54854ef1242c7783316304898a97a74854c4fa62a4e9d2152b4490b13e04854811242a348b315124e90b0d60485468f941ced08c0f748e607364828397e19a1cbf2d0115730808ad18404574c1c22c33d0115fb0888a65d444528ee2229c75111503a888a95d444554ee01c8d5cc0f7f8e6873e4a2c3dec21c1d0234b0e6f8a5033b422839f81140cbf0ca0e6a868073d553c01ba92000f554f007024687370b3039bc4161cbf14b065f8a787b8d2383dc671c1cc33d00e5a307832a5340397ec201cb75d00e5d307872a53503dc74201cb55d10655b88802adc403936ba01c9f5d1065338880299c5039714e21ca57510e503a8072bd7443938ea01ca95d10e4cba887251dc43918e201c945d00e48ae887241c443910e200c965d00e522e8002597401936ba41c818530e3bcc8871d9c4838d50a40c5e8930e2bce98017a74838bd1241c748940e3554a07986b48389d12c1de28940e2fd8b8778676038674aa13e0b0b0f8708580438428022215a1d0f28d0087945033f02ac01ec21400ed08a007e046803e4a3001de49800fe24b00798c58038062819aa19400d50ca007606700408d3401d061a010130d067a966803d4b3439ea5981cf620c067b106003d883019bc41800de20c00748e5803d452c01b82960cdf14a005f865802fc5b83df471c0efa38f0f7c257003e8e3c01f0924010278e26709e80039963c019299c0ee338e00719d683370b3401b859e00e148e005f1e78332533819867a000d45d006722e80039175001c74200cb55d00e6a2e900395f3c19ce99e00e74cf005c288032dd73c015299c00a0410005bae80335173c399299c00db3d4005c528872a9d4801570a40090851064e3a883259dc41932ea20096771004cba987b123441940ea20c9e751004e3a9002d2148016b022009e75100503a80026d740193eba0009f5d006522e8002917401952be00caf5f00054ae8002d5740015eba00ca861100413b8002a1844191cea20c9275100473a880249dcc395b2220c8a75100453a883219d44010cea600a68f3004ec898723664c01173241cb17920e553f9032962c8014b1641c968920e4842907a4604819390a4005e893003a4e9871aa74c39052a40074892063a449072022481919124008c894062cd8a00166c5000b5526006a954072cd6a00166b5000914b80001cea16938458b474428560019c2b1735116663888aae1d44556cea22ab075115553a88b2adc44554aea22ca671115503a88aa79d445538ea22c9c711154cba88aa59d4455e6d222cf0651166d3688b2d5b405592c622cac71115543488b285c44592ade02b135b015743080ab9964055b2c1c22e13f01171b0888ac9d404586c161f2610a0e8a0450345022c19f02940cec0ce0e8b9a60742c8ac39f02941cec0ce0f879c687428bc03a2eb1e1cfe4f00e7f2c8873c194039e8b9c1ce13f0117430808b458443964ea21cc67110e55b8887b8db443d88da21cac7110e5338887399ac039d0c201cf15d00e732c80738d84039a2c201cc36110e54348004e1534023661c011736b009308580424528024e11401000cb00820c50340c3381e4a71c012538d068516680428bb4021a618010d24c06859160042c8c0022eb1c01073ce008920703c3ce38021e7201d0854f067f2680042153c01fc9a00d015d00080ae7033e0f3801e87a200f3690067eae8003f964001faba200f06700678318003c184219e4ba000f25d1066ab8880369b4019d0c2000e8611006ab8880339cc019b2c6000d96110667388802fdd401992c2000c9611065fba8832fdcc41970ea200bf731005c3a8832d9d441960ea200b6751005ab68832b1c441954ea200b0751005638883295d440154ea200a86910052ba50b4e422c5a6825c2b4634a158b0660b454738565869c22f83ce118b9f708c50f283a541141d030cc0f8a8e587440539461a79c1f2538f0e812678739d3b83a946941d190ca06950460748082c1a2029e1f2948e0f981d7074b0db43a3c59e1d2144e0e8b9e787c392b83a2879e1d054ce0e869e7873dd13839f07dc014634b009d085034643a8027211401160cd00969860348082c023c2960d2814e0099a0680478b34024661a0d1e2cc009010600470930022a396010c18e07981c7004c0eb8025869e012948f0090a2780469438023e79c0d1c3ee068c1e78343533c021a99e010e4ae008a9f7804193381a1a79e0d064cf007ba250b52422c5a8821a2b4728a15958668ac90a305a7c3961f3a10a0ea0845874a052c3e962140d4108d0ea3955074c83303e7c3981d3620d0e9a96687490a280292116014b10d00a3945004ac3a81a64198013d24c009f0e5804d452c1a7829a0d352cd009a966034d8830026c41a013130d0092146004bc92c02363162d5010a159f865874f052c3aa62941d4f08b0fab0850353c22c3a98296012e18b00ab0858354c52c02a22960d4c14b00a28a5004fc32c0276356014218b16ac8950b554228569a1942b570ca0ea18650055422802ae1940d430ca00a6865075602281ab01141d520ca06a90650057422802b81142d5c0810000e848a3f0124522809226fc04914950248a500124529c0922714049139502489d0012452b0092274e069145e0248a3541244d7809226d5069134c8248a26412450dc0d2266e0491417024898b81245040092281604914068248a04c1244c40092260704914048248a01c124500a092a8030491400824898581244c26092260d0491301824898041264c1209326050491200834890141a4480609224bc049126a834893f012439780921c6e0490c37024894501244a54092254004913ac0348953812448dc0d2242e049121002489264124385c092182e0490c1002487080124382c0921816049120b0248904c126481a092240904912038248704c12438120921c050490e018248700412430220921c0d0490c068248602c12430120921c070490c0382486014124300609218010490637024829b812410dc092162e0490617024820b8124145c092062e0490a10024858801242040092166e0490a37024841b8124285c092102e0490c5e02485af0124297809210bc04912ac02483080124144009208200490a0b024830581242c2c09210160490a0882482858124102c09216110490b068248503412420220920c0d04906088248284412410220920a0d04904068248582c1242816092100d0490b048248402c124201209214090490b038248501c124200e0920c0704906058248282c12410160920c090490404824828241240c12092080704905038248181c1242c0a09214050490a0182484014124180a09216030490b0082485004124200609210010490502824820141240c0a0920c0304905018248200c124140209206010490600824820041240df809202fc049007e024823f012416220d217140490e8a034864501a42a280921114049068a024824441240e220920511049018882480444124124e0920727049029382480c9c124024e092192a0490b95024854a8124164e0920d2a0490e95024844a81243a8009219400490ba002482ce412412720d207390490aa0024845001240a720d20339049009c8248350012406900921d4e0490ca702485d38124169009209480490aa702481d201240a900d2014804908a70248353812416aa092095504903aa82480d5412402aa09205550490eac024865601242eb0092155804904b002481d801240ac0092036004900b002482d8012402be092075f04905af8248257c1240abe092035f04902ad82482d6c12412b6092075b04901ad8248056c12422b00920d58049065e02482af012411780d206bc049025e03480af0124017809216d5049006a8248135412405aa0921cfc0490c7e02485bf012431aa09210d50490a7e024843f012415f80920cfc049027e0348535412419aa0920ad5049046a82481b5412439aa092006e0490237024819b812404dc0921c990490c4c8248526412421320920c99049054c824822641240d320920499049004c82485a641240532092022e0490217024800b81240c400920420049011002480080124042c0920016049030b0248105812400220920411049010882481844124041a092060d0490206824800341240c16092040b04900058248082c1240812092020904900048248001c124080e0920207049020282480814124000a092020304900018248180c1240806092020104902008248000412058160102c0d00816080042b0500a058300102c1c00816110040b09802058740102c3c008161f0040b10002058840106c4400816230042b12002058940102c4c02816170040702c0201816010000b0080e068040b138020d8a20102c53008162a8040b15c020589e0102c37008162c8040b17c02058b60102c5d00816310040b19802058dc0502c6a00816390040b1d802058f20102c7f00816418040b1f4020590e0102c8a00816470040b24802059300102c9c00816508040b298020597e0102cd500816760040b48802059f60102d3700816a30140b550020181a0101c1000800068040004002018200109c14008460a0042005002038300105c1c008060c004000600209838010401c008061100407088020b84c0100022008201300413098020385c0101c370280e1d004030b8020005c0101c3c008061b814030e8020006e050003a0080e1f0040710002038840101c44008061e004030f8020388c0100c40008001e004000f802018840100040008062200400108020188c0501c480088e2501407130020389c0500c480080e278040714402038a60101c550080e2b804071640205ab40102d6200816b08040b5780200088010004602800240040012802018940510c4c028002600400138020189c0100c4f00806288040314c020009e010005100800298040716c02018aa0101c5d0088e2f8040315c02000aa0100c59008862d8040015c02000b2010005b008002e8040317402018be010005f0080e3e804071e402038ec0101c720080e310040719802038dc0101c6a00806310040319802039060101c7f0080639004031b802018d40100c7d008063c8040320c02018fe010007d008003c8040020c02000fe01000620080033004001b802000d40100c760080039004401d8020390e0101c8a0080e470040321c02019140100c8e0080043804032480a139240101c98008064c004032700a039380101ca10080e5301400228020011c0100092008004c00403284020013801000a1008065300400298020197e0501cbf0080e6a814002fc02019aa01000d50080e76004033b002001d80100cfb0080e91004074dc02039f601000fb0080691004004880201a6e01001370080ea300403518020028c0101d5400806aa004005500201ab40101d620080eb0804075680203abc0100d6200800b10040358402002c2010015a00806af00400578021d8020102c0300836028040b01c0205812011dc01008e6008047000402238060110c03008000180417014020980a010400500886038040701c020000e0101c090080604804000240,0x1e22162284025418b0a54ffee4158e48fcc2ce093ab05d40a03f0d5ed9ebc1b95373f8106a4e98871ad84290ea02069220885fb4842afb06208899504b0f09f63881ee67a2a03f6fe2f580c8c51811179f8dd623c0b4e7849194dec8955f4bb9131123cac1f5220c444dd8061907572ad72025cbd6340fac5c460218cc7d88476addfd09750fb0013f539b180bfd32fe053f20d330b00326da38ad317dc744fdf878ee85d6dc1e8ce99403da1f7dd07e987d5a9030734d9211b3171a43a9fcca8830725bb10c9a387b22640a0ac46685f6fc900eea5792695692025a11a5182b4fedd2c2e025f7105ffc90c20c7d45db40794ffe5433e744da06baa3e9e0defc11ba1cd2977303b87ee9c07aced3b511a69afcc2434fc7184dcbfbb08a9be62da14c73ec1e28ac866104f936cda9147270ad23baf52564cddf257c933a1d7e92f099a14273c527065012660b8a3566fd894d0c511526f300eb85007f8d88a9b3fcd5959c05e9e29142f21c54474287cacc9977395e93b7282c02ac3ee5999c5ec4b65ae70396f23cdb31b989325a35b3be2747bf626610fb3b21cd1fd10ceac30f41dc4060634d040e749cf641a1a74bb03aa836eb076fb1f528f149dcd81e93780842fa6877205d93983b8b7b195531687220e22c2f73458528a52710a1f5afd813da846e80e9128db05edd76b38baad80fe16f3bcde02d23227185731a3408b178e5fe15696acd42a0c4f00867d9b93d0cc4c8bdd191c72126315e0ccd0610531230d67a9dcc195a4fbd634c6049e421943d3b8d9db139c1ba731ec2382588a5471f86a5b84d5170390b17f09684657d5b90a6a3e6c603015ecd30688146b60e139b36821fa5034047b48b50096cdb45c13c33a054305c317706428fa5f13131638e283fb3b7c5496c03a87e87c16e1624e0ea409cdf5a80411d82a3089912f2110bd1666e2e3d94a14604e799b8c821905019f03e7b235b1f09bc6ef68fb70e4fa6bb01d7e01e7e3cb37a6944a375b82032a5eb1a1300a9f283e65a599486bbdce5906ec07cd227e92bf24698913c46c5c26560ca35541d2cb0c21203499a62005e3a58a7967a7a2cd2f679ac00314b6ab0892322c911371d36451fe71911e53b8f49c8abbfedaf0eb39c5f20923d12100e6ed7d6447f8fdc9186f6227932c5a7cbe3aee2539064b7bab50e766305d0cf25f72040127ca2405010a08146f2590900c656fce01ddf5a7c045e7aac00f168ef109e1ed4b02359af0043b383ce60485b8ce93195fb81c7c4484fc4b90be235976e21cd331179b2de7eaf0ae6cf672eec39dee912984068406fc5b3e84aa4c6ef159e18609f22722b03747e67879ed38dab1bd0f9ab5bf7d7378672b246e15099bc85223e7a1cba524c1367c52a0677a2b7114a97f734d0ff8105a5349131fa634f3d3e588945208f97775cc8634a4b92b22c49c1d4847f8fdc909898b1c7141fd9dbe2a4b601d4817c9b30120ef75a923ae74cc4548ae2a30c93d167c0f3dac8dd21a829836821ac707111b1666fa30af4bf247e1b0942857e238c0e135704aa4734c0744aeb7e05697d7939d927a76fcb21525e7613a180b30e27cdd241513600f2d9956380d61b41f963c668da62a0642897b60e32ebd051014d5b5a36d121268a6be189f13696bad00f5ddf2c04373d1eec55c9ecbf8606ea33740ccc7b647bd4bad79249bdd331b7b6e09f4b43c7dd659329379cc2b74c701ab5ed41231bc702225a91eb79cf0f9d4c91f4e4c0e144a09a0d664b9528a51d88679a1d0be1b5734e27e0906c629d75d33ab6545a381b3a3f234c489e244fd257e486bbdce58f2cde9a51f32d2cca41bb01f348024f9448b8f6528518139e66e32086414067c0f9ec8d6c7c26f1bbda3edc393e9aec075f8079f8bdd5cbf8259c3f8f4408954a2c872f5e2f1415ee1312347dc16655351dc0847f8fdc909898b1c724bb3a9684c4b37ef4b3be01188dafdfc84141fd9dbe2a4b601d4589383a90f590dcca171eca50a30273ccdc6410c8280cf81f3d91ad8f84de377b47db8727d35d80ebf00f3f1e59bd34a4f122b0d4a39461428f996966520093e512435dee72c837603e6913f495f9234c489e2687a66f2500c068d6a3e363f53448bc8f6091ee6304d3b9284d4a7efda0ce50d9b1d5ea3a44a1d537a1c000a964cc61453c012aaca96abacfd56a5eff9ab4e58c4a5a5fad9b0ba505fa515e3c37cd2c400c53e597048418b69c482ad70ee27ec1e5f080414d59fcdea9ed3add8545d13e712369069a4456da4de096cb444b949e1a02b2dadd94c15d49868d4be65deced92287d3c97d4fd77b3ba3228b87331ac3acf6992c151fd15f7bc404285360a6f1f2c3955e38b5c20cc6d552596a02cacc231958155dce551ca1c4a96a645a1ab0968e4c4ac7d20ffb458a4abd444438bca0ab668dafc7b4bfeb4f862532cde074927ce20c6d690a4c91b01d0a91e64669342d5c2147c9b8989e69348fcdcb22111c525506961d388a0db86951ba71c7ea530be50237845689e4361d87c08ad2377792b0cd50022b92ea764c693a8fc956a0872931b0fbc12a0ff2c0a5408a3970aa98505115519ffc125811b5064b71af510be77e1da1589745e22feb76b1271d3b54f47732422e0f82a1f8a1f0ce9f14435a4bdcc9550ad3e0e3778dfc1dcc1222c38f11c178392d185e92e457315268bd2d184e74ec638574c52b20b7758cc51803d89ec3224d0b3084af3e08151daad3e324971d0a66eea70dcd50ca5f91c122d6f62b8b44f1859ac79c3cb86ecfbc17ae700373584c89206f0b17884ebad244f18ad71160397b081ac7b2ffc348e1d62e9f978ccea3329687117658f6ee25c784e2d378e0ff8ac21d1b87baa364020a146410c8280fb77dbbd1107ff684343757760507f676f88ff1fb9213131638e2a4b601d4589383a90b8f6528518139e66e61322b9f8c745f4b09982b29f53435c44966ac4ab794dec42b381b45a5ec638d33335273e46c4a8ec38a35d9e138dc363d3d0d5e07c9fa9150fd80ad85a04cc049541d9bb318871e6d878ed9497751ea2f8b323f1dbdbb881d93c0390acf35d52017bc7f442b3ec49c8a4daa2711e2d50fca4f066c454c2a22e1a88e748351399f3450a3eed83c34988c99ea8c5848e114267dbf52549bd3ce4b59666d6983bf7fa13387c05426d28cc134e6717ee09e50fec813fa3f23a2854418634772ea0dc907932cd524157826a4e65eb4145267720a8cf98a3a57ac47338afce42df84ccc490209cc9fff5d4c3072bc2a617e543564b835d6b169b9e4d69edfd49ae6aa1e145dc3e10b29fefbd8d9461404b32596ce9fd52c242a3ca9c2205255bd891d62c816350d5b07239f6659209428be3215de9c4d693842fe2ede206283688a8d7ca56b29aecf43ae3140094ca5f8e2cf1104d706d19be3f8df23cf9063ba82226d238f35e54799af59ef9236d8f45386da5d6b50bfac6f3c1fa77ab5d3de26a70c7e647722d214a5aa4239fac0f943fe2e6267ba2461352085359a238b044ed351501c446606ea038eb8a4eae1b179aa1435347a7fa6649a0f44ebee69d41b24728df7d7e8eb2c71aa740ece0f029b1141169bac38ec02ba470164a9dcdf8e3bae944257b0933b6e7c9e796bd5050f1e56c0d1b58bfe84359e7868e694e93454d4e657b09a8fe9732327d032de7838181c4dc51c8cf9f1608fc3322c5fa766b9289074e9c4bb9a9bb56a90736568e8746dc35a940c9a848f79b9efbcc4361aefc106d2adc9b8f3ab6c041e638bcf4370e2f2726f0ac5fbd3353d6e2a299e3457455301e5683cb1f6a90b5163f2a552b3e854dd8f62cc93598823d0e7ebca69fb2bcf5e41d9a22fe7eb71672d075a3dc71e12277913c14ea680784470694e2d05a5c9a28c50b2348d4d4e66995f123cd4293f639aa5a87a1358dcd2d06ba3782ccd85c05239ba0ccaa733df8fc5c682ee2d9cea832d7d1ac9c09b636ae2996c6d26f9c5cd6209d889ac26c647521ff4c96a0d8ae975041b5aa31fff0721f4081f13f27bf11bb68f9e231d99f7cb899b3f7b3b72c771a1214cf5e539e51c7e29d2f397f6c60e6d1e305c0d9fc98fc99b92cd5f3877f865e6ce350e44d9ad4b0b9b3628f703674f235e6d0a16af0d629980f9accb658b35b26211c6c7804c74daeb98129b6fdd2d936f1c88946e02b82a0da72248e9b948e290378a1defc6fe5d4c50ace8055414cd9c0812df427c4c5c3f5f0e0cb78e90819bcf0dbc341222ffa473b9098492013ff20f83c59801ff8690a041cc405a88742da8a115c6381e19f03e7b235b1f09bc6ef68fb70e4fa6bb030e7b699e647dcb8acc66e43b118ab22d9631ebbd46e6614dc58cce51541b9a0d811db349ec1520603a460c0c2f0d69d9815efdbc2b84ca7fa525ee03f4a97c491193fa9af4114af94fd84c7c2b1409c66cba493f961409256084e3241bb01f3475f8079f8f2cde9a51f32d2cca40127ca24a326faae94cf7175936041c88249c0e4e2489fa4afc90d77b9cb2417363de4698913c4b2852c8e16da667f12ebfe5c5c5f85aa81497130a9e0d2b571641d32334b4401b70d408ba4f623185edad3631b0a918051408f8c4adef3393994ddac122e575203a66fd6f41cd8f602c519d50c5dc337725e5e668d0be90cc6464d799774db522fa4d91da5f1d9a6e0bdf6510017b8683062fdc1147e5f7d19448bff55e38188bd52013273d3f20641f075c0c6ccd80a98b00622732695647064a5ebeecc9064ea7991af439f32307148a6547e960cca11fce59963ca0372f69d0cfa6463f4250c8eaab1397d5068c42fd0b40f05ed04affcbdb4092c97bc9a9822f8d32ea66497c5a18c9990b63994556bae32ba967c865ed578d0c00aeff8182079cf8308d5e8f661d3d1678ce5a026b1a611f81c334092fe659999cc68c56247aa98ee2124a2d497921064f03d82cd75733141b40ec72b359036f786aa212320d772ca8c1a65348ce34dc04d4e69ef9ff20d479d00317f3a963730c67320e633e082f4c9c427519b68562d53636f10c06d346c4ccdb7be8f02477a3c80aef26959a9d7315e4143622a21a6367c53a262e5eefa8b7d2013b15c2f480238a66465aa3694cda9602adf7d1e3d031aa4315d5cb48dd2b349260a6aa41121720b12281176c745a75246284674f1650777d6552144fdfc2428222414869b71094dfc8ce75a08e2e077416afbf386ff67aa3921571148a399dfeef47ba8b5d28d495e04906cdea01a64ddf8f246236567e8d83eca5d3945020d25ff8578c4da0c88a89e6fee06ced9c7ea5abebfbe4c593a2e45cae4a2bdd927f30111acf55df10c570bd2007725ceca54a36040c253ab8e644b0d0ca4a97090e68d477a8f8ea528c80bd47ff87c408d58abac5252d369122450ff654a8b514522fda025e115f4db19a33753ed5473d7568a8af88ce41122aaf01220b09afb4507ff52245718fd6ec3c70e754a75e33de50b723ffa811a38c614129bf339dff3eb353c7c7a0e87402dcfd0ea09f2fa1d81034f33b8076222aaf013ced208dbc0d250a8e13a414a5e8d8b1a2ace712b6b2a18231ee538645cab4f0a9c66a0d35289161a5a49d28b454c1b8d60c908cba53d34a3ca03a71a7b7844931e446a94346c38133301222a6d41a4e64e81b81e69eb1a41b12c29a2e925f66d7262dfab01aa5a7fe02c9740e35a813bf54d334fce943669ecba471544e147452048ed9ae3ac38995cb735b23c14a599400284b07e7651c4929b486da40fad76f0b1d5ac46e764a53efb8ce64e2a083a8923cae03ada18462463ac97b667cc8bfbcd7f3e091d2b42345035ef8c9dcab8a095de569d21f7a8cd2be3b9537a141149f7ced235542c1b3a2978797f7553c5969874eae41d0b6d8f4b2930fb7d2a2c63286d660d5eb100f47813c9166e023373dcf32962617ce6598f5bb36619f94388f03e7d394e07c3f38148fb3514e99fe895f3a3f781fed280ef6ec1d0081fa2320635879f3f6a2df1c7ca691070fcc6e2cfa005d150e40e16e3c67bf29282cf9d6c29f9f7848ccd3ec9029bc7e86ad294f999224a9f8ac4ae53dcf89cf27c9a56cf8f6cd9ea121cbba5304394c3ea38ae17a400e10f7a9214828ae4d38a4675b072a8ea7e0a673574c8b5d4c7adae9ff2f5e2d19d593c808af9b9cce504a5b3cfacc1a07af62843cf53f5be09cddceac63a147818276834acb4ee84ec151c4f226423727b50cc6a78355e0527e8fbc0bbd9486e14bc2ed8648e449b94dc6f16379bb37e2dc037a853680cac14aa803195bf380777d69f01179eab002808504005a3996400c8c51813fc182fa280d50999d04437230a0da6a7583f006e7c08070320bcffa55b2d9fcda349c3f4db473c7fc589ae4fef19bf9201a39ea53f4e160a281040e22100cf48e79ff3480083f9a0ce667d66767c8f9979fd59f0fd03ee3eb7004da7cd6eaa94fc09e79a9f868c50a3ec253bf4765e30810e4f52bbe1cd9d023a3a2e3c5047559a5c50e17a9e9e9c65c4d83020b75b54055c0a22cf860f0221ee4ff2cd3d7af2e107ba69155cf618cdf99f3ba4c983e2bc1ee67bbf00f34f649305c1e9570aae3cd95fe947a704edf8f50fa22591891d3803ce8e842277697bf080972f58d1581cc79c1f7c6636043bd2fefcb98ad6e21009276f7165f2fe4836a2fcec8a8776e7113223a72f11c41ed0403c5a3bc48a2c83d106068a4963c3d7a61479920af9481ba8d7a1357a82a65a9fb45cc94e3c9e45369ba3a12581df50e42c27d89aa064e92ad277e99ca2508781d0437e00400a3be87e7166744a92ae6502a165d1deb5deb62be51716d9b7cc6abf534c116148bcd32af3ba1bcd960d8299a950451d054a90fa88dcb220069a8612d50324c5a5146542299e2a7e5a3f95494db06caa6fb746d4c5486bbc948f266c91c2ad1472a43e12c74c41a5f0a941613b751be94ff2a0edd106f43171e3b0785c46b7d013faa811e1ab0096430b5fd4e7ce5c6251033350571cb4d7ff140c2da2627cc95a520f29e12521e67fccd339bf90b2877da90268e7a6e3a69e0bf42ce3ba9d1f9a80a754224e31005561cdaed91938eea0e1a7410db2fce4570bf09cc9ffd1c3940342187619e9560ed9ed1ec9d2e9f4653ab44e6c07b5612130f3d78d9e9da06cfb33b6bc14be71e004888e61c05c11d109b0c93abe881ba76bb96d78effdb01e9e518ce9838e868bf67a916770ce5f63e579d0af195f3ab0e0d54769d423f0efbb80019e488f9513d35571f47bb63e01cdf32e2d69c2e25a773aa2ddf786f9368a7ce15caf32999eb9d1739552d41871a531eb8e5633a1a9b32dab1a361fb31046bb7759c0d66a74699b4771e743649040606c0a960a0d71182059b64a9b6636333998c6c9b3e9cce460489c1ba883d5637957ac9e6fba2974cdf0405349bbe6aee53965bfac8704eccf40e1d1a36b9a1574abc389f38c7c70a4bd544e021422a1a29e5edd361cd2d486bca7b528d95f7f731b6b5e3cc3695d59a06e34ee7e8d20454061a593e57e34e7ac07669589bcfcd1fda5091aade53173520250aa69baba4ecd448f75f9ac2e3d12354a661f467def57ecd094cd541a2ea0dc533bc2e70c6716a41a4cd74d72d19992cc41330a8959665ccc979cbd760a8597a4b55e82f3a3817a5e5f16948bcaa07aa97b953aa92f5ec6ff25e9f9aba4bd158d6a97d85e0072f9178d2e5eeb96bbccb7c7d1d98642436e34975a62062bd87bdcbe2afdee18871efb4337979eba690070ec8cd3f527299e32b8bf3501299be6b0b65be4d834ed409b4ba67a334d36b86e6a223bbb0d5427bdd1ac8c34aa35d44ce186c2f791b4dd03c67b9941b9408322e94a245f8ab09f4be98e917989167eee30dd27876643512164c6e3243518e67828731731afe2663467fa8cd9bb3d419795143432974deca660cbff70d078e78f1a4ed3620352029eac6b4beafb0ccb5a1b619bd4d8223431d1ca0696263f1cd8ba81a11a99d720e35b97a09e6c844b28cca49afbc993fecb623272dd70a64d7b03b8c9ad7ebb9962fe04032a9dbe3a5e81aabd8bd077de617997ab952f41eca2c5eb2673c4bde5b0461795b6df72f70cc80e5e937fd78bd6462ca193928df2328185a7c6532ed690be45ec9117de50b252fa40d2685fb42a0f8c075275697f99d76932e879bae6643d26accaed664c1837715f130d1726c0606e24e4cc225993f98766290e35c435ccc6b7348474d099c27319b464c6433bf398526b6e5dc10d6f6b1541a50603c033fc47f1a6bcf71cd8d83184821ae6dc48035301c2986859e9284d758bcbe9a35a39e83694dc61e677ffbaa8cf61cadc193c594bf314752a1663a653cfccfc5a905194b91e6131639181c63e0df958d02b982b1a17eeecd3461acdb26942f7c2cccee7e2e9a10ced47335b6aad86885f243553d02eb9b0d7134eb4f800a82ec7317d539571b7c082e497b823599a107aab7d7d40d963fec5f2387d86f01709455206c6f8ea91d53ac24312a34ae142506167144a3df1c80d3b37b2542f2ef81e442e83ccae885124c2d15897a752376627ef4880029f09426fa39d2e9bde6b269d390c44ecdec966854227be50f617143a2ac8daec46ec881fc9100053b5284df46e25d37bcca4d3a72172a4c58f8694b5ebca429a71d12953c63f348a87e7d5f152e5f8c0a82c46b7059dc21bceb4762ff214313347ca899711e051a2e33dca8e0fc5cd485255db2943bc27d5a4391622b5448d655911e10bab0513770d5b2e45178a74350d154e868e0eb04335bdb66c6344bab5075ec4d8cc3c4832c942e1305980ab462b1a7a95e1620cd41cacc84298659e87414ab278a149d63b0613220c663d453fad1aaaa8053813d502a8f1f3a0c7184b03f31e6ac6808ee93b1208dae4b207f4849d42198997279f562c80ece663651db38500d4dfed15b49a26acc5ceb1991859e5dbac8d3f54d46ac7b48eb80546d7975da298b9ca74f78521a8ae64adf8d59f1523baa0aa91ad451e9ab24aed82b2ed5e78318c1ee862a1f567c548eea82aa46b546eebfe3a7bd3bb694567b679eba08e8be53f388a06270f7d32c4cf63bf2895eab22e95fb997aa2bd565d355836a67c2afae55c1526b459db24641d9b53c29a899c742b8a4590d9267069d47d0e1049a13177a91768be59628017e8ac2c2514b581545eb6a2c9768693e47a00f21b6925fa3d7a239ae7aa7f8208eaee8a7aa7299bf444ce4bcad6970cff195241e659a273af0d3e4d08eba1e9620dbcb92738f6001dc57a50c3bfbb471a78daba660f3802e071ea9ffd4d3b1aacab871c739b7ce1bfa8931cab3fa5239c8b7ee282440be5d03457c0620913367340d3bd06e810c756f100e6b46b9ff6f1c033dc945bc47c8001fccfae0b8049ae033ef235efb50086c0e0c900d783196d9b1aad11c360f850fc6deb03a0cdb3bf33c1ad33d31c35d6773e27474e987905c98a021d554ab314acf63c0c7109f7bf8e101051d1bff6e6b338ccffd446aab4c1c4db4947149b4c5c14b35b15d87e6b02a70bcdc3fe5101b485360736febeefa6d8b12334dcefea2d1a0a993d83456f92f6686700ec0de1e3dd39be0a602d37522c6a06a19e7fc4d3c2a5ac9b1961420352eed3b46cc6df170d981dc5c9b90b2fff34cb0c78a69b5090f0d30a8a139c550955d377a84acc71af69094dea95dfd9a6faa3d036bcb45c86ced9a220dc33e00b9ae1e4bf8376726d2a6c19a56ccda9756951b251dfa434b92a2726a2f93920d3c3a6e61aa88a4ca35886fba66ed904a4ce16ae7b89cab5cbd937c9b64807068738b0db9626a89baa11a093a4e4db7c702eab5ecde5915469d9534956385c2362e7143221d4e440c2c09cc1dc22939fbdc7ae77ebb7550e9e13ed21b74f0aff3cb16899467d052ee4cf3d220219de520e43406faa3667f9c5b7ccec47c6499d6a0c5b33ead732667c010808d4c303511b380384837e9988260ca97ac68d54fa16f9b4aa99460654bd6340ca97ac68d03971049b74f0aff340e5c412713fb3000e27f660018996b9133d5dacf5a7bf65c0b0c4cb5c8999ee75b0233e27bedc6763f3cf8e27f66001c08b0b9e389fd9800713fb3000e27f66002b2506f0e5401c1710b63e3f7114e3a9b643088dbe074e603bc86988e8e5c93401fe21aae5b38674ad3e1e1e971c6b7a929d8a1202809967d84d370ff20a5de9407d404cb3eba69b87f9052ef4a03ebe61396898bca32c8276c824de5c43ede98bb7bb7c9d763ab8642e226c17f5adf27d60ba3eb848d5edb53e8218b6d7284e61592ee9ad1a87752280feca2631b68e9551e4e90496fc501896fd5a5a02ea03b9475df10b030b2d794c2d6cdc270f2e7c0bb995812892cead25b00595d075bc8a7ede8f9150544c212b4719db216be7b6cea6ab8f53a5989a4024b1833ae093c095bc9a139915bd57c5b87deb202375e9718e47ce2bd533194391163090b46fddad4dfe01b3e2db6dde8742664bed4b753750ed744c1f9fac2c6088239125cb8eb1c6c57696862ef3dada6994016a310ed6cb2eaee441664430cd2c92ab6645945a72f8b70748eb562480be02c6ca2b2458fef0618ab96ce1ed629e1061ac091d2c25b4a5943ab091a57b5613e49c2ac402e2ae58bd171fc876022061407a72862702a317852ef4a0689824edb2148df8522a84a8f7cb4e8c5f6569aca80c0d5e9c8dd7aae5b3867439defa56b02d650b15f67d442aa3ab01b658e79c26aad226a749d3e3000cbad45441b5f33c3aa4d1f341b1994366107b365e6c24630c4fbf2bad6d07bd84c19c23b0799304c5f07a0962b8d8bc5b967467419b63abaaed6d2492ae2b6cfa2efd6ecdbf222ea171c8f5d922707cbbcb13b652d94424fa56507dae3ede42e6294913072162c676511f5270136553524c0ea96013aed50f149749c0e6e6c553712bc64ac5898c1956a29b70ab4fcbee943f138772cbe2ac46d85698ba42c683a68e4378581a6cb8401dd59ea1146834c3155a1629d5d904c9e44547d98603087b1e4a845d589e03046acc6bd4dd5e090447aaa08705c541b054784f3cd927553b0ca490e048a4fb2e89ee23d6abcebb24b591329dd5a9de6588acf41bf2ed8aa7a82c37a2b35308e83a0d1ed40d70c68abd34deaa2242261846d00514cf26f6f2815130cd19624d6c3b5c6b6ac05f9fabd02d87c556a57f33d554326be059953ab0f70ec3a826afd8a093c68b1cf45686631af8eb4c88b38c1595b48fc52cdb7a32753b57db46be49ffab17f54e805b0e72029263a662ceaa49605f18f8369c4cb02f7a25866d2f0a32a2c4cb424f7489211a1651051c3dbceab9f8ae17a40147e24fe09a1f529e86e8fea698d4ab0249d46025ddba17e6b47c58bf90ffac7a24d20555af37a9b0eb0f0405f42d6fd6aa78c10cd7f8114c230cd0e582634b0d04cbc39563592ba38fc62a921338f81fbe81d0a49451b2133fabb991ece3d6e03d6fdda587d1de99652d8939d2a475ab9ef5f984730292cad06e56648ed85ad63611945bf9979709c0523e5d59a91600ab8c877ad55d2fab967c26d99e4f1a5460123acc59ac3cba7b0288fa790cc972898a4a2eeaebefa5f0a0c9a4c077893c985b802a22e3ff464a5db290818bdc81d8f98055e87aae9615fac51d24fe02a544af15544037e733279c13de460b45aeca1d8b11c0f3f2202dafc6a504752449ec9ac28c41dc582f45337a95c60169534191caac3d9ea6d589d017c728dd677585e5cc8c82a085f83194514be5b28dcc2cf850b78550ea1d5633954063e4959e66e3d554f3daf4fc8e66a33e90c0686a7a22039cf143a159b5c89be5381912358ad821a79e6b043eea01768e472c7051871277822beda68847f90535a8d763fad519a0e91923835e4ca452bc2e928b93f15352862daaaa3ad34c0048aba47f892b9cf2e11f8a3433a2c468a7d450cc7db6864b600950ab77b98a47a47cb44aaa80d7e90883f0311752bab7a3d2d8e40455921c2686e7a90b10bf207a7230371ffa4686fefaa8e2a1275d25e12c60240af538d4a30373f68b8393b991dc79b1b234bc4f3648ff08a8090cee0b7d1f39e5cea39abf665499739aea892453695105e949721cf1b2f94b6dab0ec972a8136534936b6da2d83baa24675202328be497c551e3e7e1523cdf417b46b1389b88ca47aae51d6779b024c7a65a9485d34f6c8da3d62a5137b9d1b22326ca9443ebe24b889accdb8d3248efae26cf50b633958a62fa971b7c2dd0cdbabc2a16d684e34229affd683a5c6198fe8aabb61fabe70ed3af8c7a9676f9ede44b740c8389e47a3dfe369f051b06da8ea700f0123c729f452d72e3f0b884665caea4074fdfbd8f71e8e6984d40888c6727fc9bc73900f57b4381a84a36c2b7bcce4e51408f8c497130a9e172ba901d2b7bcce4e51408f8c497130a9e2262af633445d06e9c87efcd3d5112cd42621f37054544b2d9be88864c1d3513f4d69a224b136e643d1c766086e8b399d0c674f0ea160fb97141742d35a842e1efb509b048fba0e1f08ef4395de0ee8502da19d0e1714cda0beee7b9427417c20864f724dd0b327c47210ed095c41c7fcf286dc0fa0b4dc4b31d2a1fd004a8389fd9800713fb3000e27f66001c4fecc00389fd98009f64dbce102dda2a5174574ca241bf62aa4841b593ed40b72a0e21308776d4fbac16f2855e00e811683f077220b44697466323c0a89b9bae8d4238238ca068ebce04285b658c8244f2b25180b1af022b45774e44cdd2e008d38a3cb108da64c422190279543950a24285ed57abd095aba7fa0dfd10444148c976480b527f7102aeea5021079ffe74198e8d7272f492438e6a4a842a754f58e14afe9d03296eaf2ded2f7dcaaa265e84c964c55feaae9b2f67a4134cd22c32706d38bf49a9661ec9522c652d22fbca6c114e6e3d62bad9b0387b59db53cf55c5b86208cf6a094e6fbc35e9dcac8bc4ddc955fc1783de1ff3299875a08254e34010361d693a043ded1c38ae01e6a818ccf39103db9df991749ec4622e93d88c401b70d4074c8cd2d1006dc3501d32334b4a8519f96556e802931d9dad591506d57056a3a9c323d449349e2294107ed55332b54a054d4ceb549cf83eb72a430259f53d6f3750768b3a714e8c7ed459d422b31a2e114b2e67bfd1b430cc2f1ad7a42690b3b3aa28fbbc55797f8b8cd0e506419bc1342c37374aa7a6ff8d9220dda592091d3767585388e07d0075bd6ed9315c2f4801d9b1e4e83c782372477e2d619cf13c6e2b97bc496ad3c591317048a3bbdf4c497cefc1e4c19afe3cf414e54390b45304de43db6792ec65a3c35c55b4645c5be45f49f6a417ea06105a8740d23f4e08269c62d8af3d20f18d2b571642a19a8d1c6d7c6d818dbef14220d2b57164177b290dc2ef6521b8527e8fbc08e20f682149fa3ef06e3864fe8dd99172398ad1350c11c41ed0454bcad28024c63dd00498c7ba006560a5546509e85f0e32e38fb88677d6a00cae56fd01d2c0a230df384eb49fe4b1d4640d907c2294b9a1fd52d1a76ec97fa748d337469c160bc2817a9146546172b01a9f3b357f5e89c8d1ca4e3ad8de996932f7f7894d61e8af5bac75eca1bd95d01a60b36206bdb65a7f7f36cfbd8365dac9c44ea36a8802c567361d2a6d1ec60741ae48a4c036a67b54d6f0562790e17812995c9c143d53a1169b6868f85764ed420c4519b0f2de7eb731f69506f75e7e26c5f5550c93acfcfda27e0e8bb050cdddb32e10d4ebcdca9247de39d8fd70974be16740e32c1a7993f5b705328ec511bd52e22e9ea84a6c79f529b59ceda5c0c39094c942a3f29b49876e4ff9b010a2a1cc6e634dc0c24128b8c9908c15e3b1218274b10d204521c478075f1fd245934b9198a9779b091402c5786258b19a1597a7a54bbae9a42546d5676a9eb6a3eabf1d725979d3b69c0cdd77dcbeabccbb0d11e9e393f505be3477b297e65bcbc8a7d4426e15bea8fc22a786b3f155f675280affb42f2d63fe8b479966df08241c0e1dcec2296a6ed7373667cb3ea811ae4c7d7be989a2978248da4688ea9d418a576164d2e4662a5de6c24500b15e18962c6685164d2e4662a5de6c24500b15e18962c668551679005ca44ae1e694b8ae7eda9cfa8733545ae8ec8aa2c45cb5574075e3acbc0e3dc5adfe7590b8f161551779ccdf9afaa480cf60c0d223cc458073258e5892bcb26ea39d965e2530dcb01d337c9b1146ea7b57e2ffbf694e8273ad44cd104d97793cd9b35e615736799a2108d0e9d37198952c8f9b19ccd067641d0d310c9fe021c18218d06eb0b74f3f45ef827cbcc1ca5cc39051b0bf61d9f77b433a5fb29f27158a72bce60f112a9e107b2833d05a51c67c7366268f7b348519ff703470409a823cc828fffdecfd0af7f99bec7e0db3deff1ee87d31471ed2263e171a5c54b4ab5a5f5730c86d150dad0ebd3a6ba088835104230b19007cccb6a64fca5150820064e3523df9db73c6fe715bcce7da67881d9c243463a947b04c7ba29db70f50a8c029e47fcfbd3be1ae68ccdd475c819fd1f1f1348077f1a37a900eee6ec121208e580fefd1f7b52f7243f14a4b6a2345e2a954d3ba182ad8be2b857a88981aaeb45f0cd5c406474aaf9f9fac543650db8a61c381a19c032039afabb8d9663d44aedcac5e475e95ab74751ab96bc35a57ae07d8ab3801e361688baf34abcff61495901e6638b09e302d95fe7d73e2c538d459595fa343a9d5633b1510f8e50a389269dee72cc1f0fae78724a29cf2ee4f2ba617c4866eeaa31e2ece0e8d85cc127408ba35cf2a56a196fd6ed0a149cd992a49dd633407807f6bdc7aa26db346e355bd1d355038788dab57cb227ca6ff2038f8e01e2a68b415bf4bb5815df8f9d075ddb8361295e575c2cdca839752787c54f36a3fce1ee1c5121bf4324cdd6d29717aee54df1189c2c180ceb5a7083615adf2a592c5959274176a7c5b62a1f849d35e3cdfba29654be9217809fb7daf2f470855d5536fc00888d6ef9a3e5dc202b5268cd6673b4e0baaa18430ed7c8272002aec54d0f5ebdf9dce0b13146059b0c4fa6aff796c665f86764a2bd2fea1497bdae06fb18e1adea5fad65528c056fe88976a446bbae69128f85be33fe7ab07982d5969626de1abb865613591f230a8b59aa9beda0b85c2f35f93e7c95e9275dd6ef570e729b284ce3eb982b630a8004f0ff2f4ccafdb9c0626b702cdbd69125a13f5baeaaa968bc558fa002b2c179975158b131ce2b5edeca1d4c8457b7ac9a04e9864166089ca7dde9f5520f71735a36ac7f514564bee8e88b89be750b11e85f211e7f55b3fb0ed87481d7efb89270af91ea5a8f2c584de797d5ea11f765d907b91e5ba07b3cf0442f18c6ec89b95ec78ddb5779f9c1f13cdb3913bd95e70a3e6380e49e69d99cf6ae6fd3aca37fea77549db10f23462769f958d24c3fd50b5047d04f5f08de0493529e1e408f13b857fde08014d9144f134d1b51f4724e223d89e11be7b5c20208e3aa40af9c89ef5133854917c26f8bd0c28e1f8783c9bf7dde6e3eb02b22c7453c4ad8e61d3cfd9cd836aaa3ad1936087e56c505c2c5fc25a04d5170396a84c2caac600297a1b51502feaf630bff764e794808b47874a516b043eda3284c34ea65d38eb4eedb314bdd7a85c8bc2e47c9fed5d978610ece883761da109422734a360e006a50e73ecba7aa904d781983b3af37379d65da5da752ae014dc417bdec1422f6cc498b5fb602bf8b9e5e074d815ac051b09fc75b2622d203c6c63f745817a5a84702fb9d741b5dc0ed8d6ade0b024d6a204bd8ad77ae794588a5f072b1c9e3edd6509d03bae4016b365ce933a10afbbbd5a1462916682cd14eb5a5a05402a4b4d43337d6b44bde32c4bde949584330b28afe4d68ad5e9341372bc65a87c573ebe04eade9bc0a950c32cbba93f9674d5832c1cdaaeb6c793559d34d78aa653e7904e462c0249c948b4dd5958a285298f181ce437a811749d3b2643421943d3b83a44a36c6e357f0e2d90ab6461bb59158fb737c6f626e0c3cf1ec12851e41840d8fd9b0bac04e461ea1f12cbf7dbac9d809faa71b6d652b006cf95c7aadaa215acd89861dc9b16dbf3706357b23fae04e6b1ba117bafd4b569f26ce68914de38d0b71749990a7f8ebb62b7aab56ca5ec480d818f58b177c8546c33bd826706b4a5cd10c81d2d471af1af52b35c309baf6b140893cd405dfafd6b7c36d72d3f7e6425a8d280feb685294216ea588642fac8cd1e623f37200c424874b180ce9d44af3dd9c4b5bcb66194b4f1353dd65a5acb7ac7ff22e1581c0285aaea2258a15be412c831957d5ae640492a22b394166a58971a210a7d4dc55259e0db7d0b4453263568d40d092c472b900568628f26af8751355525dd79c02c4c5181389fd9800713fb3000e27f66001c4fecc00711e3717500edb0041807d8c382ed8a0fe659fd0576cd0b83cc056428a9d8adb371966597cd355eae440f875605a48702bca8e78955bb1ab5eb112e75e553bed87dab171e15255631d132f4bd7af15ef7ad952317e96d1665ded209ad169edc316f85a40eae79b61cb6703e43a6c26d9ae95b95a391a2f8918d175e039bfd6ccfbafb9da3186e973d1776efa79009cb8eb5673d0b1508f29f8a9ab911ee53cb14d02a51319fb54bf711be2917a6f88515f7a162cba539b013d159b8ea9a4c0d3753bdd3f06b7ec48165bf4f124c9e0ad924e34c0596a6621026dc8c95d21231a450cfa136f9964246e7a4e88cb6f5e689832b052aa01ba2e07203231460405a3996400a02141030ccc15ca258b19a1454bbcd848a0162bc3037a8536806f50a6d0045e7aac0b26972337ba8c9688d6e191d0defe7ae87bacb6db07748c9584acc595ad798f9e2fa232e044ebb63b937522de4081f99c7297fd537aeabd456fd87e6acc9fb94bce005d6dc2341572e0b6692c0c06d3a1a68d1fe0081a6bd59f85e68d78134c71c373f5d9c64e054cb05e0d77b61cc769aedfd1f4a6dc151fdd02fd6d0b086812adb34d3e9c7499a4640424b510df13568f528d92d3fb3547d9f4d59812af15a0e954ebf82d6ac4618231548f663eabaee65665f0364f0cab7969e09596ca942abcb2003255be76c16aec896ccd681b3db229f865fb26375e0b9eb5b47e56d68b1e8e5b3f798036572d631c0b040b5075645dca21ad0935a4a5b1033fc2ca21196b58bf8133e2e08958c563f4460d2cc1c6466d9c3c011db2770a4b465eb5bd22cdd7a56dd9356c84bb2e8df66266d1121287b7cd677cf5c9539f1ee952ecb412a137067b0d0f3a0e804fd0e9d6f137cb3bbe5d24079428f289020072f020962bbf9487baaabc76ed4bfc513cee2d924596e70f46e8fd92a919826d9904a05e7f25bc372d63f9ff2fb678be96068fa1cfc9c9fbfe550d4084393b88328a1ced02913f96242b211fe438636f4aa7727101914cf3ec2a0d81a6cf439ff69ee8a9de01711c0e382ba485eecf74ab34b8389217bb3dcf6e8d31c1f53f77b13afa6e2647758add7cf1c9e93c1ecbca2514ab7a663a9ab4fa5c13f904ceda33c728654d6ad4aaea5140caa13f94f74a29538556445d56a96a8ec2fea4d11cc4db9a2f5c29e547738d1fa857f4c3bd09629c02a084c1d483a52e2c5ea7b9e49dcff45e91aa6ed3f6954de89a9ea162fe12d026a8b81c858bf84b409aa2e072e5d88bd35d10ba967b639a0c626b0953a06d6e677a69b62a3891365189cdd5f22f9644da1b00e998b7a2f41b1f909e877024af44ae39529b4db90bc9a1b016917236eaddda9ac2723c23213424782b47b0fe07776268704fd58c18b1f9db9b132eb1165c05dd6ea148bb953185d793836bcb9cee025872ae1a17af0bc03921cffdf191bb2f669ff721bafa68e78c22071d19f6fcc3c1f5213979079295cea0d8c70dd29826d7bb3f9fef563d645dc0e6684fafdd05ffae8308c05ff96dd754b48dc748cf9d7b1e73593750452f25e3f3de1ade88b2ab5b9ef8b93376f2ff90779470088f13fa5e39e6d1d355bd68a6e097bf5aaddafa423871d90049b453ab8dfea6636ac6b2eed26055fd8608404faf5b1df6c5f2fb35c2c41096201d333d1dfb1390dc5463010d514c463a8d35780f271a3133adb0162000cd08c6ba918118bd7e56f31f8d60a56459196fecbf064ea593caca26b32ff591b655a30f4ec23d02f4180d864f5afa9b3aef5f240df5abf70472599c07185d34bbba943620bba5c2d6bf16cf5ab5d75b6ae8a8a58e6769a64e4c21c49fc187e5c7edaf0d763cc69e0faba6c5d2882c98f756acc33e6dd6dd681538760bfcbb40e97f97681d2faeacf7e601d8eb12c2ef12fa18440b1722f3b6723a5477cc404a96474be56d23853d2dd60e8125ae92d49ab82557115704d7ad42e3e32ef75c802e622b9df9d42573a3c745aeac360b95f4156ae4b772e1fe1669aa90dae3a3b51f5d3922280bb431769d734fc4e02f033c4d35edb9e408b1de3c4b965259fc7a1c5cfc0008650f4ee10ca1e9dc1d2251b603a44a36c05898a302e02cb4b85aeda4e4c33a8a95a36da7b08a0d2d2f6dc9cf7b019739653376a73a11f58ce907d22a5f36182d9bec4f7f5f7773e38eee392a16d5db2842773c42d6ae97271e00bb1cdb3db41d932050b34295dc2a707b6470cdfaab92f9bd9f772ab8071fb65861fcb6eaddfbf4dedbe9307b04311dc49e899bc326aeafc397b615f0ec18c2e56edb0762478dc10a4cc591a1661b13542eda9061662e83666c554d8b31affa3413b5ed42c4e6ccb9c852d6aa61fc5ae5558b3b6122b2846c3dd26a4d6345e8b1ab92288435e2184eb6b8f5b078cebc5e8f5a807fd3934e9ce491677950c78da3a24659b3172f8336bc173766c72d607ad9048c2f9915b86a6326cdc1c2725c33258e32394b95b709f71f370e966336d6be8f32da32e3041cbee5ff1b912212ea715a9c21ae402cff99c9ed0c15b8698d720717b0fe16ed1418e9db1c092764f07f0d3678611c994f7d8397bde7d359a536cb4de206e420b386d65311f25ad616326b5ec468e16c0688afad71687321b0e278df4002fd976780bd10530718842c614c48bb63eeb3893679c78b1f8d8873fdadfd49ce60c1b6c553e7a4ba3c3ad9dd7bd7202d84a6b3f1d8f4ac849956ef907502488202ad6ccdc170081976f0379e2f07642a155c5a3862d3972ada8d72b171740eabbb1865c03c34bf35e1bb8ec76d9cb498e085d2535f8d6ab79b89a61eef71d16e5bafe7e691c1eca4c7d5c2f60053586fcb504d15a63b66e15ea241bb69ac63ca7607cae68d9163bc79df789afa3600842046cacdeb46e9b817401fe541447396b3b944744bfecc4e6886bc321e644afec45256824731d7706af81ed317d83764f723242aa58e6b003e356c8eec99a5aec08672b42a4cf46685499e8cd764241ddb258219fade62fce7682bea96ad2927e9e99c31a00db54ba760b697ab77d0d6fc2fec9a9923f2b362b0f5347019ce508ddf294e7db32cccebb6f1710346fe3e1402dd839fec9af794c823586286ef7086e8e10ded3e5aa5b9525a0d369efd2326c8d7e972db5919d89a7c37a49b612f8be364c5f5752ad9802edd5cfc0d2a32f53fb3b6691cb3a2d0eb27f1da4a07ca6ab2e382885fa6e601b12037adbe2750567fbf2e1c4df72c4e7584d1a6e04e99ecf465e2d1ca17da7a17eba4ccc10f8609a7a25d1e3965634517c5b21fd8bdfe8ef457237d633268a8b5cc5efcb4256bf0cac69dcdf5df3b36dace3984c7a48678dcd032909b994ac0b3ce41efe369ceadffcd4ec5645d89fe05163045c2bac5dd9e5958c800ee31190d192d32dd9aa1645a6f78f74bbd47f0018461f0e8ae0e5cec65a9d6dbf8a6a41d648d225377e9c4fecc00389fd98000888d6ef81111addf1c4fecc00389fd9800713fb30000ab8144581570288b389fd980006a128db0e27f660001a84a36c01ba2e072032314604e27f66001c4fecc00389fd9800713fb3000e27f66001c4fecc003290b269c6e2d6a5a0dd7a3456a01d24147409ab8ae27e1b9b8f83ba266c61fb4f6cf70ee899b1804b97ac680972f58d1c4fecc00389fd9800826d98405046aefc79c4fecc00389fd980002d1ccb2005010a08008bcf558389fd9800713fb3000e27f66001c4fecc00389fd9800713fb3000e27f66001c4fecc00389fd9800713fb3000e27f66001c4fecc00389fd9800713fb30010053fb6ca1efd2bcc13593844c75a505a95307320402a068e77b535bef876a32f5d9f187808f0a337d93c294721528130abb20c42020c72d0c179e948c7b998fca2fc20dd8b9e47c9234c3f7bda76805f9941704adc457e112dcd1d431e6d7bc882bf20d6d541ec13d83a36706aff77a3fa61e1f84d8b400bd0d16bffbdbb2f7a2213d62da5b29eb7fd30ab173f03bc9aefc4e9ee51f2ec3d9161954cda33d449e3476cbf60f8eb25425323577d03db1f60a67b72c26c14686ffa8c4eb1452425c0ab762631e8ff59464c8f4124cb7e64e259ad312ee33d4d41145fa9c376cba39c2a8a4e2748844ab2c594977519b64ee3edaed41cf0507f739798585f55f6e6370819a293cda7a0380db73ad8392701075aece35d257a5cd3e4e083507b26976cde8c10aeca35a05ddd937b0bad64d8ea15c750c7f0b65900d22059fc3d7acf3696af58a3eacd69ef35dcb149b020ba289a1d903474d3f63099cd71c2d4d91b8d7a6bcccbe849fe87df497524843832b95bf4074b0288c74f30f6e70eb403bf615e7ac74be8eb5a717bee656bef58814a1600172d1bc0e772b5683a0c7693127f9e6962cadc808b9bc191055fed7baa6d9d08d79d941bcfe83a9614c2e789256cb6f33cefe5e4b126f54bc3f607de93b9dd0bb250a490722b9dc29ac8abbd9088a59e4ec91c00a928a5b66f98dcacaa5f0f8f14767ad20636e0125d9999cb4c11b9d5e9c2269feeef09e42d61b01e5e343232e110873c2d99f0f74e96b620eeb8cd445fba5178945d0c1b139d4c86619e678c4c276854a680fc6b6dc0416eb6a8082dd6d500777d69f00c656fce01ddf5a7c03195bf3b2351feb55f0d658bac0b93d8c56c7d99bfb0d690f456a1844d1ac5fdfefb56e831767b22930c6c46bf71aeea2b70ae05421f04e8262e673f84e81187a2b13784b456771a239a54797f9e4aae82eb8ef97be19dc9c471c1407af800671a363634e67c3fc4d98743bd4b39a23eb0684c8f01ae3ff5220dabcd3e9ab805f28ef6e77f4f96e44dbcaf977007326b50dd512e0cae56fd0219df5a81f9e8c9c535402d9426b9bcae9ed96eebf1db74f0d5334b2f32ba78a47b23eedcbb5d85b0167fbabe8421bcb7be2386c6f58345a1de69bc710477b57c97853aa952306d6b467e0692907bb4adec5926507d42dcec891d495f94a6284b2356c2567749bbb16ffcf0e04db7018489b773315b2921e9f36929c8425564c91506f4901ceb196a6bf3f4ed704f5d71b27b62d4456b5ea5188eee1e9110f9b71ea20391cfcc39e0a79e87a374c4ae08cd5551c2ea4a3638760b38571320fc3314b06da4e2590a2b044ee548a971ac75add21d77a9623f751795c6f05632c8ed9468730db1a82b9dcbebb00c2e507d978575f2e2f09ba82cd9f0cb059dc37289ff58623a01510d0478346235a30b3bc4ca172d77a5002fcf03b45fc5e45fea223cccd85cc7ead897c0f43c1ae8e9091ac45474b8216284e6b9b3ef54a87675ecbb71c93a045913b745fd1a42d9aeae225b4a0ec1639b3b33bd73b5cb006e97613415d4691822babebf02075e497fb2ec9ef1575bc1bf801bf2358ab485bf967872f60c8142683f374fc2ba87b0f631061384d38d04ffdd0fe439cc0b24347375cda8764d1b9acf1dab59c87aafecaf9225d1f50b5ce881b6d853af3190db7bb6f0d098db62df100b225afddcda0598bce269087797bf60f915368a7e5ba8cb5293822c1f1d71e910bb0d570bc41dafef789438f51c1c170f3b3e74e27544e85a7179fac35b19bad56d026363ce4c0bc939bbae30fbb695e12826ebb88e52dca500f75bf97bc643827cfdec6f3372186e2f9ee275c79d35cf398b99a5a74b44a2c6fb900e8e1e90af9993a99b362476da3863ce71b60779ea394f82aed5cb1ee5ef48848ec07e51ad97cbc8ea630c54a7245b6d91030c38c1121d81e8c4ff27da55e594c64b9e8ab530d22e91b59d9aca6266cb8e5169b2b6aa1201738939dcf62f299fe52865c648ae3ab6b1bbc41727994afaef2ec97d62d6ff6cac625bb0ed5d2fb7e035d087b0a59b54ed0cb1a925d7531d3093ead0ac08f310cefad40195cadfa03a581446074b0288c10cefad4118823b0f602862da343f8f50319689056bf1157b808e350485c9c6001d1cc8cd6df91912ae825820b77be9fc5ec6c35886cf5f8ed0ef3ba3f226d96d64c56aa7afd8711595c511dd25ec9f58fc04b311a7eda76de530a010ac38ec8dd36eb4393123630bb6cc3398e8d1eb170b1a4ede74d40b2664287fa857a3709f2c7d7a0cab10d84106877508050227e30b461bbea0f4ed091474753bef834d2ccab040f1028dfe2819fa406332ae57a84c8858f749d475df329dbea3e24e658478568affef2d54b9759c9b2478330a3cac17b297d344f41e4c809e3ebe71333c86581c91f5b6ba5106a7078a293d14bd4a00cd12c9614a2fa111c05a0ee2bcdd4dfc64aa7d548d3319330fadf48b11a0f7577f3453fc955695959b370de43e589a70f2f6b4322f42377834420d120063502a483a9d2c3f7107310908d0cc2f21f837bd9f1e6f430bed5806088ff3b28a91efe8ba05d7ae1632bb7696bc173d1253571c0a224eddfe2da40477b2ec0e790d616631cf8022e195c623eebbf70efd1667e51504d4f17966dab8dc342bb74869cf890ad94bf112be23622466de4a38afffe6671d743af3115806ec9c945ba713914f670472a9f9f7ae59d4d1b5cd3a461447f8b88be9688aae1d2ea2fe7b9c044ade0b89fb0456727194efcd73845f4200785a5940af6837996178db65104c3f15e6cddfef144b90dbb1859de10df0dbe1cf9e469143313d15220cc6db0138e8dcaf480d9b86b5b71411b3443f82a3fb014d80e4add1b30a29a1b696f21356debe64d722f410862546f3a0fc9a7efe56944e80217265483e124fb144aa49622a6407b4e7a822f9b3af80dccb2a47dc4123b08087b64d0350e97f2ec61f6ec74cc4210b4c5871c0958b0ef3324fa1b0f447cc33876d627ec611076dbaf266c9b6048fe6b6e8b846e6d7dc920edc4cf186e1cd273b0c5c06bc9185fab81811a41d976e312cf791c06e03c1082010a251065c41b661a56d6f43fdff22bc7bbb018311a1978fae309f8dd4371ad8c196e97e4266dcff6a4b1bb755dbb47cb274cb8de8bc6db247d4d305bcfc42a1c372b7c9991cb8e4f917850ecb9daf7c2fe4565eb6b98a661011516d83ca228df0d102cf30e1e3787e4f29910bedd0d9e2e1fc79fc276e41548a424346ef02ce71bde228f20b37d77c68a683000c893b07df1465e8a8cf93c658f7e2905551d90d3f11c3d985cbd0b830fb146274dffd7a16c0be361d95613c47638dd34cf5567219c6e96f3de97962b8b3c32f5c97d3d6375dd90ee90df407058d2f58d8d53547455f7bda6fae544ee70a5cecd814c151c2753791794ba6f5b8597e9f27b9dc0c1e0a6fc99f20db8370a666f0cdf9cf755b3f2fc9e6473dba6348e4c75fc6715c2f48062b85e900c570bd200f08bfa1e55ed6fcead49e8b76070320c7a732cb7dc8a6b1efbf328953fbbb52340c92a6643b47920e88a066163fbe751c570bd2018ae17a40315c2f48062b85e90099c04d4272346d529315c2f48062b85e900664c60be728082ac169db883ea3b6ad5a8a92b855fccf4e55e05e2730a687b0ff9badc5bf2a80b0a77285541a1299d9132d3afe8413593844ce86bada7e34aec33a47a32c5289175fddb916ec0a5264ee624694f1aadc169e16eecf9432f5b6968f8aa6ecd326a8f14aa9d57304e74da10add175f8ea3d28820c367cab17a513c8f0681cdf6b508a988fb6b861069d77826b27089858d2f58dc82ae2b5c78822d8731f3a62195e117560e40299a65079a4574e0c9ca5c5058dc95c75493a620c98b5c77dd516a7cee2e3bc719d0c38b9152d9365166f935364f00e448a5ab147bb8c263c570bd20101af91cca39d005c0c781573427a0ace584f7cdadb0a3c04516147cc2b32cc570bd2014ab5dfd6a8bbf776ac0ca3c04ca0a1d4304ff5879a66750147dd4e8e580f18c180fe28e936183cdd37b74c8c5cd7cfa08ac2d6220e2298d5fdf71cff5ab8c13f1f872d5bcab52ed8cf54a6a28f2fdc231513d1916116843220005522920b4771cc8b34d6aa4162008751f2589a715c2f48062b85e9009d61142df8ae17a40315c2f48062b85e900c570bd2018ae17a401d9e2645a3b15410de6b8929f6315585ec4629403c80b022a13f0678a15de4a656143a17b7f9f8ebd01e19cf6494a1c68e8ca2c9d5aba00e5a2e2db7b5a1634bd6362c697ac6c6a9aa3a2c4c5bbe566e7610d54f65c8b5da2d043ab545c8b68d38f24ce72b0f5274aba0fe92183c223480987647d464aed1e2f0d9f1eb489abcf757b8c6daf43daee09b65f544d64e11330fe4c9349ca85145530d5fb206923320504c60ec035a1c7246178ae17a402662120e1cdf061b62954796b6b0f0b1f69a1f572f32be63e9ab07d12c4d9720dcc188e230c25beca60b62778b250a26927abe3fee773e30764f1c5e2fec570bd200f2be40fceaa624e02e2b85e900a4bd41bb54a91ca71606b7c41bc8d35176387969fb36f061bc9da48b222a749ae651649dc34a8bd2d52662bb15c2f48054d50e1969e6cf4257444ff06f279813401cdb9853ab9ce06951b38cdd3a4e7743cc9ae2b85e900a290e12a93c245e1327d3195f1e2b85e900c570bd2013df1ce6528df08500b9a208ec5749c90dcaea172c24dd99e3f74bb6ba69c77836b5ee4f4135ed45e29ce86cbce77b5bd7a7afba8144d4c204a584c88d1d1988c8a698d04ee4d3431b6eb2672347d64d885b4dac570bd2012f1c8e35662194c994b28f6ad897499eadf8ae17a40315c2f48062b85e900c570bd2018ae17a40315c2f48062b85e900c570bd2018ae17a40315c2f48062b85e900c570bd20123eb74b7315c2f48062b85e900c570bd2013576f16a26744c22fd89c0b793b7e2083cb71ea75c2b15c2f48062b85e900c570bd2018ae17a40315c2f48062b85e900c570bd2018ae17a4019fe149863670c1125200c6b7810d0a4343b15c2f48062b85e900a9bd38c6b54e064f0e9ea94698c69bb2db2a4e2271791b46150c2885e91c3ceba3ec609d6afcefd10c5f7afa6e17de06cccfc6821c570bd2018ae17a40315c2f4804c8f6e9d7a401a11ed53497ff8669a36dd645821879284152e87b8ae17a40315c2f48055c298385af24737ad340a46a42e103ea8162b85e900ad198f39510dc5d739bc1b1cbeb7159b7097e232628e364128dba748680294c423bfc281a5954f4364128dbac3089030d07c73d19c570bd20152bd1c49ee36123d862b85e900c570bd20133764a15f15c2f4805b6ce316fc570bd2018ae17a4025c99bc5662b85e900a59201a475da65e96a60c2461462b85e900c570bd2014a47e494a7527a506567209314aaadab001419f7e81e86f564a2e2b85e900954a107a9396f1b68e20428ebec45dff9b57a36d36a64018d6f01cf0c9880908021412b34b9942967565287e72b82cf9ce82a32088d41834f90c36b6c3e51d3ecaf4a63dd51ac570bd20159b947936802be6e95608bfd38ac70152238ae17a402acdf38d262b85e900abab3fc4f8ae17a40315c2f480558b718f3a7ba45c498ae17a402b54f9fe6db97e138cada34ceab8ae17a40315c2f48062b85e900a97efca5553c088a2b15c2f48062b85e900b1ed19b256506452fb15c2f48055062826dafd27f5ed60e2eb262a6320d6462b85e900a4f1bf7854b28d56cf15c2f48053c460751af6dffb675030fc836c13bda5754ad2025aaa1e6621954693f53e81dcc784ce9b8a65fa786ad4375607e47d6774721e1527efb519a86810f5b62ad61aba9795e49c3d389cf6b7ffbe278b8ae17a40099981446c301b2df1ae44b36996e6e426ab15c2f4805c8ac38b87fc7a2c9642008504a7e5dc7c749b62fef0b4087e2c9702d4ea36b82a0f26d738ffa9dc570bd200509b664c5fb3821ed56436a0e18f817fe398ae17a40315c2f48062b85e900b6e2cd3f98ae17a40315c2f48062b85e900acc8024a78ae17a4029fa705c5d3695155fab4e5f4638ae17a4027702591b1426d99318c34068184ccc0a236981a2fa654024f5d19afcaed3948bd799eb15c2f480593cd45f6a20245541643370cd2a17ced594d2cb09779f2c23bfb0af2d667315c2f48062b85e900c570bd2018ae17a40315c2f48062b85e900c570bd2018ae17a402d1136ea762b85e900c570bd2018ae17a402e4fd4ddfd764094beb15496d755cc4009de97f58ce5c81e7d5e49671b15c98ae17a400b812f58ed26ed0487c570bd2013c6006382519cc64fd461c925eb8c0c257b2690f2e4315c2f4801898c5184c570bd2018ae17a40315c2f48062b85e900a1709d7ff707b47d3315c2f48017025eb1d31318a3098ae17a40315c2f48058113dec8c570bd2018ae17a40315c2f48062b85e900c570bd2018ae17a40315c2f48058e08bf1e99b77100962b9c72d4dce7707062b85e900c570bd2015a795d3db15c2f48055f952ac7c570bd201623e4f6af15c2f48062b85e900c570bd2018ae17a40315c2f4801b9cee0e0b62ea928b8ae17a40315c2f48055023ae774256a8e8f8ae17a400eff43d3d5d4954fc6c570bd20077fa1e9e9095aa3a3e2b85e900c570bd2018ae17a40315c2f48062b85e900c570bd2018ae17a40315c2f4802289cccfc522b26d568eae3d6f186f4b48b3a59ba2d28b807462ca99c89f7d933f197d3c251eb73c570bd2011f642650cb6b413a89d88e7bff2f3e5b3427a1fdc1e4b371875095a46f0d02b48de1a059b8c3a847bb338b310155c0af0ed9ae7c016b1f2c3420b8c4f184385aed60f79dd6d80a6944eac1a1a15e2827a0f13d0472f791a07d5d03e40d63081a05ec8e22d08d2492981122af6241088d6ab01c58ce4106d92a830095e035d010c146a082b93ea5e04d7013ac6837b28b50ce47bab2722fb45f40b263e466cc74a400d98e94802e68a81c96e0b4d91d05dd0077b15c2f4804d196a95431cf7f27e483afbe3045e7715518e7bf93f3663a52006cc74a400d98e94801b31d29003663a52006cc74a40035d03f9c05060414609d17e05a0fca0b318181900de1b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a40102a14748a05428e9140a86a5fa8150ed4d315c2f4801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d2900555e1bdbcaabcadb25557648dcaaaef06f360a0de87ac63119b258c9f52c5318c466c963188cd92c6314a9858c629530b0506f43d60a125b12c1436808982855488b0503fd2c6db20ec06db648f875b6cbcb36b6d9406386db19cb9ae3d876d3dc7b0eda7b8f61db4f6db20ec06e3d8b28b9c7f671a1b8f62ca2e8446475b508649dd1a10c93ba33ede1ec2f7dbc3d85efb790460610c93ba3421939b6a7dbd502f2fb798db51f6eed0c4c21939b6a90aa30b9b3492fec6668c9ef9acd1927a2590a9b4d0d215369a1a68c93d12c85503b6090aad5f0521521f34a68c9ef9acd193df35a713b5a4f4e276b49e9c506396d38a2542fa71320c3f4e2a220eb15c2f48062b85e900c570bd2018ae17a40315c2f48062b85e900c570bd2018ae17a40315c2f48062b85e900c570bd2018ae17a40315c2f48062b85e900c570bd2018ae17a40315c2f48062b85e900c570bd2018ae17a40315c2f48062b85e900c570bd2018ae17a40102a1da9a20543b53440a876a6881514f83502a48a1620546c6e640a8394489f20d4b513e40e56827c8afae94f90fd5c2ad8c8756d5ae2bfd1ab5c57fa34f906a5a89f21160b15ae30fb82b5c61f70555de0de6ad7187dc1557a960127c83d5804f908b0589f21160b13e422c1627c85e0304f9cdb7d46cc74a400d98e94801b31d29003663a52009208088012410110024820220049040440092080880124101100248202200490404400920808801241011002482022004904044006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d29003663a52006cc74a400d98e94801b31d290003bbdae4a09f4f1ff818e45c6b03bbda9af083dad402120f1fbb429a06f3805eb8a4160d8cb54fe1bb891fd838ae2e87873d428360ec931f3a1e2f3aaac3d97103307d9d58c1100154f6e209d835203437eea681dded72503bbdae4a0777b5c9413e9e3ff084dfb9b91135b659a23049794c473ab119890d6cfe910e8f142c1abd59eb0499b6b0809d6454f412b2ae95225fca86dc510857278a6b8632215ff68d782ad6f85245a4b63898b92e535517b84e4ae312699044649310468bf6ccc0019b5d82b2348d23ed46b5bbd7c8de070d711c9799eec3adb48418790c22c7916cfd75b2744d03f458535f0f8c763e88a277735f2444ada4554b9b53262db5bb0efcc097e6bb004fa78ffc0c722e35813e9e3ff031c8b8d60639171ac0eef6a6bc1dded4d783bbda9af08b65350e152880f2c22d94d43845b29a870a9440796152880f2c31c8b688063916d100eef69d8218e45b4403bbda7608777b4ec1116ca60e22556885284d2a4cdb08b653071116ca60e227d3c48884aad10a509a5499b612ab442942695266d85224c5470a94402fa15c7cf6cc2cce3cf4c4fa789110a4498a8e17066d87e2a5100be84fa789110a4498a8e15c7cf6cc2a5100be8599c79e98ae3e7b6617066d87e2f4b792ac61142e8b8c722d5831983a9be02f4b792ac688be32e0d6123ec81b6196e683801cbe807280d4060e9fc207998ab2e5e18ae17a40315c2f4805a7476b4b16671e7a62e0cdb0fc5e96f2558c2285d1718450ba2e31c8b560c63916ac18cc1d4df01983a9be03445f19706b091f640db0cb7341a22f8cb835848fb206d865b9a0eef698e51c00e5f403cfc445447ef301148e501a80c1c00e5f403a7f081e4777b4c728e501a80c1d3f840f23bbda639479f888a88f3f111511fbcc04523f79808a4a4498840143989814273474e764bebad98c83ed7981111cfe3da24b738b1646f1352c883ed7981111cfe3da2b8cd5f1a54a20056097d75b31925b9c58b23789a9645224c4200a1cc4c0a159cd3ae92a51002b05224c4200a1cc4c0a15a5017472a51002b041f6bcc0888e7f1ed125b9c58b23789a9644e68e9cec97d75b31939a3a73b2be9828025892c9eb8b2b1e15115ca8454c2bf3e527258ab7b674ae95541296a6885242da6180605c7ec12a0b79488ec9740de5702ede09e1a5f012415cc8724cbb1602151cf2c65fcbda5abb01934b7d6405997914f6e32e92253ae5e66125c0c6e2080f98e4762ac393aff710735d0b360f7e3fc249ca6ec0f23d7cdbe1a7b20848490d0bd193215e29cbd42d09dd04b191cf75180408b1636d9c1510597bd0c30b1c6151597d4eda762fb6fdb986cde3b47ad9f6b9815f819cc17be8a4729d7d34f1aad22e2d0efa41757d9b4840f02b5a72269d098ae17a40315c2f480542f09e28c570bd2018ae17a40315c2f48062b85e900c570bd2014e978707315c2f48062b85e900009f4fa12027d3d5d40777b6f0813e9e64d031c8bd72013e9f424027d3e84804fa7d09013e9eaea027d3d5d404fa7aba80eef6de101ddedbc203bbdb78409f4f326813e9e64d027d3cc9a063917ae40c722f5c818e45eb9,0x0,0x3133114f6bd858637ed8fb1cc9a06a8a21a648f2c7091dd0c16a2a59344484fe2c50212a032a28451ed0160fef356883a5adb2e0d3e382d7d614da31f42cb7ef7cb50e549f17bbab47c08cf05dd86a3a7675c46ef65d5b93d3b75182fa79d30840016ed3cf981b9f6bfc26e2790495b745c2886d7b50fad9cdbc3ac66e0d143d9a2ac672663491f517fc0c7965f9a123e57d0fca5b5eedd2ef962a5cb805853533895ff4ce4557a713ea1443250cc50b6748bd4181539249c5d52d925bed619491995ded09fc58a04228f6809074b5b653ae2377b0ea305f4f334558ce4affa6722,0x3de453400b9acf9c003de453400b9acf9c003de4534007bc8a6800b9acf9c007bc8a6800f7914cf0838530e6077ea614a02a8cf93b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b1f06f55da1bdad8c498cbad8428ac5f2a7d86a9c920a7f2b230bf739053702739053701702dd6e2a6bd3c908367f583d44645522f38639b75f9d6038f96c55d52458565b6322eb65aa975f1a5a6b919e659b1e4a4b5519f27705519f276f5368b430352eceb89c51799196450bfe49c8500637a2d500637a2c4ed0c20284d9b4c6254b306121d4ab4987b64a38cfd4d45dec1fa645a0dda7345a0dda724562f953e44a94c5a3442d83b3a43ef9f60743ef9f60642ba29c03427c456cf40cb07263408d22d2f3f95918603e9e003903e22379283d688a98c3caedd9f03c3314f883bf530a553b3b83ab83afd9f5843abfbb0503a81d6b1c39c829b80390e7cbe53816eb715379b22cad375d3e77936a3917de3665ad2aa3665ad2a93627c8d7535ac0030d3530378a534f2533723438a63d633fac1ea233bcdd96e337ef943a334114f0631cdbafce318fd6a9a3151f25663098455ca301c7cb622f62cfbc72ea922c2b2ea922c2a2e2d5a1c22def75c8f2d73ad2272d35c8cf32cba0028c2cba0028b2c7c1bd572c00532ef2b46a63542b46a63532b08c1e202b08c1e1f2acadd8ec2a113095029199f47f289dd6a18285ff24e428220dfb027e429a7c27a64554926aeb40782670cfb452632eb6112632eb61025793e67525793e674253b5a14124bf916d92481ad1a52405e473d23c800209238a1bcd522d06ed392254a62d12216c1d9d219af9335215d14e02211f308ce211f308cd20e14c39a20e14c39920a367e6620a367e6520279f3fe20279f3fd1fabd69961f6df24621f300df2e1f300df2d1ef2299fa1eb4454c61e7660f921e387ca5e1dfa9852b1dfa9852a1dbcb3ff61d7ecfac31d7ecfac21d40eb58f1d030705a1cc522b271cc522b261c873e5f31c873e5f21c495a0bf1c495a0be1c0b75b8b1bcd916571b8fad1231b51c8bef1b13e46bb1b13e46ba1ad6001871a981bc531a981bc521a5a3771f1a1c531eb1a1c531ea19de6ecb719a08a7831962a624f1924c1d1b18e6dd7e818e6dd7e718a8f92b3186b14d80186b14d7f182d3084c182d3084b17ef4c31817ef4c31717b167de417b167de31773838b01773838af17359f37c17359f37b16f7bae4816f7bae4716b9d691416b9d6913167bf23e0167bf23df163e0deac163e0deab16002997816002997715c245444158460f10158460f0f15467c9dc15467c9db1508984a814cab3f7414cab3f73148ccfa40148ccfa3f144eeb50c141106fd813d322aa413953e57113953e57013575a03c131975b09131975b0812db915d512db915d4129dad0a1129dad0a0125fc8b6d125fc8b6c1221e46391221e463811e40010511e40010411a61bbd111a61bbd011683769d11683769c112a53169112a5316810ec6ec3510ec6ec3410ae8a70110ae8a7001070a61cd1070a61cc1032c1c991032c1c980ff4dd7650ff4dd7640fb6f92310fb6f92300f7914cfd0f7914cfc0f3b307c90efd4c2950ebf67d620ebf67d610e818382e0e818382d0e439f2fa0e439f2f90e05badc60e05badc50dc7d68920dc7d68910d89f235e0d89f235d0d4c0de2a0d4c0de290d0e298f60d0e298f50cd0453c20cd0453c10c9260e8e0c9260e8d0c547c95a0c547c9590c16984260c16984250bd8b3ef20bd8b3ef10b9acf9be0b9acf9bd0b5ceb48a0b5ceb4890b1f06f560b1f06f550ae122a220ae122a210aa33e4ee0aa33e4ed0a6559fba0a6559fb90a2775a8609e99155209abad01f09abad01e096dc8aeb096dc8aea092fe45b7092fe45b608f20008308f20008208b41bb4f08b41bb4e08763761b08763761a0838530e70838530e607fa6ebb307fa6ebb207bc8a67f07bc8a67e077ea614b077ea614a0740c1c170740c1c160702dd6e30702dd6e206c4f91af06c4f91ae06bd33c81068714c7b068714c7a064930747064930746060b4c213060b4c21205cd67cdf05cd67cde058f837ab058f837aa05519f27705519f2760513bad4304d5d680f0497f22db045a0dda8045a0dda7041c29874041c2987303de4534003de4533f03a060e0c03a060e0b03627c8d803627c8d70324983a40324983a302e6b3e7002e6b3e6f02a8cf93c02a8cf93b026aeb408026aeb407022d06ed4022d06ed301ef229a001ef2299f01b13e46c01b13e46b017359f38017359f37013575a04013575a0300f7914d000f7914cf00b9acf9c00b9acf9b007bc8a68007bc8a67003de4534003de4533,0xbcc59abb8bcc59abb780b705d9d405e41c371353521a3112e3a7fd01d72d6e701bcc3c2301bcc3c2201b6e18fc014ef23ce01079073100cb2a03600c345ba20099beedc00734f32600734f3250057dad100041e41cc002bed6880015f6b44000afb5a200057dad1,0x222d7c10022a84ff0044430db0014a851f0016b8202002944cd60015ece400017c01af002bcdc9400123d92f001a1986f00246f996003220be800330dbd400641357d00134f44d0017979a60026924fd0017d5472001a210ab002f9b7740013af77e0019232b000275318000146ab340016d39240028c91e20011a2697001af4b4200233a37100128358f00167678a0024fc1600010c17a0001a9f018002178582⟩
def nVq (i : Nat) : Bounds :=
  let j := if i < 9920 then i else 0
  let t := n4H
  let k := if i<39 then 0 else if i<518 then 1 else if i<1175 then 2 else if i<9920 then 3 else 0
  let v := t.anp j 3
  let u := t.anp j 4
  let w := t.anp j 5
  let g := t.aDU j 3 v (t.G v)
  let z := t.a9j j 1175 1188 v g
  let tick := t.tick j
  ⟨t.left i, t.right i, k, t.G (t.anp j 0), t.H (t.anp j 1), t.J (t.anp j 2),
   g, t.aDU j 4 u (t.H u), t.aDU j 5 w (t.J w), z,
   Nat.sub (ahk.a9f.rad 20860800000000 z) (Nat.mul tick z),
   tick, t.fee j 7, ahk.a9f.rad 20884543837888 z⟩
def nVv : Nat → Nat := (pick 11 0x320780c84303213c2a84f03216c4005b1140380700e01c2444c091180244640d2190244500a91402d82884d09a134070d91ce364778d91ee3fc7b8d92f442c849490e01b03606c0560c0158340800d01584c118130298580a61301582901c85518215498855352844d4855492b1524b25712c95248553b28d4ecabd63aaf4ecb817d2e06264d09a1342684d03186b0c61d8318aa0fc1f83188811c2204b09e12c220318a71ae29c718fd1c629c9411d23a4508390720e29c3186301cbf18aafc660bf19e366678bf1a336468cdf1cb37c68cbf1c5bb2716ec1e23b0716f41f83d081f0ba07bd0716bf1ecbee7b3015ecc183fc7f8ff1e54947952b2674ac794f29a5330661041c8390661092234248b91ea2e424660cc1982e0590b21582b0530a09412824a88f91f22c6308b11622c628bf17e2e6598b316629c568a714326c4d89b13622c6b8d19a332a654c417c2f85f0e31b23646f0ea9bc3645f0e91e03a47c4fe1f13a48c952232516bd945a303a45f08b11601c014050050240141082d042014190360641943706506401405012014064050b403c078050da17c2f8680c618c2f8050050420b4108320420d82183604213c2a84f0b61942d84f0423b4900ed1ea1b83706e114200400911302444006e0420151d203406ba50197a39a5e8bd2405d28f8a4a21292524a4ae944288574a354668851081602c0380280500a01402a5f4d897ca494924a5b4929230f01e03c045442104208410720e41c8390ba0e41c84a0e81282402504a0941282500a0150ab1542ad4909a6a4f29a909acc580b0159b25566acd09b1f6a4c7d8fa584b09618fb1f63ea495129252096109af13606c17e1b050cc25431b063e9612c2e91b83706e0dc2cc938b327b03c0780f005014014090190240140280500a70cf61c33f470d31b0f4c670cc3131262b6579ad92624c57f30c5fcb914a294528c659a31967cc9d93b195284c5992a654c1c83933c4b0960390af5082bc588e01622bc390682341a1019cd39a1a02511a0941ec1382704e09c1382700a01402b8753aa6dada9b4b8d992e25a47480d019984b0658cb19639ac84e6b5239ad5dc3b5539ae2538a713c4e1cf11e239a659a53486902604c091114228450650dc194400780f01943282105a084190360640842184f0861542d8550860841081f2708849c147270551109522705811095e00a0280280500a5acbb16b4424e09c1380240640901e2700700801000a084168210640841b04306c0842785509e16c3285b09e084c19913061b83c06e0dc22840080122260488800dc0840280576eef1dbb7e6fcc25ca309612da1bab68700e35c0368612d75ce35d74eed1d3b5d77cf21df3f2822fc9df35d612f49eebd27cef49fec097faf4958b73562df9c5b7e562ac596a9d53ad89d736253af19e83c67b6fededbc653aa754e9a657c699589a6592b5d649a658ae6162ba55c4b89629a6778f95de3b25e2bc578afc612bf18ab2562abf1789a63ca5e8bd13c274dbdacb592746c1a91b0474394728e51cae49c3b87660dc59832e4e2788f11de424778ee1dc1ca394728053405e0bc1c22f05e0d09782f0708d09a13da7b4f69a12f0710e21c421a4348690d43a5c8b91f94e07e0b890c218610b11622c4588d01792f2584a51842945280680d01a034bc948290520150280500bc1982f07e28c1f02e0500340699f5d26751a99d5d2ba57499d3546e0d51c039e700d519d480939202e944288510a5f5d29751c90f21c4388710e2564048086a0d415c310570ae148188311060340680d01a12c08811008024020040300740c0200580800c004008010021d93d8764fb1d940a839029d94548710e2384888e10e1d94a298d28a6f4fe9bd28a89530a2554ab7552a25289d94d89ed362864d8a51532944d8bad78aeb5f8c257e2eb4d8c5592b15566cc959ab3598b65662c0678b01602b34d876587b1c61ecad87b37684cdd87b4e6c0d39b5b786d6d3987add5ceb757b3045ecb7561acf586e01c6b80586b0d61af35fcbcd93af3668cf99a2f3694d75a53686eada1a52f3618c65862e4690b917235b6ccd6db9b7e6e6d6d722e4586764020040088ed0ea1d514874fc9df3be77d322644c877cd21a4348691882534a6ae129b10570ae129a3b444889111a4348690d21a45589d53aaac4eace188b114eac213aa75670c4588a754ea790cc99945e79cf39993c8664cca2f3ce79ccc999332665ffa39472809011794045e4bca4648c918bc9c52f25e4bca724e49c8f81742e85d0b41742d05a09712e25c4b896a1734e69d249a72b8600ae15c42269cd398f33663cc795c2b869cae18031e600ae214428850cd9a733666cae15c25a4b5cbadf5beb7d6fa9150aa1542ba66b0d618429552aa5542a6d5ea9b536a914da9b50ba00400800e11c2384708e120742281d1120745a8f116a0749295524a664ea99924a073e07ecf828a342684d09a132664cc998530a614c298530aeadc238454ea9d43a9550ea1d27a6049e9b53e26d49e93cf5a413d6728eb9ca3945b0c296c2486f892124248490bc16e2dc588b1156294528a51782dc5b8b114a294528a513224c4988d9112224449f91b2364448290520a4148290520a410b912b25656c9595b288510959502b85404e8a613a2744e8750fa1d44387511a2544687506a1081a84e0a81381a83506a4849e92125c4848b92122e45c9e94427a540ae15027a45c8090f20245c5d8bb176294590a51380540a81502a0540a8bd18a2f4678bd1661fc3f87f0b41902d06d0ee1b42d05a1ac3886b14a1502a0540901122244f89712e2244485a188338620d518837c598b31662344a88d13a2984e88d11a3ac798eb17a3145e8bd1f633c6790527e414678bd11a1680a9df3a2744e29c53766b4d69ad2fa5c8b91652b2564ac95932e624c49a4362690c4a143fa7f4f21c738e71cc49592f65bcb79632c655ca594b296650c3987344534a694d2965009993322a4288510a2844d49a92923c4788f10a2144289391c23844c899061f83f07e0fe1ec3d8770e61cc398730ec2de3b07a0b516a2d46c0d11a22fc638bf17e2d45a9562644c8939272664708e11c2c655cab94b280500a011c1ac3886b0ec1e83b06b12622644c830fc1f83f06b0d616a2d40a8155ff36d7faff5febfd652ca5946bd471af458a39161af35f265652ca51ca394728e51ca3a192574ae95d2ba574ae95cd7aaa554aa94e29c3e47fcf91f236a7fcda9ff36a6d4da9b54ea9d13a2754e89d13a1e751e79d2ba574ae798f31b435eb294728e51ca39472394728e5383864e0e192da594b28e5c353f70c8e58f23947296d34a5b4d2c79342594728e5472574ae95d2ba57440881102571b636d1022044036c6da5744088110220440881100b8170858fb9f71702e05c0b8170bb1332665d89990c227430860f49f43d2801062003d27a59c2ae55ca712da5b4b6bdd4e29c49292524a494927a534a3f47e8d11a27844c89913283522a0d1a23f4688d11326b4f49ad42a9350a9ad26a5e49a34c570ae15c2b8570ae7164648cae82329e174277232791011e36a2ba1741e3232a0d48a834a6d452925263cba1740e419632c658cb196e19c3386404809a8aea5d0809c331e63cc78801002004018f2e85d0c7950aa0540ba0e61cc2323c8790f21e43c8658ad15a520b2948366520a41bd290520b29b32ca758e49c92ca520de9c937a79ceb1d637a7c8f39e73e46f8df1be37a520d99bd366724d99d633666ccd9a736a69cd39b534e69ccd98f33663cc799b31e63cc02202fe880fb9f72fe5fcbf948398520a419a290730a41482902dccd0b711e2484788f11e8b0c017f31e600c017f2ce59cb393726e4dc9b93711e668b396726e4dc3e8870fa1f0248a309228c518a30921242f05e0bc0e01c03806e0e0220380a01582803806e0dc1b83734e6d4d39be34e728cf19e33c738df9bf36e6a4d49a933c728df1be3946a4d49a93b0738e71bf36e6dcdb9a933c640c11822ea5d4c81823045d4cf190320608620c4188310758df1be354670ce19c3ec798f30de22c3786d0da1b4369752d45a8af95f2d457caf95f2ea5a8b515f2a654ca99532a6518a315328c518a307328c1cc5d8790ee1cc398731e41c4388920e22c02384708c19c24849148090120240481a42e0591061782f0591642945284910c12424849048090120240480540246174ce99ac358648a1542a85708c2d85b0b52aa554aa85756f39d5c2075708201c0375700dec3d887cf61ec3d8756a16723b3766eedd9c7f8c3185d9c7f87f0fdd8bb3762ec5d8c6676ced99430e61cc3a333b676cca18730e61cc39872855ead0d7aa1d43a9890ea1d43ad0d562ac554a0540a8143aaa9562aa5a6b4d69aaa514ae94528a574a294528a43a7ad311eb4ca7ad242654907ad29a744a6a053a2744a67ad40a8a5029953a2654caae94e29c538a714e29c4ca7acf59eb58cb7d632f958cc4997b1258cd15b1b4558cded632c658cb7d7cadf624cbd892df68ad8da2b7b72adeda2adf58ca315728c514a29462ae518a29d19f93f2708fc9c23847092aa494928f116a2d45a95524a494788b516a2d45a708e116c30a5b0c296c45687d0f96c4568ed15a2b43e87d0f96c4769211da533a2744e8a534909211d9df3be77ce896c3f67c0f82073e088908a113e08b4f81f03f681cfd9f03e07c0ef9df444845089df3f681cfda22422844fd9df3be5b0b616c3e07ecf82073e077ce89d13a2714dd9bb35a688d11a23445f4b91722ca594ac94d29a534be9722e4594ac9592b2534a69a432e65cc498945e6c4d8989422790f218938e624c4989506a4541a4b4d292d25ab0590ac170afb5c2ac12598929a88916a2247888924a55492889332754cc8bd0a214428850d219732e71cd89b132e850fe9fd3fa790f21e432e65d41a694d292d25a2f4968bd17a91560a45642e1590a4517a834d29a548ab05229a57dac8590b857dae15909a51799729a5ecb796f2c658cab94b29652cca18730e534a11422845089a9292524788a91522a5088f11e26a4a49491e22a454a013326649c939152144288510a1fc3f87b0fe1ec3d87b11320c4188e0ee1dc3b8730f61cc3b8730e61cc398730e634264cc98ec1d83f07a0f41d8614bc1781c455c710e21c4588ab1562dc3586b0d629633c6794018a314628c518a5bcb196318e31c6c0d11a231cb78c718e360688d118e31cb19572ae52ca01402802fc5a8b517e2d45a8b516a2d45a8b516a2d59c3d6670b796f3d6658cb16f3936c6d8dc9b636c6d8d6f491923245fc3f8610c2184308680d2da033572ecd59ab085bcb356d2cd5cab357a3015e8b3586b1a61aca19ab2861ab3566ada59ab957a2e559ac0586b01634ca18d30159ab3566b5e6d2d79bb35e702e39c0b5e73ad01a038171ce05a0340696d79a5b6971cda5a5b76702dd9c0b8e702dd9a5b407f0f39e737d6fab616c2d85b0f621abd86fb019beb7d5b0da5bb3696bcd2da5b4b6d2dd9b4b5e696d2da5b4b5b0b6166ab452aa5553a95568b055a29550e999332ae4b696d2da5b5828d91b20d41a83506ab059aac0ec20d3b0760ec1d84a0941282e54a0a216d2884a0c3580b015e8a21442884a0c6986b0d4a0c05282505e8b9572ada510a21442504a076194303606bd57aae65b8b716e335650ca1a031a634c696e2ce584b090e9da3b47695421d43ab39612c243a768ed34066acd59432861cc0d81b035509c93927243a8750ea1d5eab99732dc584b09612f55ccb996e2ce59cb396121d3b4760ec21844e8611b21848293d20a18418728e51be3ae6f8df1be3d27d4f49eb3d67acf49d839c738df9b736e6dcdb9b74c09b53027c4c06e8dd1ba374740e21c43a0710e21c43746e8d61ac3586b0d61ac3e87d4fa2002604c0981302604c107a0640c7e4fca1f38a714e2a063f27e4ef9d13a2744e2a0f3dc7b9031f93f27b9079bb376744e29c53766ecdd9dd3dc774e81d035a688d11a23ba6ecdd9ee3ba774dd9a238861cc39942f65ecbd9da3566aced1ab3566acbd97b2f64c0921322484fc921262384708e11b22644c8311320c4188313324e49c9992724e49c8e0bd17a2cc530a614c2985311120a414831051f82744e89d1e83f07a0951e82544a8951f63cc798eb1be37c6f88d1aa2347608710e21c4388710e6ecd69ad344688e29ad35a688ca18730e688ca19430e61c5409f13e25ca789712e2a04f89f29e53ca789f12e25c710ec1c438871090112224448d60fa1f43a8d60ea1d43a9872f65ecbd87f0fe1fc4b8901202243f87f0fe1fc3a8750ea1d43a875658be57cb075f2be5c8af95f2ac152aa5564b8d592a554aa1549a85564a1565abf57ea156c2cb596afd6c2bf57ea1542b4f722d3d4e29c63ac898ea9c69ec899131d5dabb576a9c5ee94d29ac4588b1129a5e5189796328c51897929a534a6e19c338670ce19a8b516a2d45a8b1e63cc798f31e63cc797faff5fec8191b205fea3d9028f63ca7d4f28e51ca3904af0412bed04b2f5e0bc10499761065cc731431c638c720964682597af05e0824cbafb32ec218a30832e65cc718d31b0cda4b4967acf59eb33666ccd7eb265faccd933265fabf571af25c6c2d8d30b5c6bf58c2fd616c6185afd5c6b8d3d2cb4f4afd3d2d8568ad13d2e55b4b6966ac1582b053d2f25c6b8d3d2f24f49e97eaf45e8c3580b015e89e93d27a8770ee1db616c2f7dd6bad6c2f7dd6bad65eded97b2f65ed8597b2f5deac1582b0756eadd5af058cb19632b0560c2d8c30b64cc2d53a9552aa54f3a783ceac0f39e73ce79d782e15c2b84c718e31cb617dad85e0bed782d831c638c718e31a9c1c327070c9c17fa704e09c1a9b566a6d85b2b616a69c1beb8a6fadc970ae15c2b216b2c857aac1582b05609c0f0aff3c24b0961af5946bc9608f43423cd419232423c47a7070c9c0ae9e12ba574f99792f2bfd1ca392f25744788f710de5bcb4f69ede5a7b4f69ee216f2de6b0d61ac2de5bcdc9b2b656e4df5b93655e0b596b33a674ce96b2d65ace19ab354594b28eeb513b676db72bb576775089dd3ba76d385894e0c00f09e13c2e21c338660084508a103c276ced88f5a6d45692ca594d4489912224a7d8f29e640c8d9029e224c794728e5d0704e09c151c95d2b9cc334668cd19a224809472024ae80889a572244497db085f6c51652ca594449752ea5d4ba0e61cc3986691019a334880cd19a33444889324662c919db2468ed69a3b24648cc59233b68eced92324648afd5facb564ac95932f448891571672ce59cb3967676b216435a590d1d642c8590b59ad2d66caafd5fabf57ecc5582b057aaf55eab0560ac9582a52ce59cb39672ce59c8908f11ea8525a4b44c8991fa3446889926a3f47e8991a22644c8991fa6b47e9791fa934f49e91fa6b4f49ad26a5e49a9351fa264f4a153d2a54f49ad26a4d49a9b53026044e8610c218430a95592a55269b536a6d50a981302274308610c2184308613e2874f8a553e2b454ea9d3e28752ea1d5b2a8550a1d3e26d4c098127a414829053e24f49e9051b23646c8d91b2c1582b0566ac152eaa14ba9752ead94bab6550aa14ba974f8a553e2b454ea9d3e28749e93d20a3646c8d91b23646c86112278448a0d121a92604c09824346e8dd0da0d41a834981a933c678670c4188310698b2164554aa9551642c8590bb0d41a83106219e15c2b85714a0fc1f85209612c1f83f1323144b8bd1662cc4b8cf18a3145e8b31662cc4b83f07e9f93726e4c4989372624c49893f2624c49f93726e4c4989282434868dd14a2945281106a04436811022044088112822945294114a044528110224346e8dd0da0d41a835021772ee5dc6f8640c81903b86d0da1dc3686d0da1903206407e0fd509e43c85e4bca0a414828bcaa542e85d49a1742e85cbca264148291a21742e829529e93d2830f49e93d27a4bca274308610620c46c8310620c4007d0fa1e93ae75ceb9d74007d0fa1d73ae75ceba003e87d0d49a93526a4d49a92f2a4526a4d49a9352f26b4bc9352f27a4bc9ad3d26b4bc9351a23f4688985c0b81701cc4e0731380a81502a0500a142a8550a40c818ae1602b8571f53d67acec1552aa5545703305e0bc530a614c0bc4e89512a2744a89512a0bc17828050c798f31e404809742e85d0809742e85d0ba08c919232464722e81c8ba0e61cc1c8668cd19a2327bc8c9191c83909da202726689c8cb1d432c6593b2604c0981302604c06596726e4dcb3ad52ce4dcb39672ce4dc9b93726e4dc658cb1e44dc790710e23349b8cc0e24dc33867210124248490926e4708e11780340680d10620c4182611a0981300d01a1e88187a2061e84688710e1e84387d0fa1d43e8750ea1d4518a314611c3a84708c0902f0240bc1782f0240480900680d01a0340680d00910265c408390698bb9a62ec55b6bf66db116514456dac562521e43cab50f41e7f6fed0f4f89b1362424728e51c90f21e84f0c213c4284f15a07c0f81f01e0d40786f12a1bc0780f1963a46591b27e46c6596530e594d19c13465946580e87a12c2e84b10212c548b515212bf06ccd99b9b7e6e6d99b34638e518e3d4828f518e352d95b2e2dcc38b5b2b656ca0b66482d9e20b690d6da420b44ae1512a7934a694d29a500200400801002004008010020040080100200400801002006df4f19e32ba573f9916fe5fcc9493b252284a78a1141fccb09832c1d2bc674ae95d93bc764f41edbd0764e95d2a804a8951d62545e2ee978a54494718e329a572a68e31c600200400801002004008010020040080100200400801002e0dc838373ee0dd53b7754e0de0bcb782faa00bea782e0e0a42a8290ea26c3a82917a36c5e8fb2423ec5e828e0deac277ab079eac09823025eabdd7cef75f93fd7e4f75eabb477ced1e43d2790ed1ce3a7738e61d2b98730e61cc3830020060bbb1762e29c533b6caced9dbcf7def3e16c0e81cf3d9dbd87daf62023d8786c518a31472aebdcac0d6acd59ab314628f25ab3566dcd5991339644c8969aed5a6c1991b065a6b4d2aa824aaaed4fa9f4aace983b075deb516a2d44aa9552aca296b28a634a24928f11e23c4cc9c9332a861caa13323c750ed5d435f69ad35a6b4166ccd99531b636c6d8da3c89315624c41882efde4bbf77ef4def3d3752ed9d4ba9752d25c7b496eeda9b5349704e79c13035a0b41682d05a08f11e4428ad10a32c429091d23a44286109612c0f83503e07c0f7b6f41e83bc78cef1de3e57e0f95fdc077f6f95de3bc8811522045a8811aa31c638811ca3d47290522240c7187f0ba1bc2e894db9b736e740e11c2358576aed5dabb576aedd9340680b8d71b334b696d2db4b6bcd2d9a8c117e2fc5fc35616c2dcbaf25e4bc9bb2fd5fada47c0f61ec3d85fbfa71ce39c0b8167ad259eb3d6f6ced9db676b8d719db3b5e0d257832667ac9978318666c617db3a5f6bed782f017e2fc5f800abb1562ad038ab1e26bc788ab43ea150f9ef02a0540a814f25d43a877eea1f43f37d0ea1fac2c7eaffa363fe7eaea1d436c75adb1c9b6c6f4de9bd36c6dcd59ab322672c8991322784f5de13ec81afb1e13956f6dedd7bc375ededbdb22644c519db146cac519db65676c51c53b1714f3df7bcf714c51e1bd8786ebd8a314628ce983b076c6c8d91b0760ec1d832ed5dabb576a9f53ea7d4fa824cc999412664cc999333065a8b515dabb576aed77b455dea8d18a3145e8bd17a2f45f121fd3fa8c0fe9e8bde7a2f460941f825029f9bf37e6f4672c4b8970a21c42885104a1441287112e1c412824f45dabc976af25dabb5692d25a4c0a7bcf79f9bd47a8f51a4c298730a62645d8990a600413800fa5b536a6d4da9a4b49780f29e0382704e3dcf38f704e75ceb9d6d4c398730e61cea5db3a9780f29e03a96eeda9b535f69ad35a6b4d61cd7da6b4d682d059531b636c6dbbb41682cd99532a654c6d81b03606cd98db1b606b419c2d03a862cc5989312624c498931318227c4f84d09a0ec10821041bfb8c6fee6dd339b6fedfdb3b746cf021f8bf16ceff1d9bb377af1ddebb36ced9e19c68866fe1fc3f87b0f61ec3977b8e5df33d17a2e5dcbb3b718cedd9b7f6fecede3bbd77ae99cdb9b736ced9db3b6fedd1ba3676cee31cdb8c6ced71ba35c6e8d9db3b5c6b8d71a4b4967accd99b33666c9993318616c2d85b0b616ed5e4bb56b8d71ceb03606c0da4b67692d719332664cc0d85b18616b8c7c0f61ec1902d05a0b41502a0540a81502a05480505a0133b676d1d98b31662e9192324676c9192324648c218a308610bf57eafd628bc9792fd5e4bc9792f25e4eade63ab6b4d69b2b726cad6984314610d15a3b45610c21e6331662c91b8324648d3db734f6f2c1582b0560ac15792e35b0b616c2d8596b2d65acb57eac959370526a4d49a935a8b516a2ed6e0bb56a1ad1d43a8658cb19632c658cb1d4334668cd19a0982f02604c1702b0560a01102204404c32c00000000000000000bc1782f0380000000000000000000000000002ded5dabb6deaed5dabb576aec7b9431ee3dca18f71ee3dcf799532a684ca9a12f25e4bcaa739e73cd29c534a694bc8f743e82504b01412c0508a1141235c7b8d73ca794f28d71ae2e4b48b938a62cc58b934e62cc59a72ae55cab8b91722e4468c111a3bc468c124a304469d511a234779251de2344688d1822344488d112224417eafd6224b4888fd5fabf57a6fa1e9bfe7a704a144127a71f22ec5d8711b21c4387a723e50c8f8f923e3e47c9431d63ac8793121e3ac757a6f4de9c2d81d03a16c0e82f03a0740e714ec5c53cf7def3dc538a7db011f6c0d8b1035f6cc984508a02422809011f6b8a868d59ab37b6acce9b1b3a674dedcab7b75ee55cab7b675011e1bc388cf89f13c375ef0dd7be2808f89d7baf674ce9e13d7784f09e13456c6d15a2aef60ebbd91b45646bbd77bd77d8f5e06be27c4f5df642c7d90361640d7d8f5d77b9375ae4dbd37a726eb5c9b7a6dcd59ab3395a8b516a2d46d8c8991338670ce1912a34628c551a314628c517a2f45e8bd17cd59cb35635c6b9552aa5546b8f73123dc6b9891ae35c6b91d2824748e95523a474da8f71ee6d48e91d1ee3dc6b9ab122244718912fe5bcb7890f1de8bc778ef71e3bc778f16e2dc5b8e320e38c5b9351c638c8390720e38c5b78ef1e56c9a9351ce39c719191c638bd18aaf46323f17e2f45e8c1083b041f34267ccf99e8c267a30420ec107a2f45e8c819272065348197332a5cc819af0be17c7383b0760ec1d8e2fc5f8bdc7ccf71ee4088e70220441d811021ee3dc7a2f1dfd3d17a30a1e8c288710a1e8c388970e225c6b8970e1e8c5c8d71722e4398730e614c138270a609c1382704de8c7b91d1ee2644c8b902e05c0b8971ee25c318870c618c0b8b923a2e4578cf15e2bc0b81702dd5bab756eadd5bab757029f9bf3824fce09400800fcdb536a6d4dfdc637f6d4da9ba39b6e8e99d33a66e8ecddebb3766ef5d9bb36e8da9ef3a9752e79cf3c07a8f01cf3e97a8f51f4c007d2f51cf38271ee09681d43a674cea18b31662c7c0f81f03d87b0f61ec3d87b43e81d039f8bf187d03a073f18c910620c558c915620bf192324648c4e89d00a2740280518227c4f97d05a0b416804fc60442d8110b604424849092044798330660cc698330660447f87d0fa34c718d30fa1f46987d1663145987d0fa043f17b0e91d23bd748f45ee3d1748ef5e3bbd7b8f1de3bbd748ecdd33a6766e99d33a6718e6dc639b718e31c638c718ff1f8bf1810fc5f33d17a2f45ee3e67b910617c2f7b8f45fe4087f8fc5f33e67cd15620c4185f0be17c2f7ccf45c638c7aefb5ebbed7af065d8bb17632fa1242486d0b616c24762ebdd7baf714e5dc538a714e5dc53a4748e91c538a7150fe124248a70923143686d09216bc578b0fe29c3f78af1616bc578b0fe1b43678b16629c5389312624c4978af15c53cc856f31fd3cc80d01a033cc81ce29c53b1832ec5c538a742f5dd0bfa7f4fe9d0beb742e8610420840e85d0b8a8dd0f21e3cf79f065e7bcf79f091ddbbb777039ddbbb776fb5cbb9781d01a0339789d13a273a475ee91d239772ee29c538a6b4d95ad37d6b4d95beb656b4dc9b937278af3de2b726b4c49d2312762e5dcbb12776ec5d8bc5776eedd8b12624df5f7b7d7c8df5e7bda79edf5f7be47c8dc1ddb706e0dc1f7be47c8f69e7bcf79edc1ed370762f15d8b706e0dc18937d5debbd77aef714e29c52ef740e81d02ed60cbb576aed7eefddfbb70784dc1b83a472ee5d893b9624c49892ed60ce11833d660cf0977aef5dec414ca9960ac1582a99532f59dc3b8532ee14ca99742f81d0b9572ae55caa99532a654cb746ced9dae35c6fedfdbfb5c676cc598b476b4d1d98b31692cf59e8df0f41e83d05409c138608c11821382704e09c1082104208422c4588b0840d44c83506a2641a83506a1702b0560620b01602c0620b01602004008010020040080658a41482905208310620c418860c2184430610c2184308790f21e4048040080100a80d01a01000000000000000500881101c03803a0600c01703a0600c0110220440880f0120000000000000000000000000000000000000000000000000000000002a2d05a0b25a4a4239d708e11d81a7d4fab35a0acd4fa11d5c88f11eaf447a775369dc47a2f4a68bcffa3b3fe7fc4784733e6f4cf9df33e7ed0c9fb33e3942e85d0961bc2584b095f2bf07cb06a2041a7cafee03bfb81eaf15e2bc578af15e521a614869cd21a8b52ea2d21905252413d29b0f49e93d294f12a254548b5152254638d518dd139672ce59cb396ab1592ac4e69cd2ea65cba974f8d772ee5a338d68ad15a340a8dd02a594fa965029a93a66a48d93f23646c8d5a2b455e4f599132256cadab724a494928ef1c2384a59132263847087f32a1fc228b108a1142287d0898b39962cc518a314aa1536a6d3ba773c6704e09c13467fcd1a2f4a68bcd19a357ab855e988eadd5bab9d12ce59cda9632c658bab756c5261d359872ca59527a3b476594d8a1936267cde99f33e59545a734e677cfd9df3beae554aa95924f49e93d27a4f49491722e4ec8b94f2c253c8b9753065d4cb90320640c818b3126248660cc198320380700e01c0380700e01b83706e0dc1bcea9eb3aa854ea9b947e6e4dcb014c698d04a85412824dc87f2961fc8987f1623845887f2b6644ad87d0fa1f43e87d0facf51ea3d5e68f52ba7b4ae8f4c49a531270d089c33126253da3546a80ca19432866e4bd97ac5a0db16628c518a3149bf4026fd0e9bf47a9551e9bf3ca844f29e513a2744e89d3c26fcdf9a130a614c29ef4ea7bd28a2d45a7bcc289d07620c1d91907672c2f85f0764f4fe93d19239c648c90769a538a6949a8e51ca390be20c2f8ab35e2ac2f85f0760eb149732be57ca694d24e4e4939270da1fc3686d1261b43686d33a604c099514e29c53a173f27e4dd9dd3766ec5386d22a0cc198f306638c628c506644c93913206454819030664043686d09216c248490fe24c3f8e314e29c3f8490660cd0997d2fa1ac358b318a2cc3578af3de2bda7c8f69e2bc5762eedd8bda7c8f69d8bef7f4fbe033b9772ee5d8bb17acfddeb4207ad139f63ec7acc499d31272af89cab12624e858eb1d670c758eb1d5dace976ab8644ae15c2b8570ae15c2b806f766bcd79b3d5e6cfd9fb3f5e6c153ca7953aafd4ea794f29ed5aa7b47a8f4f39e73ce79d00a314029553da5540279cf39433a250d019434068d50194346a50ca1a574ae95ca19434f6a7d3da574ae95d2baff63ebfd71a574ae95d2b9432868551fa154c68551fa8547e85504a8541298d32a63412824ca9eb32a1fcca87f0fe52c899131c21142284508a114f59b93727acdca15556854dcaab492924d39592b2564ac95b1622c4c88370660cb16732c59ccc1b732c598a314628c5297563a5d59e97595abb5769756aad55aabed5dabb5769752f9ef3dea654ca993deb1d6fac7532aed4ca993de7bcdf9672ce9bcb3a7953e9e4b39413a25044e89d13a2744ea2d3fa7f53aa514a27f5169fd3fa9d528a513fa7f44e89d41290504a254127bd069ef3de684df9a13c26fcdf9a134258cc29631922ac558ab342614c2963192324648ab156a2544a8955ea2557ad155ea2544aaf512b4568ad1512a24f08e71ce39c838e71ce9a4839074d26fcdf9071ce39c5589cc5296d12a253de7bd0ba0d41a7bcd79cb35e7bcfc9ef35e6bc719031c634cd78d31a649ce592729a774a69271a634c4193d1062ac4192f25e4bc41919302464b995f2be4644187f1261fca68a714e1fc598c51662cc628b31661fc3f87f4d2add34aa74d241c9790720e544a895141a8950695120ea24f79ef58e835069ef35e72cd7a392e65ccb997320e6cccc9993666652fa41482664a89772a25dccc9772a254543a835069c52fa5f4be90534a4149a654ca99532a5448387f22634c6995f1a65349c9391a649c9c927206454819031a63cc718e31fdfd3fa7f4f69f23da7defbdf7bda7b4f6a6ace59ab3926acca9732e65cc9394d24e5cce497324e49c818d31a66bcca9951a60340e80cfea033fa7f4fe9fd3da97d1be37cad8df03a28c0e81d2da44c8981d2260740e81d1fa3f47e98f24a4947e8a305e0bc3c82f05e0bc1781d035f13e27c4f89dcb22644c8a3f421842dba0bb6e6dcc89a2338670ce15c2b8570c75682d0688b41682d0570ae15c2b8570ae01bdaabf36aaeadaab8980ee25aaa2b5f28ad92bd164a89d13add4d69acf89f141e89d079f13c6b84f1a8b4c2984f19e33c690c7a8f4e95d2ca482b055d2cf4819031b6c766dadb5b6b5082ad421eaab556aad7c2734e6f3523a4748e91d23a47ad92e25c5769713b699ced97126dfcbf99ecf65ecbd97b32ba5c4ae7b3149ecbd9830f85f0b3055eabd57aaf55f512b2d44aab5124acf392724ebf58eafd666b0d61ac324ed2d84b095d2c6574ae965ed1d97b5d2ee5dcbb97724d57246ba970ee1da1b4379eab556aad512d4d4492b4524ac9392775ecd59abaf69ad359aaeb596b2cb796f2de5bcb79276aecfd9fac1582c6d1ea3d47ad255dabb6628f51ea3d47ae3559ab361ac3586ab33e686cf9aef5debbcf99f33e649d80b45602cb580a8d62ea3546a6d60e9b573a41482905209b33326652fa2544a664dfa4537e6fcf99bf37e664cca2342a854ca9952de6b4b796f3567acd59ad4966b4d596f28e66ca3912e39c738ea1ea4d49a91770a4548a91522a4548a46be77cef9df8be780b01602be76a6d0da1a896a6a2544a8970ee2dc3be1746e8dc3b2345289514af745289512a2579ee1dc3c0170ee85d0ba170ee85cab9572ae55cab9570eb2d65acb596db565acb526ab54992b2de49c9392724e49de4bc9792f4de4bc97a6f25e4c036eedddc1b11622c4588b3f67ecfd75aeb5d6bada7a8f51ec4560ac151ea3d47b6776ad9ddab6771aacd59ab36ceeb5b3bb1762ec5b3ab3616aed5da3d48e8f51eabb6ceaed88b59622aed1ea3d47a49d80b5b602cad80a8762ea1d43aef60ebbd77b075debbd43ac565ab1593b1762eb15a8b0560ac9d96b2760ab15439f34367cd0d9f348a915229f34daa3536a6d5669b5369f351ab7d46a835bea0d41ac75b6b1d63adb58eb1d419f33e6a4557a9155ea454aa9552aa44eca213b2a8d48a913b2764fba5d3eed8db1b633eec5543a87412b5d04a093ee764d6a8135a8fcd69d9496764d6a4b54a92d72ae55ca92cd69f53ea7d45f8ff17e2fcac9592b1c8b0a614c298530a614c2985245c5187b0f5debb9872e65ccb99702df5beb6b6bad75aeb5d61ed1d87af15e2cbd94b295e2c6558ab1612bc578ab1562ac5ecb93726e65c9add6eab756eb19432865699f13e27c4f8c477caf95c2bc170ae15bcbcd6f2dc5b0b616c2d84f89f18a6fe5fcbf97f2e3d7baf55eb0de05c0b71ebdd7aaf55eb09606c0d8b702604c097f6e45c8bf56eedddbbb775eaf95cfb9f6dedbdbdb0d61ac35e1b3766ec5d77aef5debbdcdbe3736f6dc1b83706f2dceb9d6be85d0ba1742e85d0b9ef9631c638c3786f14dfbbf77ef13dddbb77faf1de2bb776f1f63ec7d81b03606c0d87709e13c0b81702e05c0b76f16e15c2b8c30ae12c2584b09607c0981303e04c0981302611c23846fb5eabd57aaf5e09bd77f704dfdbd77aaf55dbb917fee45ffb917bef7defb91786e5dcbbe37c6f8dcbb91786e95d2bbf77eefdd2ba5736e6db9b736e6dcdb9b73736d95b2b7f6cad95bfb656cadedb4b696f6b6d6dadb5b6c5dadb176d2c5d8bb1768ad6da2a1768a85d0ba1742e85d0b9ef94723646cdd91b0860bc1782f21df7bef8c712e25bef7df17de3bc582b04608bc58831f61fc19762ec5d8bb17633a619c318bf0c634c1182304649c9d92721632c658cb04635c618c30b624c2d85b0a61fc2974efb5d3ba774ee9dd3cdb94b29619c3194307e0ec1d93f1a634c4d8e713626c1d98319632c838cb19632c698df1a60ac1b82b0560ac1593b2764ec8590b24e35c6b8d72063fc7f8eb1b636c6d8d710e21c4385b15616c2d86b0fe1ac3574ee9dd3ba774ee9dd3cd999332670cc98f719e33c6796b29652caf8e71ce39c659c72be57cdf92323e47cb39532a653c658cb19632c659af38e6bcdf9af1e648c798ef31659cb39372de4dc9b8ef29e53ca79532a654ca794f19632c998bb1762ec5d8bb1767acbf9772de5bd019d73ae5bd099d73ae79c9592b2564ad09a034067fcf39e73ce69cbd97330e63cc39732e64ad15a0f41e78ceda1b34668ccfa0b42e82cd19df34667ccfa2744e89cfd9fb3f67dd21a3b4768f67ecfd9fb3f67ecfd9fb3f67e9141b800001676fad9db3b67716656c599cf1659dbeb8b2fae56beba2339e73beb67604ca981302604ca9632c658cb193d07a0f41e8104208410821042081d81b03600c0180c0760300080100200400801002004008010020040081b01803001803002004008010020040080100200400801002004008018132a604d9d813020f39e73ce79cf3df5c597d72b5f5d119cf39df53ce7a0410820760ed8c8811020e84083a0740e81d01a0340680d01a03406c0600c00600c0080100200405800000000000000000000000000c0080100200400800000000000000000000000000000000000000000000f39e73ce79cf388110220440881102204408810740e81d03a0740e81d1e73ce79cf39e71022044088181102204408811023444088102041d03a0740e81d03a0340680d01a0340680d00600c0680d01a00c01803002004008010060040080100600c0180300600400801002004008010020040080100200000800000000000000000000000000000000000000004008010020040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ce59cb39672ce59cbdd672fa59cb397d2fa5f4be97d2fa5f4be97d2ce5eebdd7baf75eebdd7baf75eec4588b11622c4588b11622c457bace62bc578af15e2bc458af11622c578af15e55c579572ae55c5788b25e4bc9792f25e55cab95725e4bc9792f25e4bcab9ab2ae4bc9788ace672ce59cb39672cd59ab35672cd59ab3566acd59ab35672ce59cb3566ad03a0740e81d03a0740e81d03a0743e81d0fa0743e87d0fa0740e6ad29a534a694d29a534a694d29a5349e93d27a4f49e93d27a4f49e93d27a4f46e8dd1ba3746e8dd1ba3746e8dd1ba1f43e87d0fa1f43e6ab390220440881102204408811022044088112a2044a88112a2544a8811022ce59cb39672ce4a89512a25459cb39672ce59cb39672ce59c951022544a89512a2544a89512a2544a83ce79cf39e73ce79cf39e73cec618c318630c618c318630c618c318630c618c318630c618c3183ce79d8c318630204408811022041d03a0740e81d03a0740e80d01a0340680d01a0340680300600c0180300600c008010020040080100200400801002004008010020040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180300600c018030060200a0080460f4118080062504d8941442b05109417430c5d0ca174250018d41bc350748600c01800100200400801002004008789021e24408c1101e24887d0fa10a214428020044bca892f27c5149f12f2d2604b49b6338670b492f3967a8e5a01450804e5a4243286530a193964bd3ea964faad56dab54fac0994b02698fd1a63024fb21a8cc86c2f642c8486c8b99b22e7cc8b2193e92f0040080100200400801002004008010020040080100200e04c0380700e01c0381302604c1101300e0081103c0440881e0220440f02f83c10824c4203c04417c2f85f1342104205f1262104209310817c110021422ac508b91842e45089a142268648ab1562684d09a1422685c8ab156268610b91723245c89a13434c6e8d31d03c0740d31a63e46990121e404698d322e4848b92ed184b88be98d2da5b4969222e34c4d002004308648c21a6374698c21ba3a06e8e81e03a06e8c21e03e47810121e404780f92023e4878f91e03089e91722e510a814422e4848b91725c4f49711722e4849712127a5109e921288540a21502884848b8c2430801001e9394728e51683005a0da99b3365a0b41683005a120a2744e5a0e51b536a66ccd9682d08610020048289d13a004308010024144e89d002002d0600b41b533666cb41e9394728f49ca2d05a0b40c24c09f1302954c09813027c52a9f1302b44c0981302b45b4ad16d3015b4ad180b28602d2d80ab44c09f14aa7c568b695a27c650c0580b28696ca180a7c696fcda5bf390afcda5bf390afce42bf36969f130518a314628c58fa314630b644c2d63ec7d8fb1f4630b616c2d91322644c2d99732e65ccb9970b518cf79ef3de7bd179ef3de97d2ba5745e91d17a2f3de97d2fa5f4ae95d2ba5745e91d17a4745e8bcf7461300c200400400801002004008010020040000000000000000000000000000000000000000000000000000000000000000000000000000000000 27 0x51e0d57a3c1aab459259e8b24b2d11ded5a11fa6b415795e82af2ad0102f59ed97cf3db2f967af24acf187079e30e0b3bf831e753fdace966a79d2cd4b3a449fe74893ece661e59c19c8f38339166fc542cdec7f59badceb371cef66e39dacda18f79b431eb363769e69069acd1502f9a2a05b345409e680d8accf0e5599d0d4f33a1a9665ba32cca07f79940feb3261ede64c3dacc71ba798e374b31560166223f2cc085ed9810bcb2fac11e5f5822cbe797797cf2eb2f38d565d3092cb77dc596c569f2d8ad365b15a3cb62b45969f90b2cce5de599cbacb2e69596232ab2bb5c1e576b82cacc965959666b2b110d654a1f3ca943e5951fdeb2a118d653f4b2ca7d21594da16b292b89650229aca0130d940260b27fe79e4f71ebc9ee3d593b2eef2765dd64e2372c9c12c5932916b26232164bbeb7c977d6d92efacb25c40d649cb6ac935e55922454b240769648003ac8dee9591ba1af237435646d98bc8db31591ab34b234ef1645e962c8a27e79144fcb22637d6441c2ac877c5790ef8ab21d7396437f2bc86fe5590a01ef2107d5641ae4ac7fe0778ffc0eb1f5fbde3e24cac7c27078f84e0b1f011d63d65a6c7acb458f437ef1e86fd63ca422c7924d58f12d8b1e13e163a8802c74eb6f8e9d6db1d3ad9639e25ac722b158df02cf1be059636ecdac6d8c158d9926b1b0b21635a002c6ac9258d4042f1a80856349ceac68e9658ca29cb193079631f8c2c63c7b58c73bab1868cd63026a3c604d458bf420f17e84162fa553c5f4aa58bde7eb178699e2f0d32c5d97358b9cf0b16ec7962d3ccac5911378b2226b1616e962c170ac571bb78ae376b15afede2b5fdac5493158a2df3b145be5627662ac4da71789b4e2b135d83e26bb06c4d760789aec0b12bc7562546dac49c4b5893248b124b4d6247d4bc48fa95890c4ab11ff1d623e4bac47632588d926f11b24d6234ae2c452ba788a574b1130e5621df0bc43be15887132b10c815620f16ac41adb78835b6b104371e2086e2c40d847881b08b0fd801e1fb002c3d094787a128b0f26d9e1e4db2c3c6457878c8ab0f0b4d61d7073c3ae0e5873236b0df39561bcacac36787786cf0eb0d8fcde1b1f9ac35594586a3f2b0d2b01e1a5602c347215867130b0c7bd5618da33c31b465862f2af0c5e55617cf02c2eea6785dd4cb0bab956173913c2e722585c6bcb0b41d5616654bc2cca958591b6f0b236d6162862c2ae127855c24b0aa8e1e1478eac27f7f784fefeb09ee51e13dca2c277a7784ef4eb09cee56135ec0c263f1584b808f09701161240c2c24016784802cb08f049611a033c2340658457e8b089fa1e113f42c223dbf8447b7b088f6d6105b62c207547840ea8b080ce9e0fd80ac1ea7d783d4fab07996160ead9ac1d186783a30cb07355de0e6abac1c927783924eb06d06d60d7f03c1afe05835748b069d99e0d3b32c19216783242cb06261160c075bc180eb582f938b05e12de0bc25ac173f8782e7f0b059bd960acf22c15585782ab0ab05449560a6612c136bc7826d78b04c93d6096f02c124fc78249f8b048221608e093c11c125822f34f045e696089902c10ea55820b50b03f28d607c0fbc0f81f581e730b03bc3d606c242c0cf1e581950e30317b5e062f6ac0c1525817968f02f2d1605c0abc0b81558141b6b0270c1604bc1bc0978358125a8f024b516047122c07692780ed24b01c75560368bac06393780c726b017b39602d043c05a08580aa7ef0154fd60283a2c04ba75808410b00e1816019c4bc0338958053a8b006cd96008b6bc0116d57ffb84efff7095ffc693bff8d257fe7c0effcf815ff775fbfeeebd7fddd6effbbad5ff4faabfe4fc57fc002aff58155fe8822bfcc0177f9802aff07cd5fde74abfb2cf57f5156efea2ad5fd1cb3bfa39657f3cfeafe5129dfca252bf8f2c57f1418efe28315fc2753bf84ea57eff8aafdd5d55fb2f62bf60ba77ec174afd5939dfab272bf511577ea22aafd1a715fa0ae3bf415c57e7832efcf0655f98c6bbf318d57e5888efcb1115f937c3bf26f857e4354afc5c19df8b832bf11b157e0346efc068d5f7e222bef6e377dedc6afbc5fddf78bfabee6b057dc28a2fb59a15f687aabecb8177d9702afb18255f60482beb59577d6b2aafac04d5f55483beaa9057d4a14efa94295f4a342be83af57cfc2eef9f85d5f3c3eabe72e057cda80af99e79df33cf2be61f957cb8a4ef971495f2b53bbe56a757ca1f6af916695f1ff2abe3a2e57c68e8af8bae1df175c2be28f977c51f2af88cdd5f0bd5bbe17ab57c23c2af83055df060aabe064677c0c8caf7ea7ddefd4fabdf4c857bdddcaf7a4455ef198bbde33157bba9eef7753d5eebb52bdcb9777b972eaf716a9dee2d52bdbfb957b738cef6e7195ed9e83bdb3d057b5bb0ef6b7615ed0ef0bd9bdd57b1fa4af62723dec4e46bd89c877b1390af5f6b15ebbccabd718477ae308af5adb15eb2a8bbd655157abe66ef57ccd5eac892bd4cc757a8d3aaf501c1dea0382bd3a4177a7482af4d039de9a072bd2dd857a4f3eaf485915e8d92bbd1b2557a29c6af4215dde842babd020c579f77caf3d5b5de778cabce267779c4ceaf37029de6e052bcd5aa5799e8caf3237d5e613abbcc2755797810af2bc95de5792abc9bb85792a70af23ad55e44173bc882e579034aef206955e3d8c2bc7487578dbe8af19d75de33aeabc60c3578b44caf14e19de29c32bc4ce257871c4af0adf1de15be2bc24c5778498aaf07825de0f04abc174b7782e96af042255e04e1bbc09c357805f4aefd579ddfaaf2bbee8b577cf6aeef9ed55df06dbbbe0db577b3faaef30dddde61babbc54f7778a9eaeef9915ddbbabbbb7755776104aeea631ddd4c62bba2925772928eee52515dc6c82bb8688576fef8aedfdf05dbc36abb6a43776d486aed8ca5ddb194abb54ea5769b8aaed1a71dda34e2bb3f6f576707eeece0fd5d9885bbb310b57653a6eeca74d5d914babb1b58576199caec160ddd82c1abafe34f75fc69aebf8d1dd7f1a2baf6e2775edc4aebbe315d74193bae0d4775c1a8aeb65c95d69063bad20c5759546eeb2a8d5d5de22bab44f77559aaaea95615d4eebbba9dd75752ca4eea59495d47643ba8ec85750e76ae9fea95d3c0abba7815574ea442e9c1f15d346f3ba68de574c27aee984f55d28f73ba51ee5749480ae90a39dd21472ba3ad877475b0ae8cc79dd198f2ba2b6077456c0ae88e75dd11ceaba1bd75742818ae830f5dd061eaba046a573f924ee7f2495cfa5b3b9f4b6573d9acee7b3595cf2793b9e4f2573ba14ae734ad5ce29b3b9c5365737a78ee6f4f15cda9f3b9b53e5735a76ae694d15cce94bb99d295732a32ae63411dcc6822b984ec77309d8ae5f33d5cb643bb96c87572c8b8ee591715cae16ab953f9772a7f2ae52f05dca5e0ab943847728708ae4ed0d5c95593b92ab257244c6ae4683ddc8d07ab911b6772236cae42565dc84acab8f890571e04aee3c0955c73daab8df40771be80ae35b1ddc6b63ab8ce487719c90ae31715dc62e2ab8bd3d7717a7aae2d2c5dc5a58ab8ac1f5714710ee28e215c4d76bb89aed571249aae226a1dc44d42b880fe570f09eee1e13d5c37cdab866e2770cdc4ae17893dc2f126b85e24770bc48ae15585dc2ab0ab84c997709932ae10f31dc21e62b83afa77075f4ae0c88d5c14a33b8294657040caee081955c0909bb8121357024266e0484c5c0749bb80e9356ff958edff2b15bf9d8ab7eab176fd562adf86addbf0d5ab7d8a076fb140adf3e415be33dab7bd6076f7ac0aded1015bd58dbb7ab1b56f43e0ede87c15bcc603b798c056f1f16ede3e2d5bc3283b7865056efa1eeddf43d5bb9e52b76a7e76ed4fcadd84b9dbb0972b757d876eafb0add39f1dba73e2b73bb476e7768adcc91d5b946abb728d556e3ebaedc7d755b8af03b715e056e18baedc31755b862e9b70c5d16e143eadc287cdb850f8b702d476e05a8adbe519db7ca32b6efb276ddf64adb9861db730c2b6dc7876db8f0adb4b4ddb6969ab6c92856d7eeeadad701db5ae02b6ac0356d47aa2da8905db5120ab6987876d30f0ada3aa95b426aab67afb56ce236ed9c46d5b339a2b65d4876cba90ad94d55db29aaab6495d76c92baad92574db1faf3b63f5e56c569eed8ad3d5b109ebb6213d56c2e4ced85c995b0684bb60d0956c05caad7e2ed5af7f8bb5eff156bdfe26d7bfc45af745ab5e45476bc8a8ad768615ae7ea3b5cfd456b8b17ed7162f5ae2c5bb5c58b56b7676ed6eced5ad8722b5a68856b3848ed670915ac8ddab5874a76b0e94ad609b05abe6a3b57cd456ae4acad59f495aaea42b552b776aa56ead5207ddaa40fab53f5656a7eac2d4f601da9ec02b532db76a65b6ad4a0bdda9417ab512c376a2586ad4200dda8401ab4fd3b569e4dced3c9b95a73ccbb4e799569b97aad34769da68ed2b4c6f15698328ed306515a60ca1b4c1941697800ed2f0015a58842b4a60a7694c14ad26c11da4d822b48ff77691feead2138d5a37533b46ea6568c6f8ed18df15a2c263b4584c5689a28ed134515a26040b441d55686d1cad0da385a15a03b42b405683fd6ed07fad5a0a472b4092a7681254ad00fe459fedfbb3fdbf567e498ecfc93159f368bb3e6d15679f8cecf3f1959e21aab3b89c7677138aceb3edd9d67dab3a15376742a6ace569159c4f63b389ec566fc5aecdf8b559b9333b37266566cd2eecd9a5d59ad603b35ac05669dc2ecd3b8559a17d3b342fa5666e18eccdc3159958abb32b155663e2eacc4c41d989882b30701f660e03acc1c05d98380ab30701165f5d4acbeba8597765bb2eecb565dd966cb8a91d971522b2d675765aceaacb28f5d9651eab2bdfd7657bfaacac6d5d958daab2b1b53656164acac2c85952b2bb2a5655653218eca6431594020bb28041564e79eac99d51d933aa2b25ad1764b5a2ac939155920d82b2351376450daec8a1b5590ddfbb21bbf5641e10ec83c215901243b2024856404902c7d5fdd8fabfab1e8ad563b7a4ec76f4958ed9c1b1db381639ddeec73bbd58e1012b1b50d7636a1aac6a039d8d4072b1a80e163360eec66c1d58c6fb2b180dc562e772ec5cee558b346bb1668d562b2aeec5655d58acab9b14c187629830ac53060d8a60c0b142ab36285562c4fb41d89f682b1317e76262fcac4c5f8588b5fbb116bf56212a2ac3ef65d87decab0ee58761dcb0ac38339d870672b0d3395618b36ec3166d5862cd8b0b7f37616fe6ac2a909d855212b09c86761390cac27218d840793b080f2560e632ac16f4cd82de98b05749760ae92ac12545581da83b03b5056076a06c0b517d816a2eb02d457605a8aac07cbdd80f97ab01167160221eabfd2c5d7fa58aafe67275fcce4abf60a157e4eabafc9d555f76ecebeedd957db4d9afb69b15f5a1aabe7a69d7cf4d2af901c75f2038abe407057c0c9baf819355ee600abdcc0057b230baf646155ec8c26bd56e1d7aadc2af55b815e8e08abca5edd794bdaaf1aa655e178cebc2f19577e6daaeede575ddbcaabb7b9157605fbaec0bf55d785c6baf0b85758cdbaeb19b55d44d8aba4cc9d749992ae83ec75d07d8ab9d26dd73a4daae749b15cd6b02b95755d72aeaaae466155c8cc22b8db81570bde3ae17bc55c114c2b8206556fc34aade8ad75bd15aab76395d6ec72aadc91175b9222ab7244456dc98badb93155b72622b6d3d0d6da7a0ada94475b5288ab6652dd6cca5aad994b35b32962b6251956bc9a3ad793455ad22cab563ad56a45a7ad48b4d5a9168ab4e1c1d69c382ad281f55a0eaeeb41d5d567c059acf80b159edc0eb3db8156732e2acd5cb759ab96ab314b5d66296aacb4815594792eb28f25564ff60ac93037592606ab208c15638a82ac4f667589eccab0f975561a200ac1c227583844ab02bc1d605782ac0af0157f360aafa18dd5f431aabd8e0357b1c02af5c1dd5eb83aabc59d557684aaae8a7dd5d14faaba29f1572216aadfda5d5b6dc3ab6db8556b7f2ead6fe555a515aab384e5564cc8eac99915593321ab146a75628d4aac2984558130aaaf04a755e094aabc128d56f123aade2455597deaaaa7c85553abbaaa75755529eaaaa0a0d5541418aa7002f54e005aa9c009d538012aa5d71754bae2aa92b45d52568aaa38215544ac4ea89589550949baa129355425262a7b315d4f662aa9d9c6753b38caa73f64d4e7ec8a9c6b75536730aa681a5d4d034aa98d2a552ccf4ea599e954b33d0a95309752a612aa4fe1d5495faba92bf555230a4ea4614954824f3a9049e551da662a37411d46e822a8c91d751923aaa2d495545a928a88d017511a02aa23404d4419b8a878d4550c92eaa1411dd42823aa83be675077ccaa09dcd5409772a7fe5774ffcaea9ff95cd3f4d6ba7e9ad54f8049a9f0091d3e0122a7ab4474f5688a9e594953c9999a7933314ed86ae9db0d553ab853a7570a54e58f8e9cb1f1538b8cba7171954e0344a9b0329d360652a6ab0574d560aa9aac14d355828a6994b34d329629a54b5d34a96aa67f4174cfe82a99a505531e833a63d0654c4d94e989b295313650a6244414c20f2a97e851d2fd0a2a5e39b74bc736a97343152db34ba5b66954b6cd26962395d2c472aa55b0cf4ab618e956c3152a1ffba543ff54a59baa946b68d28d6d0a4e6f6749cdeca92dfb9d25bf72a4a0497494092a928124524446aa440d474881a8a91035052145f2a428be1482122e9042455208489a405eb147f09ae8fe13551eff92a3dff21478f00a8e5955d1cb2aaa38407146c996e8d932d51a5f13a34be254665c2a8b9d31d173a62a2b46ed4568dce8ad1b9514d6cba29ad95450256a8973d45119c5ba2338b543fe94e87fd2950f281ba1e5035439542a86564150bd6fba17adf5428a5ae8514b550a2969a1452d1425458e84a8b150942e8a10f0f7421e1ea82f451d05e8a2a0975f3412ebe282178bd042f13a085e2540d43ee81a87d50271fa9ff9f473ff3e8a7f04c5cfe098a9fa4a473f4948a7e1fe54fb59829f6b3013e9ac227cc511cf98a229ef6df73dedbea7b65f9cf6cbf29ebbff53cc58ae798b154f1355e9e26ab73c4d56a7821bdcf0437a9df35e13bd424a7638ddcec71ba9d6f5713aa0f02754155cea82aa9d313373a6266a7447b94e7943b9cf287539a5fee734bfd4e697f89cb35473966a8a71ce5bce39cb39c7396538a706e714e0d4e19a629c12f2137b9f426f474dcde8e9a9b90227372044a6dbc51cdb78a29b4de0535d2cae6ba5954d52d5e9aa5ab7354b56a6a0e55cd41caa99f9b8733f370a67e6e04cd9ee399b3dc5333bee26642c9ccc859298ba5bf3174b7a62e96dcc5d2da9896107312c20a61c66c4c019cb98033952ff13a25f785dcbef0ba97b8ca72f7194a5e4d3dcbc9a7a97934f12edb52e5db6a54b5760e96aec172d5d82a5a2021cb44042963a0b72c7416a584b14cb09628959bd4f2b37a9a566f51cacdea2959bd432ae79ae55cf354ab9e689569be32ad37c251fe434a3fc83947f90528ac54e5158a94a2b15093ae887275d10a4e1f1849acbcf935979d26b2f2e4d65e549acbc8932ea07265d40a48a427491484b922909523f956e47f2ad4876d9590edb2921db64e43b6c94876d9190bfb97217f72a425ca4c84b9489091847212308a42461047d36ed8fa6dd91f4dbae3e9b7547d36e98f773271eee64a3ddcc8475b0238eb60451d0a2ae3a145547353f58e6a7e91cd4fc2394f91c729f228e226f71c44dea33d061c67a0c28cc0bf719817ea3302fc45c35d38b86ba516a2c2e2d458545a8b098b5161116377862c6ef045804018b0080114f202e29e40545057f38a0afe51415fc622001dc44003a88800730e414ee1c829d437272b86e4e550dc9ca21aa320c35464085b4c570b698aa14e24dc29c49a85389330a7126211cc0cc23981883baf170775e2a0de7e9c1bcfd2822f217045e42a07aee940d3f3981a7e71000000e00000140000018000001)
end ahk.Certificate.a9e.a9c.aAy
end
section
section
namespace ahk.hJ4
structure aB3 where
 A:ℕ
 B:ℕ
 C:ℕ
 w:ℕ
 ρ:ℕ
 kvz:Point
 kvJ:Point
 kvA:Point
 kvK:Point
namespace aB3
def kvw(f:ℕ→ℕ×ℕ):Bool:=
 let v₀:=(f 0).1-(f 0).2
 let v₁:=(f 1).1-(f 1).2
 let v₂:=(f 2).1-(f 2).2
 let v₃:=(f 3).1-(f 3).2
 let v₄:=(f 4).1-(f 4).2
 decide ((f 0).2≤(f 0).1∧(f 1).2≤(f 1).1∧(f 2).2≤(f 2).1∧(f 3).2≤(f 3).1∧(f 4).2≤(f 4).1 ∧
  13*v₀+36*v₂+3*v₄≤48*v₁+16*v₃ ∧
  64*v₁+64*v₃≤13*v₀+120*v₂+13*v₄ ∧
  3*v₀+36*v₂+13*v₄≤16*v₁+48*v₃)
def kBh(f:ℕ→ℤ):Bool:=
 let v₀:=f 0
 let v₁:=f 1
 let v₂:=f 2
 let v₃:=f 3
 let v₄:=f 4
 decide (0≤v₀∧0≤v₄ ∧
  0≤ -13*v₀+48*v₁-36*v₂+16*v₃-3*v₄ ∧
  0≤13*v₀-64*v₁+120*v₂-64*v₃+13*v₄ ∧
  0≤ -3*v₀+16*v₁-36*v₂+48*v₃-13*v₄)
def kBg(F:ℚ→ℚ):Prop:=
 ∃a b c d e:ℚ, ∀p,F p=a+b*p+c*p^2+d*p^3+e*p^4
private theorem kBi{F:ℚ→ℚ}{f:ℕ→ℤ}{p:ℚ}
  (hc:kBh f=true)(hq:kBg F)
  (h:∀i:ℕ,i≤4→F ((i:ℚ)/4)=(f i:ℚ))
  (hp:0≤p)(hp':p≤1):0≤F p:=by
 have eq:(3:ℚ)*F p =
   3*(1-p)^4*(f 0:ℚ)+(1-p)^3*p*(-13*(f 0:ℚ)+48*(f 1:ℚ)-36*(f 2:ℚ)+16*(f 3:ℚ)-3*(f 4:ℚ):ℚ)
   + (1-p)^2*p^2*(13*(f 0:ℚ)-64*(f 1:ℚ)+120*(f 2:ℚ)-64*(f 3:ℚ)+13*(f 4:ℚ):ℚ)
   + (1-p)*p^3*(-3*(f 0:ℚ)+16*(f 1:ℚ)-36*(f 2:ℚ)+48*(f 3:ℚ)-13*(f 4:ℚ):ℚ)+3*p^4*(f 4:ℚ):=by
  obtain⟨a,b,c,d,e,hq⟩:=hq
  rw[←h 0 (by decide),←h 1 (by decide),←h 2 (by decide),←h 3 (by decide),←h 4 (by decide)]
  simp only[hq]
  norm_num
  ring
 simp only[kBh,decide_eq_true_eq] at hc
 obtain⟨a,b,c,d,e⟩:=hc
 have ha:=(Int.cast_le (R:=ℚ)).mpr a
 have hb:=(Int.cast_le (R:=ℚ)).mpr b
 have h1:=(Int.cast_le (R:=ℚ)).mpr c
 have h2:=(Int.cast_le (R:=ℚ)).mpr d
 have h3:=(Int.cast_le (R:=ℚ)).mpr e
 push_cast at ha hb h1 h2 h3
 have hp₀:=sub_nonneg.mpr hp'
 have he:0≤3*F p:=by
  rw[eq]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
   (mul_nonneg (by positivity) ha) (mul_nonneg (by positivity) h1))
    (mul_nonneg (by positivity) h2)) (mul_nonneg (by positivity) h3))
     (mul_nonneg (by positivity) hb)
 linarith only[he]
theorem kBj{F:ℚ→ℚ}{f:ℕ→ℕ×ℕ}{p:ℚ}
  (hc:kvw f=true)(hq:kBg F)
  (h:∀i:ℕ,i≤4→F ((i:ℚ)/4)=((f i).1:ℚ)-(f i).2)
  (hp:0≤p)(hp':p≤1):0≤F p:=by
 refine kBi (f:=fun i=>((f i).1:ℤ)-(f i).2) ?_ hq ?_ hp hp'
 · simp only[kvw,decide_eq_true_eq] at hc
   simp only[kBh,decide_eq_true_eq]
   omega
 intro i hi
 push_cast
 exact h i hi
theorem kBg.add{f g:ℚ→ℚ}(hf:kBg f)(hg:kBg g):
  kBg (fun p=>f p+g p):=by
 obtain⟨a,b,c,d,e,hf⟩:=hf
 obtain⟨α,β,γ,δ,ε,hg⟩:=hg
 refine⟨a+α,b+β,c+γ,d+δ,e+ε,fun p=> ?_⟩
 dsimp only
 rw[hf,hg]
 ring
theorem kBm(x y z t v w g h:ℚ):
  kBg (fun p=>mix p x y*mix p z t*mix p v w*mix p g h):=by
 let a:=x*z
 let b:=(y-x)*z+(t-z)*x
 let c:=(y-x)*(t-z)
 let d:=v*g
 let e:=(w-v)*g+(h-g)*v
 let f:=(w-v)*(h-g)
 refine⟨a*d,a*e+b*d,a*f+b*e+c*d,b*f+c*e,c*f,fun p=> ?_⟩
 dsimp[mix,a,b,c,d,e,f]
 ring
theorem kBn{F G:ℚ→ℚ}(hq:kBg F)(h:∀p,F p=G p):kBg G:=
 (funext h) ▸ hq
def kBo(i x y:ℕ):=(4-i)*x+i*y
theorem kBp{i:ℕ}(hi:i≤4)(x y:ℕ):
  (kBo i x y:ℚ)=mix ((i:ℚ)/4) (4*x) (4*y):=by
 unfold kBo mix
 push_cast [Nat.cast_sub hi]
 ring
def kBl(s δ lo j U x y D:ℕ):ℕ×ℕ:=
 let S:=400000000
 let b:=680000
 let ω:=U+b
 let den:=200*S^2*(4*δ)
 let mass:=lo*U*min U (4*s)*min U (4*δ)
 (672*((x+y+D)*ω*den+S*ω*mass),
  (j*(S*ω+ω*x+ω*y+b*D)*den))
def kBk(s δ lo j U x y D:ℕ):ℕ×ℕ:=
 let S:=400000000
 let b:=680000
 let ω:=U+b
 let α:=4*s+b
 let β:=4*δ+b
 let den:=200*S^2*(4*δ)
 let mass:=lo*U*min U (4*s)*min U (4*δ)
 (672*((ω^3*x+α*ω^2*y+α*β*ω*D)*den+S*ω^3*mass),
  (j*(S*ω^3+α*ω^2*x+α*β*ω*y+α*β*b*D)*den))
def atTime(t₀ t₁ s δ lo j:ℕ)(P₀ P₁:Point)(i:ℕ):ℕ×ℕ:=
 let U:=kBo i t₀ t₁
 let x:=kBo i P₀.x P₁.x
 let y:=kBo i P₀.y P₁.y
 let D:=kBo i P₀.D P₁.D
 if t₁≤ s then kBl s δ lo j U x y D else kBk s δ lo j U x y D
end aB3
end ahk.hJ4
end
section
namespace ahk.hJ4.aB3
def kDv(S b den lo j U X₀ Y₀ D E:ℚ):ℚ:=
 let ω:=U+b
 672*((X₀+Y₀+D)*ω*den+S*ω*(lo*U*U*E)) -
  j*(S*ω+ω*X₀+ω*Y₀+b*D)*den
def kDs(S b α β den M j U X₀ Y₀ D:ℚ):ℚ:=
 let ω:=U+b
 672*((ω^3*X₀+α*ω^2*Y₀+α*β*ω*D)*den+S*ω^3*(M*U)) -
  j*(S*ω^3+α*ω^2*X₀+α*β*ω*Y₀+α*β*b*D)*den
private theorem q₂(x y z t:ℚ):
  kBg (fun p=>mix p x y*mix p z t):=by
 simpa[mix] using kBm x y z t 1 1 1 1
private theorem q₁(x y:ℚ):kBg (fun p=>mix p x y):=by
 apply kBn (q₂ x y 1 1)
 intro p
 unfold mix
 ring
theorem dFc(S b den lo j U V x y g h D R E J:ℚ):
  kBg (fun p=>kDv S b den lo j (mix p U V) (mix p x y) (mix p g h)
   (mix p D R) (mix p E J)):=by
 let cost (x g D:ℚ):=(672*(x+g+D)-j*(S+x+g))*den
 let M:=672*S*lo
 apply kBn (((q₂ (U+b) (V+b) (cost x g D) (cost y h R)).add
  (kBm (U+b) (V+b) U V U V (M*E) (M*J))).add
  (q₁ (-j*b*D*den) (-j*b*R*den)))
 intro p
 dsimp only[mix,kDv,cost,M]
 ring
theorem kDr(S b α β den M j U V x y g h D R:ℚ):
  kBg (fun p=>kDs S b α β den M j (mix p U V) (mix p x y) (mix p g h)
   (mix p D R)):=by
 let c (U x:ℚ):=672*(x*den+S*M*U)-j*S*den
 let d (x g:ℚ):=(672*g-j*x)*α*den
 let e (g D:ℚ):=(672*D-j*g)*α*β*den
 let l:=U+b
 let r:=V+b
 apply kBn ((((kBm l r l r l r (c U x) (c V y)).add
  (kBm l r l r (d x g) (d y h) 1 1)).add (q₂ l r (e g D) (e h R))).add
  (q₁ (-j*α*β*b*D*den) (-j*α*β*b*R*den)))
 intro p
 dsimp only[mix,kDs,c,d,e,l,r]
 ring
theorem kDy{i l m:ℕ}(hi:i≤4)(h:l≤ m):
  4*l≤kBo i l m∧kBo i l m≤4*m:=by
 unfold kBo
 constructor
 · rw[show 4*l=(4-i)*l+i*l by rw[←Nat.add_mul,Nat.sub_add_cancel hi]]
   gcongr
 · rw[show 4*m=(4-i)*m+i*m by rw[←Nat.add_mul,Nat.sub_add_cancel hi]]
   gcongr
theorem kDx{i l m t:ℕ}(hi:i≤4)(h:l≤ m)(ht:m≤t∨t≤l):
  min (kBo i l m) (4*t)=kBo i (min l t) (min m t):=by
 rcases ht with ht|ht
 · rw[min_eq_left ((kDy hi h).2.trans (Nat.mul_le_mul_left 4 ht)),
    min_eq_left (h.trans ht),min_eq_left ht]
 rw[min_eq_right ((Nat.mul_le_mul_left 4 ht).trans (kDy hi h).1),
  min_eq_right ht,min_eq_right (ht.trans h)]
 exact le_antisymm (kDy hi (le_refl t)).1 (kDy hi (le_refl t)).2
variable{s δ lo j t₀ t₁:ℕ}{P₀ P₁:Point}
def akE(p:ℚ)(x y:ℕ):ℚ:=mix p (4*x) (4*y)
theorem kDu{i:ℕ}(hi:i≤4)(x y:ℕ):
  akE ((i:ℚ)/4) x y=(kBo i x y:ℚ):=(kBp hi x y).symm
theorem kDw{p:ℚ}(h:t₀≤t₁)(hs:t₁≤ s)(hd:t₁≤δ∨δ≤t₀)
  (hc:kvw (atTime t₀ t₁ s δ lo j P₀ P₁)=true)(hp:0≤p)(hp':p≤1):
  0≤kDv 400000000 680000 (200*400000000^2*(4*δ)) lo j
   (akE p t₀ t₁) (akE p P₀.x P₁.x) (akE p P₀.y P₁.y)
   (akE p P₀.D P₁.D) (akE p (min t₀ δ) (min t₁ δ)):=by
 refine kBj (F:=fun p=>kDv 400000000 680000 (200*400000000^2*(4*δ)) lo j
  (akE p t₀ t₁) (akE p P₀.x P₁.x) (akE p P₀.y P₁.y)
  (akE p P₀.D P₁.D) (akE p (min t₀ δ) (min t₁ δ)))
  hc (dFc ..) ?_ hp hp'
 intro i hi
 simp only[atTime,if_pos hs,kBl,kDv,kDu hi,
  min_eq_left ((kDy hi h).2.trans (Nat.mul_le_mul_left 4 hs)),kDx hi h hd]
 push_cast
<;>ring
theorem kDt{p:ℚ}(h:t₀<t₁)(hs:s≤t₀)(hd:δ≤ s)
  (hc:kvw (atTime t₀ t₁ s δ lo j P₀ P₁)=true)(hp:0≤p)(hp':p≤1):
  0≤kDs 400000000 680000 (4*s+680000) (4*δ+680000)
   (200*400000000^2*(4*δ)) (lo*(4*s)*(4*δ)) j
   (akE p t₀ t₁) (akE p P₀.x P₁.x) (akE p P₀.y P₁.y) (akE p P₀.D P₁.D):=by
 refine kBj (F:=fun p=>kDs 400000000 680000 (4*s+680000) (4*δ+680000)
  (200*400000000^2*(4*δ)) (lo*(4*s)*(4*δ)) j
  (akE p t₀ t₁) (akE p P₀.x P₁.x) (akE p P₀.y P₁.y) (akE p P₀.D P₁.D))
  hc (kDr ..) ?_ hp hp'
 intro i hi
 have h₀:=(kDy hi h.le).1
 simp only[atTime,if_neg (not_le_of_gt (hs.trans_lt h)),kBk,kDs,kDu hi,
  min_eq_right ((Nat.mul_le_mul_left 4 hs).trans h₀),
  min_eq_right ((Nat.mul_le_mul_left 4 (hd.trans hs)).trans h₀)]
 push_cast
<;>ring
end ahk.hJ4.aB3
end
section
namespace ahk.hJ4.aB3
variable{s δ lo j t₀ t₁:ℕ}{P₀ P₁:Point}{p u:ℚ}
theorem kFa(p:ℚ)(x y:ℕ):
  akE p x y=400000000*mix p (kvO x) (kvO y):=by
 unfold akE mix kvO
 ring
theorem kvI{j k:ℕ}(h:j≤k):kvO j≤kvO k:=by
 unfold kvO
 gcongr
theorem kvB
  (hs:t₁≤ s)(hd':t₁≤δ∨δ≤t₀)(hd:0<δ)
  (hu₀:kvO t₀<u)(hu₁:u≤kvO t₁)
  (hp:0≤p)(hp':p≤1)(he:mix p (kvO t₀) (kvO t₁)=u)
  (hc:kvw (atTime t₀ t₁ s δ lo j P₀ P₁)=true):
  gate u (kvO s) (kvO δ) (170000/100000000) ((lo:ℚ)/200) ((j:ℚ)/672)
   (mix p (kvO P₀.D) (kvO P₁.D)) (mix p (kvO P₀.x) (kvO P₁.x))
   (mix p (kvO P₀.y) (kvO P₁.y)):=by
 have h01:t₀<t₁:=lt_of_not_ge fun h=>(not_lt_of_ge (hu₁.trans (kvI h))) hu₀
 have hu:0<u:=lt_of_le_of_lt (by unfold kvO;positivity) hu₀
 have hus:=hu₁.trans (kvI hs)
 have h₄:mix p (kvO (min t₀ δ)) (kvO (min t₁ δ))=min u (kvO δ):=by
  rcases hd' with hd'|hd'
  · rw[min_eq_left (h01.le.trans hd'),min_eq_left hd',
     min_eq_left (hu₁.trans (kvI hd')),he]
  rw[min_eq_right hd',min_eq_right (hd'.trans h01.le),
   min_eq_right ((kvI hd').trans hu₀.le)]
  unfold mix
  ring
 have hq:=kDw h01.le hs hd' hc hp hp'
 simp only[kDv,kFa,h₄,he] at hq
 have hα:1≤(kvO s+170000/100000000)/(u+170000/100000000):=
  (le_div_iff₀ (by positivity)).2 (by linarith)
 unfold gate
 dsimp only
 rw[min_eq_left hα,if_pos hus,min_eq_left hus]
 unfold kvO at hq ⊢
 have hdq:(0:ℚ)<δ:=by positivity
 field_simp
 linarith only[hq]
theorem kvy
  (hs:s≤t₀)(hds:δ≤ s)(hd:0<δ)
  (hu₀:kvO t₀<u)(hu₁:u≤kvO t₁)
  (hp:0≤p)(hp':p≤1)(he:mix p (kvO t₀) (kvO t₁)=u)
  (hc:kvw (atTime t₀ t₁ s δ lo j P₀ P₁)=true):
  gate u (kvO s) (kvO δ) (170000/100000000) ((lo:ℚ)/200) ((j:ℚ)/672)
   (mix p (kvO P₀.D) (kvO P₁.D)) (mix p (kvO P₀.x) (kvO P₁.x))
   (mix p (kvO P₀.y) (kvO P₁.y)):=by
 have h01:t₀<t₁:=lt_of_not_ge fun h=>(not_lt_of_ge (hu₁.trans (kvI h))) hu₀
 have hu:0<u:=lt_of_le_of_lt (by unfold kvO;positivity) hu₀
 have hus:=(kvI hs).trans_lt hu₀
 have hud:=(kvI hds).trans hus.le
 have hq:=kDt h01 hs hds hc hp hp'
 simp only[kDs,kFa,he] at hq
 have hα:(kvO s+170000/100000000)/(u+170000/100000000)≤1:=
  (div_le_iff₀ (by positivity)).2 (by linarith)
 unfold gate
 dsimp only
 rw[min_eq_right hα,if_neg (not_le_of_gt hus),min_eq_right hus.le,min_eq_right hud]
 unfold kvO at hq ⊢
 have hdq:(0:ℚ)<δ:=by positivity
 field_simp
 by_contra! hgt
 linarith only[hq,mul_lt_mul_of_pos_right hgt hdq]
end ahk.hJ4.aB3
end
section
namespace ahk.hJ4
private theorem aaE{r α β γ α₀ β₀ γ₀ X₀ Y₀ Z₀:ℚ}
  (hr:0≤r)(hx:0≤X₀)(hy:0≤Y₀)(hz:0≤Z₀)(hx':X₀≤r)
  (hy':Y₀≤X₀^2)(hz':X₀*Z₀≤Y₀^2)(hz'':Z₀≤Y₀)
  (ha:0≤α)(hb:0≤β)(hg:0≤γ)
  (ha':α≤α₀)(hb':β≤β₀)(hg':γ≤γ₀):
  r-(1-α*r)*X₀-α*(1-β*r)*Y₀-α*β*(1-γ*r)*Z₀ ≤
   r-(1-α₀*r)*X₀-α₀*(1-β₀*r)*Y₀-α₀*β₀*(1-γ₀*r)*Z₀:=by
 have hp:Y₀≤r*X₀:=by
  linarith only[hy',mul_le_mul_of_nonneg_right hx' hx]
 have hq:Z₀≤r*Y₀:=by
  by_cases h:X₀=0
  · linarith only[h ▸ hy',hz'',mul_nonneg hr hy]
  have hx0:0<X₀:=lt_of_le_of_ne hx (Ne.symm h)
  by_contra! hgt
  linarith only[hz',mul_le_mul_of_nonneg_right hp hy,mul_lt_mul_of_pos_left hgt hx0]
 have h2:=mul_le_mul ha' hb' hb (ha.trans ha')
 have h3:=mul_le_mul h2 hg' hg ((mul_nonneg ha hb).trans h2)
 linarith only[mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr hp),
  mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hq),
  mul_le_mul_of_nonneg_right h3 (mul_nonneg hr hz)]
variable{u u₀ s δ b Q Q₀ r v z v₀ z₀ a T Δ:ℚ}
private theorem kFg{X₀ Y₀ Z₀:ℚ}
  (hc:hJC u s δ b Q r X₀ Y₀ Z₀)
  (hu₀:0<u₀)(hu:u₀≤u)(hs:0<s)(hd:0<δ)(hds:δ≤ s)
  (hb:0≤b)(hq₀:0≤Q₀)(hq:Q₀≤Q)(hr:0≤r)(hx':X₀≤r):
  hJC u₀ s δ b Q₀ r X₀ Y₀ Z₀:=by
 obtain⟨hx,hy,hz,hz'',hy',hz',h⟩:=hc
 refine⟨hx,hy,hz,hz'',hy',hz',?_⟩
 have hu':=hu₀.trans_le hu
 have den:u₀+b≤u+b:=by linarith
 have ha:min 1 ((s+b)/(u+b))≤ min 1 ((s+b)/(u₀+b)):=by
  gcongr
 have hg:b/(u+b)≤b/(u₀+b):=by gcongr
 have hβ:(if u≤ s then (1:ℚ) else (δ+b)/(u+b)) ≤
   (if u₀≤ s then 1 else (δ+b)/(u₀+b)):=by
  split_ifs with h₁ h₂ h₃
  · exact le_rfl
  · linarith
  · apply(div_le_iff₀ (by positivity:0<u+b)).mpr
    linarith
  · gcongr
 have hc':=aaE hr hx hy hz hx' hy' hz' hz'' (by positivity)
  (by split<;>positivity) (by positivity) ha hβ hg
 have hq':=hq₀.trans hq
 refine LE.le.trans ?_ (h.trans hc')
 gcongr
theorem weaken(hc:hJ4 u s δ b Q r v z a T Δ)
  (hu₀:0<u₀)(hu:u₀≤u)(hs:0<s)(hd:0<δ)(hds:δ≤ s)
  (hb:0≤b)(hq₀:0≤Q₀)(hq:Q₀≤Q)(hr:0≤r)(hz:v₀-z₀≤v-z):
  hJ4 u₀ s δ b Q₀ r v₀ z₀ a T Δ:=by
 rcases hc with h|⟨X₀,Y₀,Z₀,U,V,D,hp,hU,hUr,hV,hVu,hD,hDU,he,he',hZ,hΔ,hv⟩
 · exact Or.inl h
 have hX:X₀≤r:=by linarith only[hUr,he']
 refine Or.inr ⟨X₀,Y₀,Z₀,U,V,D,kFg hp hu₀ hu hs hd hds hb hq₀ hq hr hX,
  hU,hUr,hV,hVu,hD,hDU,he,he',hZ,hΔ,?_⟩
 refine LE.le.trans ?_ hv
 exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (by linarith only[hz])) _
theorem acv(hc:hJ4 u s δ b Q r v z a T Δ)
  (hu:0<u)(hs:0<s)(hd:0<δ)(hds:δ≤ s)
  (hb:0≤b)(hr:0≤r)(hR:r≤1)(hT:0<T)
  (h:r≤Q*u*min u s*min u δ/δ∨a*r≤v-z∧T≤a):
  Δ≤0:=by
 rcases hc with h|⟨X₀,Y₀,Z₀,U,V,D,hp,hU,_,hV,_,_,_,he,_,hZ,_,hv⟩
 · exact h
 rcases h with h|⟨h₁,h₂⟩
 · by_contra! hΔ
   have hg:gate u s δ b Q r 0 0 0:=by simpa[gate] using h
   have hX:=kEV hp hu hs hd hds hb hr hR hg le_rfl
    (by norm_num) (by linarith only[hZ,hΔ])
   linarith only[hX,hU,he]
 have hL:T*U≤ max 0 (v-z-a*(r-U)):=
  le_max_of_le_right (by linarith only[h₁,mul_le_mul_of_nonneg_right h₂ hU.le])
 linarith only[pow_le_pow_left₀ (mul_pos hT hU).le hL 2,hv,mul_pos (pow_pos hT 2) hV]
end ahk.hJ4
end
section
namespace ahk.hJ4
structure kvQ where
 s:ℕ
 δ:ℕ
 lo:ℕ
 z:ℕ
 a:ℕ
 T:ℕ
namespace kvQ
variable{p:kvQ}{u l m c:ℕ}{L:ℕ→ℚ}
def amg(p:kvQ):Prop:=0<p.δ∧p.δ≤p.s∧0<p.T
def kDa(p:kvQ)(u:ℕ)(L:ℕ→ℚ):=
 ∀i<(672:ℕ),hJ4 (kvO u) (kvO p.s) (kvO p.δ) (170000/100000000)
  (p.lo/200) (1-(i:ℚ)/672) (kvO (u+215000)) (kvO p.z) (kvO p.a) (kvO p.T)
  (L i-L (i+1))
def Zero(p:kvQ)(u m:ℕ):Prop:=
 m*(200*100000000^2*p.δ)≤672*(p.lo*u*min u p.s*min u p.δ) ∨
 (p.a*m+672*p.z≤672*(u+215000)∧p.T≤p.a)
instance:Decidable (p.Zero u m):=by unfold Zero;infer_instance
theorem drop(h:p.amg)(hu:0<u)(hm:m≤672)(hl:p.kDa u L)
  (hz:p.Zero u m):L (672-m)≤L 672:=by
 rcases h with ⟨hd,hs,ht⟩
 have hδ:(0:ℚ)<kvO p.δ:=by unfold kvO;positivity
 have hds:kvO p.δ≤kvO p.s:=by unfold kvO;gcongr
 induction m with
 | zero=>simp
 | succ k ih=>
  have hzero:p.Zero u k:=by
   rcases hz with h|⟨h,g⟩
   · exact Or.inl ((Nat.mul_le_mul_right _ (Nat.le_succ k)).trans h)
   · exact Or.inr ⟨(Nat.add_le_add_right (Nat.mul_le_mul_left p.a (Nat.le_succ k)) _).trans h,g⟩
  apply le_trans _ (ih (by omega) hzero)
  have hq:=hl (672-(k+1)) (by omega)
  rw[show 672-(k+1)+1=672-k by omega,
   show 1-((672-(k+1):ℕ):ℚ)/672=((k:ℚ)+1)/672 by
    rw[Nat.cast_sub hm];push_cast;ring] at hq
  have he:(k:ℚ)+1≤672:=by exact_mod_cast hm
  apply sub_nonpos.mp (hq.acv (by unfold kvO;positivity) (hδ.trans_le hds)
   hδ hds (by norm_num) (by positivity) (by linarith) (by unfold kvO;positivity) _)
  rcases hz with h|⟨h,g⟩
  · left
    have hq':=(Nat.cast_le (α:=ℚ)).mpr h
    unfold kvO
    rw[min_div_div_right (by norm_num:(0:ℚ)≤100000000),
     min_div_div_right (by norm_num:(0:ℚ)≤100000000)]
    push_cast at hq'
    have hd':(0:ℚ)<p.δ:=by positivity
    field_simp
    linarith only[hq']
  · right
    have hq':=(Nat.cast_le (α:=ℚ)).mpr h
    push_cast at hq'
    unfold kvO
    push_cast
    exact⟨by linarith only[hq'],by gcongr⟩
def kER(f:Segment)(l m:ℕ):ℕ:=
 (m-l)*(f.left.D+f.right.D)
def charge(c:ℕ):ℚ:=4*(103/69200)*(c:ℚ)/(2*100000000)
def test(p:kvQ)(u:ℕ):List (ℕ×Segment)→ℕ→ℕ→Bool
 | [],m,_=>decide (p.Zero u m)
 | (l,f) :: fs,m,c=>
  decide (l< m∧kER f l m≤c) &&
   f.good u p.s p.δ p.lo p.z p.a p.T l m &&
   test p u fs l (c-kER f l m)
theorem upper(h:p.amg)(hu:0<u)(hm:m≤672)(hl:p.kDa u L)
  {fs:List (ℕ×Segment)}(hc:p.test u fs m c=true):
  L (672-m)≤L 672+charge c:=by
 induction fs generalizing m c with
 | nil=>
  rw[test,decide_eq_true_eq] at hc
  exact(drop h hu hm hl hc).trans (le_add_of_nonneg_right (by unfold charge;positivity))
 | cons e fs ih=>
  obtain⟨l,f⟩:=e
  rw[test,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain⟨⟨⟨hlm,hc⟩,hg⟩,hr⟩:=hc
  have hb:=ih (hlm.le.trans hm) hr
  obtain⟨hd,hs,ht⟩:=h
  have hδ:(0:ℚ)<kvO p.δ:=by unfold kvO;positivity
  have hds:kvO p.δ≤kvO p.s:=by unfold kvO;gcongr
  have hp:=Segment.sound hu (hd.trans_le hs) hd ht hlm hg
  have hh:=hp.sum hl (by unfold kvO;positivity) (hδ.trans_le hds) hδ hds
   (by norm_num) (by unfold kvO;positivity) hlm hm rfl rfl
  unfold charge at hb ⊢
  rw[Nat.cast_sub hc] at hb
  unfold kER at hb
  rw[Nat.cast_mul,Nat.cast_sub hlm.le,Nat.cast_add] at hb
  unfold kvO at hh
  linarith only[hb,hh]
end kvQ
end ahk.hJ4
end
section
namespace ahk.hJ4.aB3
def shape(f:aB3):Segment:=
 ⟨f.A,f.B,f.C,f.w,f.ρ,f.kvz,f.kvJ⟩
def free(f:aB3)(l m:ℕ):Prop:=
 100000000*(l+1)≤672*f.kvz.x∧100000000*m≤672*f.kvJ.x ∧
  100000000*(l+1)≤672*f.kvA.x∧100000000*m≤672*f.kvK.x
def ordered(f:aB3):Prop:=
 (f.kvz.x≤f.kvJ.x∧f.kvz.y≤f.kvJ.y∧f.kvz.D≤f.kvJ.D) ∧
 (f.kvA.x≤f.kvK.x∧f.kvA.y≤f.kvK.y∧f.kvA.D≤f.kvK.D)
variable{f:aB3}{u p:ℚ}{t₀ t₁ s δ lo z a T l m j k:ℕ}
instance:Decidable (free f l m):=by unfold free;infer_instance
instance:Decidable (ordered f):=by unfold ordered;infer_instance
def good(f:aB3)(t₀ t₁ s δ lo z a T l m:ℕ):Bool:=
 decide (δ≤ s∧0<f.A∧0<f.B∧0<f.C∧f.ρ≤100000000) &&
  f.shape.kvL f.kvz t₀ z a T (l+1) && f.shape.kvL f.kvA t₁ z a T (l+1) &&
  f.shape.kvL f.kvJ t₀ z a T m && f.shape.kvL f.kvK t₁ z a T m &&
  (decide (f.free l m) ||
   (decide (((t₁≤ s∧(t₁≤δ∨δ≤t₀))∨s≤t₀)∧f.ordered) &&
    kvw (atTime t₀ t₁ s δ lo (l+1) f.kvz f.kvA) &&
    kvw (atTime t₀ t₁ s δ lo m f.kvJ f.kvK)))
def θ(u:ℚ)(t₀ t₁:ℕ):=(u-kvO t₀)/(kvO t₁-kvO t₀)
def aax(p:ℚ)(x y:ℕ):=mix p (kvO x) (kvO y)
private theorem kvM{R S d e A B C ρ w r a z K t:ℚ}
  (hp:0≤p)(hp':p≤1)(he:mix p R S=u)
  {x y:ℚ}
  (h₀:plane r (a/t) ((R+215000/100000000-z)/t) x A B C ρ w K≤d)
  (h₁:plane r (a/t) ((S+215000/100000000-z)/t) y A B C ρ w K≤e):
  plane r (a/t) ((u+215000/100000000-z)/t) (mix p x y) A B C ρ w K≤ mix p d e:=by
 subst u
 have ht:=kvC hp hp' h₀ h₁
 unfold mix plane at ht ⊢
 simp only[div_eq_mul_inv] at ht ⊢
 linarith only[ht]
private theorem kvP(v:ℕ):kvO (v+215000)=kvO v+215000/100000000:=by
 unfold kvO
 push_cast
 ring
private theorem kvH{P₀ P₁:Point}
  (h:0<f.A∧0<f.B∧0<f.C∧f.ρ≤100000000)
  (ht:0<T)(hp:0≤p)(hp':p≤1)(he:mix p (kvO t₀) (kvO t₁)=u)
  (hl:f.shape.kvL P₀ t₀ z a T j=true)(hr:f.shape.kvL P₁ t₁ z a T j=true)
  (hc:(j:ℚ)/672≤aax p P₀.x P₁.x∨gate u (kvO s) (kvO δ)
   (170000/100000000) ((lo:ℚ)/200) ((j:ℚ)/672) (aax p P₀.D P₁.D)
   (aax p P₀.x P₁.x) (aax p P₀.y P₁.y)):
  kvv u (kvO s) (kvO δ) (170000/100000000) ((lo:ℚ)/200)
   ((j:ℚ)/672) (u+215000/100000000) (kvO z) (kvO a) (kvO T)
   (aax p P₀.D P₁.D) (aax p P₀.x P₁.x) (aax p P₀.y P₁.y)
   f.A f.B f.C (kvO f.ρ) (kvO f.w) (mix p P₀.d P₁.d):=by
 simp only[Segment.kvL,Bool.and_eq_true,decide_eq_true_eq] at hl hr
 obtain⟨⟨⟨hy₀,hD₀⟩,h00⟩,h01⟩:=hl
 obtain⟨⟨⟨hy₁,hD₁⟩,h10⟩,h11⟩:=hr
 obtain⟨ha,hb,hc',hρ⟩:=h
 have nn (i:ℕ):0≤kvO i:=by unfold kvO;positivity
 have hρ':f.shape.ρ≤100000000:=hρ
 refine⟨kvD hp hp' (nn _) (nn _),kvD hp hp' (nn _) (nn _),
  kvF hp hp' (nn _) (nn _) (nn _) (nn _) ?_ ?_,hc,
  by positivity,by positivity,by positivity,nn _,?_,nn _,?_,?_,
  kvE hp hp' (by positivity) (by positivity) ?_ ?_⟩
 · have hq:=(Nat.cast_le (α:=ℚ)).mpr hy₀
   push_cast at hq
   unfold kvO
   linarith only[hq]
 · have hq:=(Nat.cast_le (α:=ℚ)).mpr hy₁
   push_cast at hq
   unfold kvO
   linarith only[hq]
 · have hq:=(Nat.cast_le (α:=ℚ)).mpr hρ
   push_cast at hq
   unfold kvO
   linarith only[hq]
 · have hl:=Segment.kvG ht hρ' h00
   have hr:=Segment.kvG ht hρ' h10
   rw[kvP,Nat.cast_zero,zero_div] at hl hr
   exact kvM hp hp' he hl hr
 · have hl:=Segment.kvG ht hρ' h01
   have hr:=Segment.kvG ht hρ' h11
   rw[kvP] at hl hr
   exact kvM hp hp' he hl hr
 · change P₀.d^3*100000000≤108*f.A*f.B*f.C*P₀.D at hD₀
   have hq:=(Nat.cast_le (α:=ℚ)).mpr hD₀
   push_cast at hq
   unfold kvO
   linarith only[hq]
 · change P₁.d^3*100000000≤108*f.A*f.B*f.C*P₁.D at hD₁
   have hq:=(Nat.cast_le (α:=ℚ)).mpr hD₁
   push_cast at hq
   unfold kvO
   linarith only[hq]
theorem kvN(hu₀:kvO t₀<u)(hu₁:u≤kvO t₁):
  0≤θ u t₀ t₁∧θ u t₀ t₁≤1∧mix (θ u t₀ t₁) (kvO t₀) (kvO t₁)=u:=by
 have h:=sub_pos.mpr (hu₀.trans_le hu₁)
 refine⟨div_nonneg (sub_nonneg.mpr hu₀.le) h.le,(div_le_iff₀ h).2 (by linarith),?_⟩
 unfold mix θ
 field_simp
 ring
theorem sound(hu₀:kvO t₀<u)(hu₁:u≤kvO t₁)
  (hs:0<s)(hd:0<δ)(ht:0<T)(hl:l< m)
  (hf:f.good t₀ t₁ s δ lo z a T l m=true):
  let p:=θ u t₀ t₁
  Span u (kvO s) (kvO δ) (170000/100000000) ((lo:ℚ)/200)
   (u+215000/100000000) (kvO z) (kvO a) (kvO T)
   (((l:ℚ)+1)/672) ((m:ℚ)/672)
   (aax p f.kvz.D f.kvA.D) (aax p f.kvJ.D f.kvK.D)
   (aax p f.kvz.x f.kvA.x) (aax p f.kvJ.x f.kvK.x)
   (aax p f.kvz.y f.kvA.y) (aax p f.kvJ.y f.kvK.y)
   (mix p f.kvz.d f.kvA.d) (mix p f.kvJ.d f.kvK.d)
   f.A f.B f.C (kvO f.ρ) (kvO f.w):=by
 simp only[good,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hf
 obtain⟨⟨⟨⟨⟨⟨hds,h⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,br⟩:=hf
 obtain⟨hp,hp',he⟩:=kvN hu₀ hu₁
 let p:=θ u t₀ t₁
 have hg {P₀ P₁:Point} {j:ℕ} (hreg:(t₁≤ s∧(t₁≤δ∨δ≤t₀))∨s≤t₀)
   (hc:kvw (atTime t₀ t₁ s δ lo j P₀ P₁)=true):
   gate u (kvO s) (kvO δ) (170000/100000000) ((lo:ℚ)/200) ((j:ℚ)/672)
    (aax p P₀.D P₁.D) (aax p P₀.x P₁.x) (aax p P₀.y P₁.y):=by
  rcases hreg with ⟨ha,hb⟩|ha
  · exact kvB ha hb hd hu₀ hu₁ hp hp' he hc
  exact kvy ha hds hd hu₀ hu₁ hp hp' he hc
 have hf' {P₀ P₁:Point} {j:ℕ} (ha:100000000*j≤672*P₀.x)
   (hb:100000000*j≤672*P₁.x):(j:ℚ)/672≤aax p P₀.x P₁.x:=by
  have hw:=kvC hp hp' (Segment.kvx ha) (Segment.kvx hb)
  unfold mix at hw
  unfold aax mix
  unfold p
  linarith only[hw]
 dsimp only
 rw[←Nat.cast_one (R:=ℚ),←Nat.cast_add]
 refine⟨kvH h ht hp hp' he h₀ h₁ ?_,kvH h ht hp hp' he h₂ h₃ ?_,
  ?_,kvD hp hp' (by positivity) (by positivity),
  kvD hp hp' (by positivity) (by positivity),?_⟩
 · rcases br with ⟨hL,_,hR,_⟩|⟨⟨⟨hreg,_⟩,hc⟩,_⟩
   · exact Or.inl (hf' hL hR)
   exact Or.inr (hg hreg hc)
 · rcases br with ⟨_,hL,_,hR⟩|⟨⟨⟨hreg,_⟩,_⟩,hc⟩
   · exact Or.inl (hf' hL hR)
   exact Or.inr (hg hreg hc)
 · gcongr
   omega
 rcases br with ⟨hL,hM,hR,hN⟩|⟨⟨⟨hreg,hw⟩,hc⟩,hc'⟩
 · exact Or.inl ⟨hf' hL hR,hf' hM hN⟩
 refine Or.inr ⟨hg hreg hc,hg hreg hc',?_⟩
 obtain⟨⟨hxl,hyl,hDl⟩,⟨hxr,hyr,hDr⟩⟩:=hw
 dsimp only
 have hu:0<u:=lt_of_le_of_lt (by unfold kvO;positivity) hu₀
 have hh:0≤(if u≤kvO s then (1:ℚ)
   else (kvO δ+170000/100000000)/(u+170000/100000000)):=by
  split
  · norm_num
  unfold kvO
  positivity
 exact add_le_add (add_le_add (kvC hp hp' (kvI hxl) (kvI hxr))
  (mul_le_mul_of_nonneg_left (kvC hp hp' (kvI hyl) (kvI hyr)) hh))
  (mul_le_mul_of_nonneg_left (kvC hp hp' (kvI hDl) (kvI hDr))
   (mul_nonneg hh (by positivity)))
end ahk.hJ4.aB3
end
section
namespace ahk.hJ4
open Finset
variable{m:ℚ}{tab:aeP m}{x y a b c d:ℚ}
def kB2(tab:aeP m)(x c:ℚ):Prop:=
 ∀w:ℚ,0≤w →
  ∑i∈range tab.n,min w (tab.R i)≤(w*x+c)*tab.scale
namespace kB2
private theorem kCS(w r R:ℚ):
  min w R≤ min (min w r) R+(w-min w r)*(if r<R then 1 else 0):=by
 by_cases h:r<R
 · rw[if_pos h,min_eq_left ((min_le_right w r).trans h.le),mul_one]
   linarith only[min_le_left w R]
 rw[if_neg h,mul_zero,add_zero,min_assoc,min_eq_right (le_of_not_gt h)]
theorem step(h:kB2 tab y c)(hxy:x≤y)(ha:0≤a)
  (hw:tab.hHt a x):kB2 tab x (c+(y-x)*a):=by
 intro w hw'
 have hs:=kCT tab.pos hw.1 hw.2
 have hd:=sub_nonneg.mpr (min_le_left w a)
 have hp:=h (min w a) (le_min hw' ha)
 calc
  _≤ ∑i∈range tab.n,(min (min w a) (tab.R i) +
    (w-min w a)*(if a<tab.R i then 1 else 0)):=
   sum_le_sum fun i _=>kCS w a (tab.R i)
  _≤(min w a*y+c)*tab.scale+(w-min w a)*(x*tab.scale):=by
   rw[sum_add_distrib,←mul_sum]
   exact add_le_add hp (mul_le_mul_of_nonneg_left hs hd)
  _≤_:=by
   have hy:=mul_le_mul_of_nonneg_right (min_le_right w a)
    (mul_nonneg (sub_nonneg.mpr hxy) tab.pos.le)
   linarith only[hy]
theorem terminal(hw:tab.hHt 0 x):kB2 tab x 0:=by
 intro w h
 have hs:=kCT tab.pos hw.1 hw.2
 calc
  _≤ ∑i∈range tab.n,w*(if 0<tab.R i then 1 else 0):=by
   refine sum_le_sum ?_
   intro i hi
   split
   · rw[mul_one];exact min_le_left _ _
   rw[mul_zero]
   exact(min_le_right _ _).trans (le_of_not_gt (by assumption))
  _=w*∑i∈range tab.n,(if 0<tab.R i then 1 else 0):=(mul_sum ..).symm
  _≤w*(x*tab.scale):=mul_le_mul_of_nonneg_left hs h
  _=_:=by simp[mul_assoc]
theorem total(h:kB2 tab x c):m≤x+c:=by
 have hg:m*tab.scale≤(1*x+c)*tab.scale:=by
  refine le_trans tab.total (le_trans ?_ (h 1 (by norm_num)))
  exact sum_le_sum fun i hi=>le_min (tab.upper i (mem_range.mp hi)) le_rfl
 simpa using le_of_mul_le_mul_right hg tab.pos
theorem mono(h:kB2 tab x c)(hcd:c≤d):kB2 tab x d:=by
 intro w hw
 exact(h w hw).trans (mul_le_mul_of_nonneg_right (by gcongr) tab.pos.le)
theorem line(h:kB2 tab y c)(hxy:x≤y)
  (ha:0≤a)(hb:0≤b)
  (hw:∀t:ℚ,0≤t→t<1→tab.hHt (mix t a b) (mix t x y)):
  kB2 tab x (c+(y-x)*(1000001*a+999999*b)/2000000):=by
 let dx:=(y-x)/1000000
 let da:=(b-a)/1000000
 have hx:0≤dx:=by unfold dx;linarith only[hxy]
 have aux (k:ℕ) (hk:k≤1000000):
   kB2 tab (y-k*dx) (c+dx*(k*b-k*(k+1)*da/2)):=by
  induction k with
  | zero=>simpa using h
  | succ k ih=>
   specialize ih (by omega)
   have hle:(k:ℚ)+1≤1000000:=by exact_mod_cast hk
   let t:ℚ:=1-((k:ℚ)+1)/1000000
   have h₀:0≤t:=by unfold t;linarith only[hle]
   have h₁:t<1:=by unfold t;linarith only[Nat.cast_nonneg (α:=ℚ) k]
   have hw':=hw t h₀ h₁
   rw[show mix t x y=y-((k:ℚ)+1)*dx by unfold mix t dx;ring] at hw'
   have hr:0≤ mix t a b:=
    add_nonneg (mul_nonneg (sub_nonneg.mpr h₁.le) ha) (mul_nonneg h₀ hb)
   have ht:=ih.step (by linarith only[hx]) hr hw'
   push_cast
   convert ht using 1
   unfold mix t da
   ring
 have hh:=aux 1000000 le_rfl
 push_cast at hh
 unfold da dx at hh
 convert hh using 1<;>ring
end kB2
end ahk.hJ4
end
section
namespace ahk.hJ4.kvQ
variable{p:kvQ}{t₀ t₁ m c d:ℕ}{u:ℚ}{L:ℕ→ℚ}
def kDb(p:kvQ)(u:ℚ)(L:ℕ→ℚ):=
 ∀i<(672:ℕ),hJ4 u (kvO p.s) (kvO p.δ) (170000/100000000)
  (p.lo/200) (1-(i:ℚ)/672) (u+215000/100000000) (kvO p.z) (kvO p.a) (kvO p.T)
  (L i-L (i+1))
def fee(f:aB3)(l m:ℕ):=
 (m-l)*(f.kvz.D+f.kvJ.D)
def fee'(f:aB3)(l m:ℕ):=
 (m-l)*(f.kvA.D+f.kvK.D)
def fits(p:kvQ)(t₀ t₁:ℕ):List (ℕ×aB3)→ℕ→ℕ→ℕ→Bool
 | [],m,_,_=>decide (m=0∨0<t₀∧p.Zero t₀ m)
 | (l,f) :: fs,m,c,d=>
  decide (l< m∧fee f l m≤c∧fee' f l m≤d) &&
   f.good t₀ t₁ p.s p.δ p.lo p.z p.a p.T l m &&
   fits p t₀ t₁ fs l (c-fee f l m) (d-fee' f l m)
def kDd(u:ℚ)(t₀ t₁:ℕ):=
 (u-kvO t₀)/(kvO t₁-kvO t₀)
theorem kEt(hu:kvO t₀<u)(hu':u≤kvO t₁):
  0≤kDd u t₀ t₁∧kDd u t₀ t₁≤1:=by
 have h:=sub_pos.mpr (hu.trans_le hu')
 unfold kDd
 exact⟨div_nonneg (sub_nonneg.mpr hu.le) h.le,(div_le_one h).mpr (by linarith only[hu'])⟩
theorem kDb.narrow(hl:p.kDb u L)(h:p.amg)(ht:0<t₀)(hu:kvO t₀<u):
  p.kDa t₀ L:=by
 rcases h with ⟨hd,hs,ht'⟩
 have hδ:(0:ℚ)<kvO p.δ:=by unfold kvO;positivity
 have hds:kvO p.δ≤kvO p.s:=by unfold kvO;gcongr
 intro i hi
 have hi':(i:ℚ)<672:=by exact_mod_cast hi
 apply(hl i hi).weaken (by unfold kvO;positivity) hu.le (hδ.trans_le hds) hδ hds
  (by norm_num) (by positivity) le_rfl (by linarith only[hi'])
 unfold kvO at hu ⊢
 push_cast
 linarith only[hu]
theorem kDc(h:p.amg)(hu:kvO t₀<u)(hu':u≤kvO t₁)
  (hm:m≤672)(hl:p.kDb u L)
  {fs:List (ℕ×aB3)}(hc:p.fits t₀ t₁ fs m c d=true):
  L (672-m)≤L 672+mix (kDd u t₀ t₁) (charge c) (charge d):=by
 induction fs generalizing m c d with
 | nil=>
  rw[fits,decide_eq_true_eq] at hc
  have hlo:L (672-m)≤L 672:=by
   rcases hc with rfl | ⟨ht,hz⟩
   · simp
   exact drop h ht hm (hl.narrow h ht hu) hz
  rcases kEt hu hu' with ⟨ha,hb⟩
  exact hlo.trans (le_add_of_nonneg_right (add_nonneg
   (mul_nonneg (sub_nonneg.mpr hb) (by unfold charge;positivity))
   (mul_nonneg ha (by unfold charge;positivity))))
 | cons e fs ih=>
  obtain⟨l,f⟩:=e
  rw[fits,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain⟨⟨⟨hlm,hc,hc'⟩,hg⟩,hr⟩:=hc
  have hb:=ih (hlm.le.trans hm) hr
  obtain⟨hd,hs,ht⟩:=h
  have hδ:(0:ℚ)<kvO p.δ:=by unfold kvO;positivity
  have hds:kvO p.δ≤kvO p.s:=by unfold kvO;gcongr
  have hp:=aB3.sound hu hu' (hd.trans_le hs) hd ht hlm hg
  have hpos:0<u:=lt_of_le_of_lt (by unfold kvO;positivity) hu
  have hh:=hp.sum hl hpos (hδ.trans_le hds) hδ hds (by norm_num)
   (by unfold kvO;positivity) hlm hm rfl rfl
  unfold charge at hb ⊢
  rw[Nat.cast_sub hc,Nat.cast_sub hc'] at hb
  unfold fee fee' at hb
  push_cast [Nat.cast_sub hlm.le] at hb
  unfold kDd mix kvO at hb ⊢
  unfold aB3.aax aB3.θ mix kvO at hh
  linarith only[hb,hh]
end ahk.hJ4.kvQ
end
section
namespace ahk.hJ4.kvQ
variable{p:kvQ}{m:ℚ}{tab:aeP m}{u:ℚ}
 {t t₀ t₁ c d:ℕ}
def kCc(t:ℕ):ℚ:=kvO t+215000/100000000
def aCO(p:kvQ)(tab:aeP m):Prop:=
 ∀i<tab.n,0<tab.R i→ ∀u:ℚ,0<u →
  u+215000/100000000≤tab.level i →
   ∃L:ℕ→ℚ,L 0=tab.R i∧L 672=0∧p.kDb u L
theorem abd{Q w:ℚ}(h:p.amg)
  (hQ:(p.lo:ℚ)/200≤Q)(hw:w≤kvO p.z)
  (hJ:∀i<tab.n,0<tab.R i→215000/100000000<tab.level i →
   hJ3 (tab.R i) (tab.level i-215000/100000000) (kvO p.s) (kvO p.δ)
    (170000/100000000) Q (tab.level i) w (kvO p.a) (kvO p.T)):
  p.aCO tab:=by
 intro i hi hR u hu hv
 obtain⟨L,h₀,h₁,hl⟩:=hJ i hi hR (by linarith only[hu,hv])
 refine⟨L,h₀,h₁,?_⟩
 intro j hj
 obtain⟨hd,hs,ht⟩:=h
 have hδ:(0:ℚ)<kvO p.δ:=by unfold kvO;positivity
 have hds:kvO p.δ≤kvO p.s:=by unfold kvO;gcongr
 have hj':(j:ℚ)<672:=by exact_mod_cast hj
 exact(hl j hj).weaken hu (by linarith only[hv]) (hδ.trans_le hds) hδ hds
  (by norm_num) (by positivity) hQ (by linarith only[hj']) (by linarith only[hv,hw])
theorem aCO.empty(hs:p.aCO tab)(h:p.amg)(ht:0<t)
  (hz:p.Zero t 672):tab.hHt 0 (kCc t):=by
 refine⟨by unfold kCc kvO;positivity,?_⟩
 intro i hi hR
 by_contra! hh
 obtain⟨L,h₀,h₁,hl⟩:=hs i hi hR (kvO t) (by unfold kvO;positivity) hh.le
 have hst:p.kDa t L:=by
  unfold kDa
  rw[show kvO (t+215000)=kvO t+215000/100000000 by unfold kvO;push_cast;ring]
  exact hl
 have hb:=drop h ht le_rfl hst hz
 rw[Nat.sub_self,h₀,h₁] at hb
 exact(not_le_of_gt hR) hb
private theorem kDe(ht:t₀≤t₁):kvO t₀≤kvO t₁:=by
 unfold kvO
 gcongr
theorem aCO.width(hs:p.aCO tab)(h:p.amg)(ht:t₀<t₁)
  (hd:d≤c){fs:List (ℕ×aB3)}(hc:p.fits t₀ t₁ fs 672 c d=true)
  (r:ℚ)(hr:0≤r)(hr':r<1):
  tab.hHt (mix r (charge c) (charge d)) (mix r (kCc t₀) (kCc t₁)):=by
 have h₀:=sub_nonneg.mpr hr'.le
 refine⟨by unfold mix kCc kvO;positivity,?_⟩
 intro i hi hR
 by_contra! hh
 have hpos:0<tab.R i:=lt_of_le_of_lt (by unfold mix charge;positivity) hR
 let u:=min (tab.level i-215000/100000000) (kvO t₁)
 have ht':kvO t₀<kvO t₁:=by unfold kvO;gcongr
 have hdif:=sub_pos.mpr ht'
 have hm:kvO t₀+r*(kvO t₁-kvO t₀)<u:=by
  apply lt_min
  · unfold mix kCc at hh
    linarith only[hh]
  · linarith only[mul_lt_of_lt_one_left hdif hr']
 have hl:kvO t₀<u:=
  lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hr hdif.le)) hm
 have hl':0<u:=lt_of_le_of_lt (by unfold kvO;positivity) hl
 have hu:u+215000/100000000≤tab.level i:=
  le_sub_iff_add_le.mp (min_le_left _ _)
 obtain⟨L,hL,hL',hwork⟩:=hs i hi hpos u hl' hu
 have hh':=kDc h hl (min_le_right _ _) le_rfl hwork hc
 rw[Nat.sub_self,hL,hL',zero_add] at hh'
 have hθ:r≤kDd u t₀ t₁:=(le_div_iff₀ hdif).mpr (by linarith only[hm])
 have hcd:charge d≤charge c:=by unfold charge;gcongr
 unfold mix at hR hh'
 linarith only[hh',hR,mul_nonneg (sub_nonneg.mpr hθ) (sub_nonneg.mpr hcd)]
def den:ℕ:=2*69200*2000000*100000000
def area(t₀ t₁ c d:ℕ):ℕ:=
 412*(t₁-t₀)*(1000001*c+999999*d)
def integral(n:ℕ):ℚ:=(n:ℚ)/(100000000*den)
theorem aCO.advance(hs:p.aCO tab)(h:p.amg)(ht:t₀<t₁)
  (hd:d≤c){fs:List (ℕ×aB3)}(hc:p.fits t₀ t₁ fs 672 c d=true)
  {n:ℕ}(hp:kB2 tab (kCc t₁) (integral n)):
  kB2 tab (kCc t₀) (integral (area t₀ t₁ c d+n)):=by
 have hτ:kCc t₀≤kCc t₁:=by unfold kCc;exact add_le_add_left (kDe ht.le) _
 have hl:=hp.line hτ (by unfold charge;positivity) (by unfold charge;positivity)
  (hs.width h ht hd hc)
 convert hl using 1
 unfold integral area den kCc kvO charge
 push_cast [Nat.cast_sub ht.le]
 ring
end ahk.hJ4.kvQ
end
section
namespace ahk.hJ4
open ahk.Certificate
def kB6(s δ lo t w r w4:ℕ):Bool:=
 let S:=100000000
 decide (0<lo∧r≤w∧w^3≤S*r^2∧w≤S∧r<S ∧
  w4≤S∧w4^4≤S^3*r∧hKc S S δ 170000 lo 200 t w r ∧
  hKb S s δ 170000 lo 200 s w4)
end ahk.hJ4
end
section
namespace ahk.hJ4.kvQ
def digit(w j:ℕ):=(w >>> (32*j))%4294967296
def kB5(w j:ℕ):Point:=
 ⟨digit w j,digit w (j+1),digit w (j+2),digit w (j+3)⟩
def kB3(w:ℕ):ℕ×aB3:=
 (digit w 0,⟨digit w 1,digit w 2,digit w 3,digit w 4,digit w 5,
  kB5 w 6,kB5 w 10,kB5 w 14,kB5 w 18⟩)
def kB4:ℕ→ℕ→ List (ℕ×aB3)
 | 0,_=>[]
 | k+1,w=>kB3 (w%2^704) :: kB4 k (w >>> 704)
inductive hOb where
 | pre (w r w4:ℕ)
 | band (c d:ℕ) (data:List (ℕ×aB3))
def d4m(w:ℕ):hOb:=
 if digit w 1=0 then .pre (digit w 2) (digit w 3) (digit w 4)
 else .band ((w >>> 64)%2^64) ((w >>> 128)%2^64)
  (kB4 (digit w 1-1) (w >>> 192))
def kCb(p:kvQ):=p.s*95/100
def hOb.test(p:kvQ)(x y:ℕ):hOb→Bool
 | .pre w r w4=>decide (0<x∧x≤p.kCb) && kB6 p.kCb p.δ p.lo x w r w4
 | .band c d data=>decide (d≤c) && p.fits x y data 672 c d
def hOb.cost(x y:ℕ):hOb→ℕ
 | .pre _ r _=>(y-x)*r*(2*69200*2000000)
 | .band c d _=>area x y c d
def run(p:kvQ):List ℕ→ℕ→ℕ→ℕ→Bool
 | [],x,y,_=>decide (x=y)
 | w :: ws,x,y,n=>
  let z:=digit w 0
  let a:=(d4m w).cost x z
  decide (x<z∧a≤n) && (d4m w).test p x z && run p ws z y (n-a)
variable{p:kvQ}{m:ℚ}{tab:aeP m}{x y c n:ℕ}
def kBM(p:kvQ)(tab:aeP m):Prop:=
 ∀x w r w4:ℕ,0<x→x≤p.kCb→kB6 p.kCb p.δ p.lo x w r w4=true →
  tab.hHt (kvO r) (kCc x)
open ahk.Certificate
private theorem kB7{s g δ lo t w r w4:ℕ}{u Q R:ℚ}
  (ht:0<t)(hδ:0<δ)(hu:kvO t<u)(ht':t≤g)(hgs:g≤ s)(hδs:δ≤ s)
  (hq:(lo:ℚ)/200≤Q)(hr:0<R)
  (hb:∃P:j3K R,P.j3N u (kvO s) (kvO δ) (170000/100000000) Q)
  (hc:kB6 g δ lo t w r w4=true):R≤kvO r:=by
 simp only[kB6,decide_eq_true_eq] at hc
 obtain⟨hlo,hrw,hw3,hw,hi,hw4,hw4',hpre,hpost⟩:=hc
 have hs:=hδ.trans_le hδs
 have hh:kvO δ≤kvO s:=by unfold kvO;gcongr
 have htg:=ht'.trans hgs
 have h₀:kvO t≤kvO s:=by unfold kvO;gcongr
 have htq:0<kvO t:=by unfold kvO;positivity
 by_contra! hbad
 apply(not_le_of_gt hu)
 have hd:0<kvO δ:=by unfold kvO;positivity
 apply j3R (w:=kvO w4) (z:=kvO w) hb (htq.trans hu) (hd.trans_le hh) hd hh
  (by norm_num) (by positivity) hq (by unfold kvO;positivity) hbad
 refine⟨htq.le,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · have h:=(Nat.cast_le (α:=ℚ)).mpr hw4'
   push_cast at h
   unfold kvO
   linarith only[h]
 · have h:=(Nat.cast_le (α:=ℚ)).mpr hw3
   push_cast at h
   unfold kvO
   linarith only[h]
 · unfold kvO;positivity
 · have h:=(Nat.cast_le (α:=ℚ)).mpr hw4
   push_cast at h
   unfold kvO
   linarith only[h]
 · unfold kvO;gcongr
 · have h:=(Nat.cast_le (α:=ℚ)).mpr hw
   push_cast at h
   unfold kvO
   linarith only[h]
 · intro _
   have h:=hKc.sound Dp Dp Dp hδ Dp hi hw hpre
   rw[Segment.kCa]
   simpa only[rat,aha,kvO,Nat.cast_ofNat] using h
 · rw[max_eq_right h₀]
   have h:=hKb.sound Dp Dp Dp hw4 hpost
   have hg:kvO g≤kvO s:=by unfold kvO;gcongr
   have hg₀:(0:ℚ)≤kvO g:=by unfold kvO;positivity
   have hs₀:=hg₀.trans hg
   have hw₀:(0:ℚ)≤kvO w4:=by unfold kvO;positivity
   have hw₁:kvO w4≤1:=by
    have hh:=(Nat.cast_le (α:=ℚ)).mpr hw4
    push_cast at hh
    unfold kvO
    linarith only[hh]
   have hx:j3K.j3T
     ((kvO g+170000/100000000)/(kvO g+170000/100000000))
     ((kvO δ+170000/100000000)/(kvO g+170000/100000000))
     (170000/100000000/(kvO g+170000/100000000)) (kvO w4) ≤
     (lo:ℚ)/200*kvO g*kvO g:=by
    simpa only[rat,kvO,Nat.cast_ofNat] using h
   rw[div_self (by positivity:kvO g+170000/100000000≠0)] at hx
   rw[div_self (by positivity:kvO s+170000/100000000≠0)]
   refine le_trans ?_ (hx.trans (show(lo:ℚ)/200*kvO g*kvO g ≤
    (lo:ℚ)/200*kvO s*kvO s by gcongr))
   exact j3U hw₀ hw₁ (by norm_num) (by positivity)
    (by gcongr) (by positivity) le_rfl (by gcongr)
theorem kB9{Q:ℚ}{s:ℕ}(h:p.amg)(hs:p.kCb≤ s)(hδs:p.δ≤ s)
  (hQ:(p.lo:ℚ)/200≤Q)
  (hbase:∀i<tab.n,0<tab.R i→215000/100000000<tab.level i →
   ∃P:j3K (tab.R i),P.j3N (tab.level i-215000/100000000) (kvO s)
    (kvO p.δ) (170000/100000000) Q):p.kBM tab:=by
 intro x w r w4 hx hxs hp
 refine⟨by unfold kCc kvO;positivity,?_⟩
 intro i hi hr
 by_contra! he
 have hR:0<tab.R i:=lt_of_le_of_lt (by unfold kvO;positivity) hr
 have hu:kvO x<tab.level i-215000/100000000:=lt_sub_iff_add_lt.mpr he
 have h':215000/100000000<tab.level i:=by
  unfold kvO at hu
  linarith only[hu,Nat.cast_nonneg (α:=ℚ) x]
 exact(not_le_of_gt hr) (kB7 hx h.1 hu hxs hs hδs hQ hR (hbase i hi hR h') hp)
theorem kB8{Q:ℚ}(h:p.amg)
  (hQ:(p.lo:ℚ)/200≤Q)
  (hbase:∀i<tab.n,0<tab.R i→215000/100000000<tab.level i →
   ∃P:j3K (tab.R i),P.j3N (tab.level i-215000/100000000) (kvO p.s)
    (kvO p.δ) (170000/100000000) Q):p.kBM tab:=by
 exact kB9 h (by unfold kCb;omega) h.2.1 hQ hbase
theorem hOb.sound{f:hOb}(h:p.amg)(hs:p.aCO tab)(hb:p.kBM tab)
  (hxy:x<y)(hf:f.test p x y=true)
  (hy:kB2 tab (kCc y) (integral c)):
  kB2 tab (kCc x) (integral (f.cost x y+c)):=by
 cases f with
 | band u v fs=>
  rw[test,Bool.and_eq_true,decide_eq_true_eq] at hf
  exact hs.advance h hxy hf.1 hf.2 hy
 | pre w r w4=>
  rw[test,Bool.and_eq_true,decide_eq_true_eq] at hf
  have hτ:kCc x≤kCc y:=by unfold kCc kvO;gcongr
  have hw:=hb x w r w4 hf.1.1 hf.1.2 hf.2
  have ht:=hy.step hτ (by unfold kvO;positivity) hw
  convert ht using 1
  rw[cost]
  unfold kCc kvO integral den
  push_cast [Nat.cast_sub hxy.le]
  ring
def Block(p:kvQ)(x y n:ℕ):Prop:=
 ∀{m:ℚ} {tab:aeP m} {c:ℕ},p.amg→p.aCO tab→p.kBM tab →
  kB2 tab (kCc y) (integral c)→kB2 tab (kCc x) (integral (n+c))
theorem Block.chain{i a b:ℕ}(h:p.Block x i a)(h':p.Block i y b):
  p.Block x y (a+b):=by
 intro m tab c hp hs hb hpay
 rw[add_assoc]
 exact h hp hs hb (h' hp hs hb hpay)
theorem checked{ws:List ℕ}(h:p.run ws x y n=true):p.Block x y n:=by
 induction ws generalizing x n with
 | nil=>
  rw[run,decide_eq_true_eq] at h
  subst y
  intro m tab c hp hs hb hpay
  exact hpay.mono (by unfold integral;gcongr;omega)
 | cons w ws ih=>
  rw[run,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hx,hn⟩,hw⟩,hr⟩:=h
  intro m tab c hp hs hb hpay
  have hq:=hOb.sound hp hs hb hx hw (ih hr hp hs hb hpay)
  rwa[←add_assoc,Nat.add_sub_of_le hn] at hq
theorem Block.aPM{M:ℕ}(tab:aeP (kvO M))(h:p.Block x y n)
  (hs:p.aCO tab)(hb:p.kBM tab)(hp:p.amg)(hy:0<y)
  (hz:p.Zero y 672)(hn:(215000+x)*den+n<M*den):False:=by
 have h0:kB2 tab (kCc y) (integral 0):=by
  simpa[integral] using kB2.terminal (hs.empty hp hy hz)
 have ht:=(h hp hs hb h0).total
 have he:=(Nat.cast_lt (α:=ℚ)).mpr hn
 unfold integral den kCc kvO at ht
 unfold den at he
 push_cast at he ht
 linarith only[he,ht]
end ahk.hJ4.kvQ
end
section
namespace ahk.hJ4.kvQ
namespace kBO
def scale:ℕ:=100000000
structure Vector where
 f:ℕ
 c:ℕ
 w:ℕ
 ρ:ℕ
def kcV(a b:ℕ):=(a+b-1)/b
structure aEl where
 w:ℕ
 f:ℕ
 u:ℕ
def gbp(p:kvQ)(j H k:ℕ):aEl:=
 let w:=(scale-k)*p.T/p.a
 let f:=max 1 (scale-(w*w)/scale)
 let u:=min scale (max 1 ((p.a*j-H)*scale*scale/max 1 (j*(p.a*scale-w*p.T))))
 ⟨w,f,u⟩
def aEl.next(q:aEl):=q.f*q.f/(4*q.f+6*scale*scale/q.u)
def vector(p:kvQ)(t₀ t₁ l m code:ℕ):Vector:=
 let j:=l+1+m
 let H:=(t₀+t₁+430000-2*p.z)*672
 let approx:=gbp p j H
 if code=0 then
  let q:=approx (approx (approx (approx 0).next).next).next
  let w:=min q.w (H*scale/(p.T*j))
  let f:=max 1 (scale-w*w/scale)
  ⟨f,max 1 (f*scale/(f+3*scale*scale/q.u)),w,0⟩
 else
  let k:=(code*scale)/63
  let q:=approx k
  let e:=min (scale*scale/q.u) (q.f*(9*scale+q.f-4*k)/(6*k))
  let c:=max 1 (q.f*scale/(q.f+3*e))
  let ρ:=min scale ((q.f*scale*scale+(scale+c)*(scale*scale+q.w*q.w) -
   (scale+c)*(2*scale*q.w*p.a/p.T))/(9*c*scale))
  ⟨q.f,c,q.w,ρ⟩
structure Root where
 c:ℕ
 b:ℕ
 u:ℕ
 den:ℕ
 prod:ℕ
 x:ℕ
 y:ℕ
 q:ℕ
 z:ℕ
def form(p:kvQ)(v:Vector)(t j:ℕ)(post:Bool:=false):Root:=
 let A:=v.f
 let C:=v.c
 let m:=scale+C
 let ax:=12*C*672*v.ρ*p.T
 let den:=672*scale*scale*p.T
 let k:=A*scale*scale*p.T+m*((scale*scale+v.w*v.w)*p.T)-
  (m*(2*v.w*scale*p.a)+9*C*v.ρ*scale*p.T)
 let b:=m*(2*v.w*scale*(p.a*j+672*p.z))+3*C*(scale-v.ρ)*j*scale*p.T+k*j+den-1
 let u:=m*2*v.w*scale*672*(t+215000)
 let ω:=t+170000
 let α:=min t p.s+170000
 let β:=(if post then p.δ else t)+170000
 let d:=200*scale*scale*p.δ
 let a4T:=p.lo*t*min t p.s*min t p.δ
 ⟨ax,b,u,den,108*A*scale*C,ω*ω*(672*ω-j*α)*d,α*ω*(672*ω-j*β)*d,
  α*β*(672*ω-j*170000)*d,scale*ω^3*(j*d-672*a4T)⟩
def Root.value(r:Root)(x:ℕ):=(r.c*x+r.b-r.u)/r.den
def Root.ok(r:Root)(x:ℕ):Bool:=
 let a:=r.value x
 let h:=kcV (a*a*a*scale) r.prod
 let z:=r.z-r.x*x-r.q*h
 Nat.ble (z*z) (h*x*r.y*r.y)
def Root.find(r:Root):ℕ→ℕ→ℕ→ℕ
 | 0,_,hi=>hi
 | n+1,lo,hi=>
  let j:=(lo+hi)/2
  if r.ok j then r.find n lo j else r.find n (j+1) hi
def Root.radical(n:ℕ):=
 let h:=1 <<< (n.log2/2)
 let q:=(h+min (2*h) (n/h))/2
 let x:=(q+n/q)/2
 let y:=(x+n/x)/2
 let z:=(y+n/y)/2
 min z (n/z)
def Root.vertex(r:Root)(x d:ℕ):Point:=
 let a:=r.value x
 let D:=max d (kcV (a*a*a*scale) r.prod)
 ⟨x,radical (x*D),D,a⟩
def akM(p:kvQ)(t₀ t₁ l m code step:ℕ):aB3:=
 let v:=vector p t₀ t₁ l m code
 let free:=v.ρ == 0 || step == 127
 let add:=if step=0 then 0 else (4+(step-1)%4) <<< ((step-1)/4)
 let point:=fun (t j x₀ d:ℕ)=>
  let r:=form p v t j
  let z:=kcV (j*scale) 672
  if free then
   let h:=r.value z
   (⟨z,0,kcV (h*h*h*scale) r.prod,h⟩:Point)
  else r.vertex (max x₀ (r.find 17 0 z+add)) d
 let a:=point t₀ (l+1) 0 0
 let b:=point t₀ m a.x a.D
 let c:=point t₁ (l+1) 0 0
 let d:=point t₁ m c.x c.D
 ⟨v.f,scale,v.c,v.w,v.ρ,a,b,c,d⟩
end kBO
end ahk.hJ4.kvQ
end
section
namespace ahk.hJ4.kvQ.kBO
def kD8(p:kvQ)(t j H k:ℕ):Bool:=
 let w:=min ((scale-k)*p.T/p.a) (H*scale/(p.T*j))
 let f:=max 1 (scale-w*w/scale)
 let u:=min scale (max 1 ((p.a*j-H)*scale*scale/max 1 (j*(p.a*scale-w*p.T))))
 let inv:=scale*scale/u
 if k*(4*f+6*inv)<f*f then true else
 let e:=if u=scale then inv else min inv (f*(9*scale+f-4*k)/(6*k))
 let x:=(3*scale+e)*u*j/(8*672*scale)
 let D:=(u*j)^3*f*(f+3*e)/(32*672^3*scale^4)
 let ω:=t+170000
 let α:=min t p.s+170000
 let β:=(if t≤p.s then t else p.δ)+170000
 let den:=200*scale*scale*p.δ
 let a4T:=p.lo*t*min t p.s*min t p.δ
 let a:=j*(scale*ω^3+α*ω^2*x+α*β*170000*D)*den
 let b:=1344*((ω^3*x+α*β*ω*D)*den+scale*ω^3*a4T)
 let y:=α*ω*(1344*ω-j*β)*den
 Nat.ble ((a-b)*(a-b)) (x*D*y*y)
def kD7(test:ℕ→Bool):ℕ→ℕ→ℕ→ℕ
 | 0,_,hi=>hi
 | n+1,lo,hi=>
  let m:=(lo+hi)/2
  if test m then kD7 test n (m+1) hi else kD7 test n lo m
def kD4(p:kvQ)(t₀ t₁ l m:ℕ):ℕ:=
 let j:=l+1+m
 let H:=(t₀+t₁+430000-2*p.z)*672
 if p.a*j≤H then 63 else
 let key:=fun i=>(2*i+1)*scale/126
 let a:=kD7 (fun i=>kD8 p ((t₀+t₁)/2) j H (key i)) 6 0 63
 let k:=key (a-1)
 let w:=min ((scale-k)*p.T/p.a) (H*scale/(p.T*j))
 let f:=max 1 (scale-w*w/scale)
 let u:=min scale (max 1 ((p.a*j-H)*scale*scale/max 1 (j*(p.a*scale-w*p.T))))
 if k*(4*f+6*(scale*scale/u))<f*f then 0 else a
abbrev Diff:=ℕ×ℕ
def increment(a b:Diff):ℕ:=
 if a.2≤a.1 then 0 else
  kcV ((a.2-a.1)*1024) (max 1 (b.1+a.2-(b.2+a.1)))
def kD5(a b c d e:Diff):Diff:=
 (13*a.1+120*c.1+13*e.1+64*(b.2+d.2),13*a.2+120*c.2+13*e.2+64*(b.1+d.1))
def kD6(a b c d e:Diff):Diff:=
 (48*b.1+16*d.1+13*a.2+36*c.2+3*e.2,48*b.2+16*d.2+13*a.1+36*c.1+3*e.1)
def correction(u v:ℕ→Diff):=
 let a:=u 0;let b:=u 1;let c:=u 2;let d:=u 3;let e:=u 4
 let p:=v 0;let q:=v 1;let r:=v 2;let s:=v 3;let t:=v 4
 max (max (increment a p) (increment e t))
  (max (increment (kD5 a b c d e) (kD5 p q r s t))
   (max (increment (kD6 a b c d e) (kD6 p q r s t))
    (increment (kD6 e d c b a) (kD6 t s r q p))))
def adapt(test:ℕ→ℕ→Diff):ℕ→ℕ→Option ℕ
 | 0,_=>none
 | n+1,j=>
  if aB3.kvw (test (j+8)) then some (j+8) else adapt test n (j+j/8+16)
def pair(p:kvQ)(v:Vector)(t₀ t₁ j:ℕ)
  (ref:Point×Point):Option (Point×Point):=
 let a:=form p v t₀ j (p.s<t₁)
 let b:=form p v t₁ j (p.s<t₁)
 let z:=kcV (j*scale) 672
 let x:=a.find 17 0 z
 let y:=b.find 17 0 z
 let at0:=fun k=>a.vertex (max (x+k) ref.1.x) ref.1.D
 let at1:=fun k=>b.vertex (max (y+k) ref.2.x) ref.2.D
 let test:=fun k=>aB3.atTime t₀ t₁ p.s p.δ p.lo j (at0 k) (at1 k)
 if aB3.kvw (test 0) then some (at0 0,at1 0)
 else
  match adapt test 3 (correction (test 0) (test 1024)) with
  | some n=>some (at0 n,at1 n)
  | none=>none
def kDm(p:kvQ)(v:Vector)(t₀ t₁ l m:ℕ):aB3:=
 let pt:=fun (t j:ℕ)=>
  let r:=form p v t j
  let x:=kcV (j*scale) 672
  let d:=r.value x
  (⟨x,0,kcV (d*d*d*scale) r.prod,d⟩:Point)
 ⟨v.f,scale,v.c,v.w,v.ρ,pt t₀ (l+1),pt t₀ m,pt t₁ (l+1),pt t₁ m⟩
def ae1(f:aB3):=
 f.kvz.D+f.kvJ.D+f.kvA.D+f.kvK.D
def recover(p:kvQ)(t₀ t₁ l m:ℕ):aB3:=
 let v:=vector p t₀ t₁ l m (kD4 p t₀ t₁ l m)
 let old:=kDm p v t₀ t₁ l m
 if v.ρ=0 then old else
 match pair p v t₀ t₁ (l+1) (⟨0,0,0,0⟩,⟨0,0,0,0⟩) with
 | none=>old
 | some aa=>
  match pair p v t₀ t₁ m aa with
  | none=>old
  | some bb=>
   let newBand:aB3:=⟨v.f,scale,v.c,v.w,v.ρ,aa.1,bb.1,aa.2,bb.2⟩
   if aa.1.y>bb.1.y∨aa.2.y>bb.2.y then old else
   if (bb.1.x*672>scale*m∨bb.2.x*672>scale*m)∧ae1 old<ae1 newBand
   then old else newBand
def fsv(p:kvQ)(t:ℕ):ℕ:=
 min 672 (max (p.lo*t*min t p.s*min t p.δ*672/(200*scale*scale*p.δ))
  (672*(t+215000-p.z)/p.a))
def aAM(p:kvQ)(t₀ t₁ n f:ℕ):ℕ→ List (ℕ×aB3)
 | 0=>[]
 | i+1=>
  let l:=f+(672-f)*i/n
  let m:=f+(672-f)*(i+1)/n
  if l=m then aAM p t₀ t₁ n f i
  else (l,recover p t₀ t₁ l m) :: aAM p t₀ t₁ n f i
def kDZ:List (ℕ×aB3)→ℕ→ℕ×ℕ
 | [],_=>(0,0)
 | (l,f)::fs,m=>
  let c:=kDZ fs l
  (fee f l m+c.1,fee' f l m+c.2)
def restore(p:kvQ)(t₀ t₁ n:ℕ):hOb:=
 let xs:=aAM p t₀ t₁ n (fsv p t₀) n
 let s:=kDZ xs 672
 .band (max s.1 s.2) s.2 xs
def lower(p:kvQ)(t:ℕ)(x:ℕ):=
 let w:=x*x/scale
 let r:=kcV (x^3) (scale*scale)
 Nat.ble (200*p.δ*scale*(t*(scale-w)+170000*(scale-r)))
  (p.lo*t*t*min t p.δ*(t+170000))
def initial(p:kvQ)(t:ℕ):hOb:=
 let x:=kD7 (fun j=> !(lower p t j)) 17 0 (scale-1)
 let r:=kcV (x^3) (scale*scale)
 .pre (x*x/scale) r (Root.radical (Root.radical (r*scale^3)))
structure gd8 where
 nr:ℕ
 nt:ℕ
 start:ℕ
 a4b:ℕ
 init:ℕ
def limit(p:kvQ):ℕ:=
 min (p.z+p.a-215000) (kcV (200*scale*scale) (p.lo*p.s))
def edge(p:kvQ)(r:gd8)(k:ℕ):ℕ:=
 let a:=min p.δ (limit p)
 let b:=min p.s (limit p)
 if k≤r.nt then a*k/r.nt
 else if k≤r.nt+r.nt/2 then a+(b-a)*(k-r.nt)/(r.nt/2)
 else b+(limit p-b)*(k-r.nt-r.nt/2)/(3*r.nt)
def time (p : kvQ) (r : gd8) (i : ℕ) :=
  if i < r.a4b then r.init+(edge p r r.start-r.init)*i/r.a4b
  else edge p r (r.start+(i-r.a4b))
def count(p:kvQ)(r:gd8):=
 let n:=if limit p≤p.δ then r.nt else if limit p≤p.s then r.nt+r.nt/2
  else 4*r.nt+r.nt/2
 r.a4b+(n-r.start)
def kD9(p:kvQ)(r:gd8)(i:ℕ):=
 if i<r.a4b then initial p (time p r i)
 else restore p (time p r i) (time p r (i+1)) r.nr
def run(p:kvQ)(r:gd8):ℕ→ℕ→ℕ→Bool
 | _,0,_=>true
 | j,k+1,b=>
  let x:=time p r j
  let y:=time p r (j+1)
  let f:=kD9 p r j
  let a:=f.cost x y
  decide (x<y∧a≤b) && f.test p x y && run p r (j+1) k (b-a)
theorem checked{p:kvQ}{r:gd8}{j k b:ℕ}
  (h:run p r j k b=true):p.Block (time p r j) (time p r (j+k)) b:=by
 induction k generalizing j b with
 | zero=>
  intro m tab c hp hs hb hpay
  exact hpay.mono (by unfold integral;gcongr;omega)
 | succ k ih=>
  simp only[run,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hx,hn⟩,hw⟩,hr⟩:=h
  intro m tab c hp hs hb hpay
  rw[show j+(k+1)=j+1+k by omega] at hpay
  have hq:=hOb.sound hp hs hb hx hw (ih hr hp hs hb hpay)
  rwa[←add_assoc,Nat.add_sub_of_le hn] at hq
def test(p:kvQ)(r:gd8)(M:ℕ):Bool:=
 let x:=time p r 0
 let y:=time p r (count p r)
 let n:=M*den-((215000+x)*den+1)
 decide (0<y∧p.Zero y 672∧(215000+x)*den+n<M*den) &&
  run p r 0 (count p r) n
theorem aPM{p:kvQ}{r:gd8}{M:ℕ}
  (tab:aeP (kvO M))(hs:p.aCO tab)(hb:p.kBM tab)(hp:p.amg)
  (h:test p r M=true):False:=by
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hy,hz,hn⟩,hr⟩:=h
 refine Block.aPM tab ?_ hs hb hp hy hz hn
 rw[←Nat.zero_add (count p r)]
 exact checked hr
end ahk.hJ4.kvQ.kBO
end
section
namespace ahk.hJ4.kvQ.kBO.adJ
/-- Use a corner of the rectangle as well as its midpoint to keep the
    denominator of the third-power bound away from zero. -/
def kDk(p:kvQ)(a b l m:ℕ):Vector:=
 let j:=l+1+m
 let H:=(a+b+430000-2*p.z)*672
 let aNw:=gbp p j H
 let q:=aNw (aNw (aNw 0).next).next
 let w:=min q.w (H*scale/(p.T*j))
 let f:=max 1 (scale-w*w/scale)
 let u:=min scale (max 1 ((p.a*m-(a+215000-p.z)*672)*scale*scale /
  max 1 (m*(p.a*scale-w*p.T))))
 ⟨f,max 1 (f*scale/(f+min (3*scale*scale/q.u) (8*scale*scale/u))),w,0⟩
/-- Twelve-bit abscissas, in order of increasing time and radial index. -/
def ordinate(p:kvQ)(v:Vector)(t j w d:ℕ):Point:=
 (form p v t j).vertex (w%4096*32768) d
def active(p:kvQ)(a b l m w:ℕ):aB3:=
 let v:=vector p a b l m (w%64)
 let x:=ordinate p v a (l+1) (w >>> 6) 0
 let y:=ordinate p v a m (w >>> 18) x.D
 let z:=ordinate p v b (l+1) (w >>> 30) 0
 let t:=ordinate p v b m (w >>> 42) z.D
 ⟨v.f,scale,v.c,v.w,v.ρ,x,y,z,t⟩
/-- The next low bit selects the free bound or four certified points.
    The checker recomputes and tests every inequality on the actual grid. -/
def dOq(p:kvQ)(a b n f:ℕ):ℕ→ℕ→ List (ℕ×aB3)
 | 0,_=>[]
 | i+1,w=>
  let l:=f+(672-f)*i/n
  let m:=f+(672-f)*(i+1)/n
  if w%2=0 then
   (l,kDm p (kDk p a b l m) a b l m) :: dOq p a b n f i (w >>> 1)
  else
   (l,active p a b l m (w >>> 1)) :: dOq p a b n f i (w >>> 55)
def upper(w:ℕ):=w%33554432
def aha(p:kvQ)(a w:ℕ):hOb:=
 let n:=(w >>> 25)%64
 let xs:=dOq p a (upper w) n (fsv p a) n (w >>> 31)
 let s:=kDZ xs 672
 .band (max s.1 s.2) s.2 xs
def tail(p:kvQ):List ℕ→ℕ→ℕ→Bool
 | [],x,_=>decide (0<x∧p.Zero x 672)
 | w::ws,x,b=>
  let y:=upper w
  let f:=aha p x w
  let a:=f.cost x y
  decide (x<y∧a≤b) && f.test p x y && tail p ws y (b-a)
structure aAv where
 split:ℕ
 count:ℕ
 hints:List ℕ
def edge(g:aAv)(i:ℕ):=
 300000+(g.split-300000)*i/g.count
def initial(p:kvQ)(t:ℕ):hOb:=
 let A:=p.lo*t*t*min t p.δ*(t+170000)/(200*p.δ*scale)
 let aAL:=fun h=>A*scale*scale /
  ((2*t+510000)*scale*scale+170000*h*h-(t+510000)*h*scale)
 let h:=aAL (aAL (aAL 0))
 let x:=scale-(h-1)
 let r:=kcV (x^3) (scale*scale)
 .pre (x*x/scale) r (Root.radical (Root.radical (r*scale^3)))
def bfx(p:kvQ)(g:aAv):ℕ→ℕ→ℕ→Bool
 | i,0,b=>tail p g.hints (edge g i) b
 | i,k+1,b=>
  let x:=edge g i
  let y:=edge g (i+1)
  let f:=initial p x
  let a:=f.cost x y
  decide (x<y∧a≤b) && f.test p x y && bfx p g (i+1) k (b-a)
def test(p:kvQ)(g:aAv)(M:ℕ):Bool:=
 let x:=edge g 0
 let b:=M*den-((215000+x)*den+1)
 decide ((215000+x)*den+b<M*den) && bfx p g 0 g.count b
def bGX(p:kvQ)(x b:ℕ):Prop:=
 ∃y,0<y∧p.Zero y 672∧p.Block x y b
theorem step{p:kvQ}{x y b:ℕ}{f:hOb}
  (h:x<y∧f.cost x y≤b)(hf:f.test p x y=true)
  (hr:bGX p y (b-f.cost x y)):bGX p x b:=by
 obtain⟨z,hz,h0,hb⟩:=hr
 refine⟨z,hz,h0,?_⟩
 intro m tab c hp hs ht hpay
 have hq:=hOb.sound hp hs ht h.1 hf (hb hp hs ht hpay)
 rwa[←add_assoc,Nat.add_sub_of_le h.2] at hq
theorem kD0{p:kvQ}{ws:List ℕ}{x b:ℕ}
  (h:tail p ws x b=true):bGX p x b:=by
 induction ws generalizing x b with
 | nil=>
  simp only[tail,decide_eq_true_eq] at h
  refine⟨x,h.1,h.2,?_⟩
  intro m tab c hp hs ht hpay
  exact hpay.mono (by unfold integral;gcongr;omega)
 | cons w ws ih=>
  simp only[tail,Bool.and_eq_true,decide_eq_true_eq] at h
  exact step h.1.1 h.1.2 (ih h.2)
theorem kD1{p:kvQ}{g:aAv}{i k b:ℕ}
  (h:bfx p g i k b=true):bGX p (edge g i) b:=by
 induction k generalizing i b with
 | zero=>exact kD0 h
 | succ k ih=>
  simp only[bfx,Bool.and_eq_true,decide_eq_true_eq] at h
  exact step h.1.1 h.1.2 (ih h.2)
theorem aPM{p:kvQ}{g:aAv}{M:ℕ}
  (tab:aeP (kvO M))(hs:p.aCO tab)(hb:p.kBM tab)(hp:p.amg)
  (h:test p g M=true):False:=by
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨y,hy,hz,hb'⟩:=kD1 h.2
 exact Block.aPM tab hb' hs hb hp hy hz h.1
end ahk.hJ4.kvQ.kBO.adJ
end
section
namespace ahk.hJ4
private theorem kCd {r α β γ α₀ β₀ γ₀ X₀ Y₀ Z₀:ℚ}
  (hr:0≤r) (hx:0≤X₀) (hy:0≤Y₀) (hz:0≤Z₀) (hx':X₀≤r)
  (hy':Y₀≤X₀^2) (hz':X₀*Z₀≤Y₀^2) (hz'':Z₀≤Y₀)
  (ha:0≤α) (hb:0≤β) (hg:0≤γ)
  (ha':α≤α₀) (hb':β≤β₀) (hg':γ≤γ₀):
  r-(1-α*r)*X₀-α*(1-β*r)*Y₀-α*β*(1-γ*r)*Z₀ ≤
   r-(1-α₀*r)*X₀-α₀*(1-β₀*r)*Y₀-α₀*β₀*(1-γ₀*r)*Z₀:=by
 have hp:Y₀≤r*X₀:=by
  linarith only[hy',mul_le_mul_of_nonneg_right hx' hx]
 have hq:Z₀≤r*Y₀:=by
  by_cases h:X₀=0
  · linarith only[h ▸ hy',hz'',mul_nonneg hr hy]
  have hx0:0<X₀:=lt_of_le_of_ne hx (Ne.symm h)
  by_contra! hgt
  linarith only[hz',mul_le_mul_of_nonneg_right hp hy,mul_lt_mul_of_pos_left hgt hx0]
 have h2:=mul_le_mul ha' hb' hb (ha.trans ha')
 have h3:=mul_le_mul h2 hg' hg ((mul_nonneg ha hb).trans h2)
 linarith only[mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr hp),
  mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hq),
  mul_le_mul_of_nonneg_right h3 (mul_nonneg hr hz)]
variable {u s s' δ δ' b Q Q' r v z a T Δ:ℚ}
private theorem kCg {X₀ Y₀ Z₀:ℚ}
  (hc:hJC u s δ b Q r X₀ Y₀ Z₀) (hu:0<u)
  (hd:0<δ) (hd':δ≤δ') (hds:δ'≤ s) (hs:s≤ s')
  (hb:0≤b) (hq':0≤Q') (hq:Q'≤Q) (hm:Q'*s'≤Q*s)
  (hr:0≤r) (hx':X₀≤r):
  hJC u s' δ' b Q' r X₀ Y₀ Z₀:=by
 obtain⟨hx,hy,hz,hz'',hy',hz',h⟩:=hc
 refine⟨hx,hy,hz,hz'',hy',hz',?_⟩
 have hd₀:=hd.trans_le hd'
 have hs₀:=hd₀.trans_le hds
 have hs₁:=hs₀.trans_le hs
 have ha:min 1 ((s+b)/(u+b))≤ min 1 ((s'+b)/(u+b)):=by gcongr
 have hβ:(if u≤ s then (1:ℚ) else (δ+b)/(u+b)) ≤
   (if u≤ s' then 1 else (δ'+b)/(u+b)):=by
  split_ifs with h₁ h₂ h₃
  · exact le_rfl
  · linarith
  · apply(div_le_iff₀ (by positivity:0<u+b)).mpr
    linarith
  · gcongr
 have hc':=kCd hr hx hy hz hx' hy' hz' hz'' (by positivity)
  (by split<;>positivity) (by positivity:0≤b/(u+b)) ha hβ le_rfl
 refine le_trans ?_ (h.trans hc')
 have h1:Q'*u*min u s'≤Q*u*min u s:=by
  rcases le_total u s with he|he
  · rw[min_eq_left he,min_eq_left (he.trans hs)]
    gcongr
  · rw[min_eq_right he]
    calc
     _≤Q'*u*s':=mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
     _=Q'*s'*u:=by ring
     _≤Q*s*u:=mul_le_mul_of_nonneg_right hm hu.le
     _=_:=by ring
 have h2:min u δ'*δ≤ min u δ*δ':=by
  rcases le_total δ u with hh|hh
  · rw[min_eq_right hh,mul_comm δ]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le
  · rw[min_eq_left hh,min_eq_left (hh.trans hd')]
    exact mul_le_mul_of_nonneg_left hd' hu.le
 rw[div_le_div_iff₀ hd₀ hd,mul_assoc (Q'*u*min u s') _ δ,mul_assoc (Q*u*min u s) _ δ']
 exact mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
private theorem kCe
  (hc:hJ4 u s δ b Q r v z a T Δ) (hu:0<u)
  (hd:0<δ) (hd':δ≤δ') (hds:δ'≤ s) (hs:s≤ s')
  (hb:0≤b) (hq':0≤Q') (hq:Q'≤Q) (hm:Q'*s'≤Q*s)
  (hr:0≤r):hJ4 u s' δ' b Q' r v z a T Δ:=by
 rcases hc with h|⟨x,y,t,u₀,w,d,hc,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩
 · exact Or.inl h
 exact Or.inr ⟨x,y,t,u₀,w,d,kCg hc hu hd hd' hds hs hb hq' hq hm hr
  (by linarith only[h₂,h₈]),h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩
end ahk.hJ4
namespace ahk.hJ4.kvQ
variable {s δ lo:ℕ} {p:kvQ} {m:ℚ} {tab:aeP m}
theorem kCh (h:p.amg) (hδ:0<δ) (hδp:δ≤p.δ)
  (hc:p.δ≤p.kCb) (hg:p.kCb≤ s) (hs:s≤p.s)
  (hq:p.lo≤lo) (hm:p.lo*p.s≤lo*s)
  (hJ:∀i<tab.n,0<tab.R i→215000/100000000<tab.level i →
   hJ3 (tab.R i) (tab.level i-215000/100000000) (kvO s) (kvO δ)
    (170000/100000000) ((lo:ℚ)/200) (tab.level i) (kvO p.z) (kvO p.a) (kvO p.T)):
  p.aCO tab:=by
 refine abd h le_rfl le_rfl ?_
 intro i hi hr ht
 obtain⟨q,h₀,h₁,hj⟩:=hJ i hi hr ht
 refine⟨q,h₀,h₁,?_⟩
 intro j hj'
 have hj₀:(j:ℚ)<672:=by exact_mod_cast hj'
 apply kCe (hj j hj') (sub_pos.mpr ht) (by unfold kvO;positivity)
  (by unfold kvO;gcongr) (by unfold kvO;gcongr;exact hc.trans hg)
  (by unfold kvO;gcongr) (by norm_num) (by positivity) (by gcongr)
 · have hh:=(Nat.cast_le (α:=ℚ)).mpr hm
   push_cast at hh
   unfold kvO
   linarith only[hh]
 · linarith only[hj₀]
theorem kCf (h:p.amg) (hδ:0<δ) (hδp:δ≤p.δ)
  (hc:p.δ≤p.kCb) (hg:p.kCb≤ s) (_hs:s≤p.s)
  (hq:p.lo≤lo) (_hm:p.lo*p.s≤lo*s)
  (hbase:∀i<tab.n,0<tab.R i→215000/100000000<tab.level i →
   ∃P:j3K (tab.R i),P.j3N (tab.level i-215000/100000000) (kvO s)
    (kvO δ) (170000/100000000) ((lo:ℚ)/200)):p.kBM tab:=by
 refine kB9 (Q:=(lo:ℚ)/200) h hg (hc.trans hg) (by gcongr) ?_
 intro i hi hr ht
 obtain⟨P,hP⟩:=hbase i hi hr ht
 have hs:=(hδ.trans_le hδp).trans_le (hc.trans hg)
 exact⟨P,hP.abi (sub_pos.mpr ht) (by unfold kvO;positivity)
  (by unfold kvO;positivity) (by norm_num) (by positivity) (by unfold kvO;gcongr)⟩
end ahk.hJ4.kvQ
end
section
namespace ahk.hJ4
private theorem kC8{f g H U d T T':ℚ}
  (hu:0<U)(hh:0≤H)(hb:H≤U^2)(hd:0≤d)
  (hT:0≤T)(ht:0≤T')(ht':T'≤T+d)
  (hg:0<g)(hfg:g+d*U≤f)(hf:f^2≤T'^2*H):
  g^2≤T^2*H:=by
 have h:(g+d*U)^2≤(T+d)^2*H:=by
  apply le_trans _ (hf.trans _)
  · gcongr
  · gcongr
 by_contra! hn
 have hgu:T*H≤g*U:=by
  by_contra! he
  have s₁:=mul_lt_mul_of_pos_right hn (sq_pos_of_pos hu)
  have s₂:=mul_le_mul_of_nonneg_left hb (mul_nonneg (sq_nonneg T) hh)
  have s₃:(g*U)^2≤(T*H)^2:=by gcongr
  linarith only[s₁,s₂,s₃]
 linarith only[h,hn,mul_le_mul_of_nonneg_left hgu hd,
  mul_le_mul_of_nonneg_left hb (sq_nonneg d)]
theorem cover{u s δ b Q r v t z a T a' T' Δ:ℚ}
  (h:hJ4 u s δ b Q r v t a T Δ)(hr:r≤1)
  (hz:t≤z)(ha:t+a≤z+a')(hT:t+T≤z+T')(ht:0≤T)(ht':0≤T'):
  hJ4 u s δ b Q r v z a' T' Δ:=by
 rcases h with h|⟨x,y,q,u₀,w,d,hc,hu,hur,hw,hwu,hd,hd',he,her,hq,hΔ,hf⟩
 · exact Or.inl h
 refine Or.inr ⟨x,y,q,u₀,w,d,hc,hu,hur,hw,hwu,hd,hd',he,her,hq,hΔ,?_⟩
 have hh:=sub_nonneg.mpr hwu
 rcases le_or_gt (v-z-a'*(r-u₀)) 0 with he'|he'
 · rw[max_eq_left he']
   simpa using mul_nonneg (sq_nonneg T') hh
 rw[max_eq_right he'.le]
 apply kC8 hu hh (sub_le_self _ hw.le) (sub_nonneg.mpr hz) ht' ht
  (by linarith only[hT]) he' _ hf
 apply le_trans _ (le_max_right ..)
 linarith only[mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hur),
  mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hz)]
structure aai where
 M:ℕ
 p:kvQ
 good:p.amg
 start:0<p.lo
 aPM:∀tab:aeP (kvO M),p.aCO tab→p.kBM tab→False
private theorem kC7{a z b e:ℕ}(h:z+a≤e+b):
  kvO z+kvO a≤kvO e+kvO b:=by
 unfold kvO
 rw[←add_div,←add_div]
 apply div_le_div_of_nonneg_right _ (by norm_num)
 exact_mod_cast h
def aai.group(o:aai)(s δ lo:ℕ):Prop:=
 0<δ∧δ≤o.p.δ∧o.p.δ≤o.p.kCb∧o.p.kCb≤ s ∧
  s≤o.p.s∧o.p.lo≤lo∧o.p.lo*o.p.s≤lo*s
instance (o:aai) (s δ lo:ℕ):Decidable (o.group s δ lo):=by
 unfold aai.group
 infer_instance
theorem aai.pay(o:aai){F:aeH}{cut:ℚ}{ι:Type}{I:Finset ι}
  {L:aeP (kvO o.M)}{w t n:ι→ℚ}{W z a T:ℕ}
  {s δ lo:ℕ}(hgroup:o.group s δ lo)
  (h:F.kC6 cut 3 L I w t n (215000/100000000) (kvO s)
   (kvO δ) (170000/100000000) ((lo:ℚ)/200))
  (rate:kC5 F cut (kvO W) (kvO a) (kvO T))
  (hz:z≤o.p.z)(ha:z+a≤o.p.z+o.p.a)(hT:z+T≤o.p.z+o.p.T):
  kC4 I w t (kvO W) (kvO z):=by
 obtain⟨hd,hdp,hc,hg,hs,hq,hm⟩:=hgroup
 have hQ:0<(lo:ℚ)/200:=div_pos (Nat.cast_pos.mpr (o.start.trans_le hq)) (by norm_num)
 intro J hJ hp hw
 by_contra! hlt
 apply o.aPM L
 · apply kvQ.kCh o.good hd hdp hc hg hs hq hm
   intro i hi hr hx
   obtain⟨q,hq,hl,hs⟩:=h.kC9 rfl rate hJ hw hQ i hi hr hx
   refine⟨q,hq,hl,fun j hj=> ?_⟩
   apply(hs j hj).cover
   · exact sub_le_self _ (by positivity)
   · exact hlt.le.trans (by unfold kvO;gcongr)
   · exact(add_le_add hlt.le le_rfl).trans (kC7 ha)
   · exact(add_le_add hlt.le le_rfl).trans (kC7 hT)
   · unfold kvO;positivity
   · unfold kvO;positivity
 apply kvQ.kCf o.good hd hdp hc hg hs hq hm
 intro i hi hr hx
 obtain⟨p,_,hc,_⟩:=h.axa J hJ hp i hi hr
 exact⟨p,hc hx⟩
end ahk.hJ4
end
end
section
set_option backward.isDefEq.respectTransparency false
namespace ahk.Certificate.a9e.a9c.aAy.kRX
open ahk.Dual Finset
variable {x : Quote} {e : Entry} {a : Lot} {l : ℕ → ℕ} {z : ℚ} {s : Scheme}
variable {L : List Lot}
def nmj (e : Entry) (z : ℚ) (a : Lot) := a.pay (row e z a.anp) ≤ budget a.denom
def test (x : Quote) (a : Lot) : ℕ :=
  (a.stop-x.time)*x.rate a.anp*S/a.denom
def cap (x : Quote) : List Lot → ℕ
  | [] => x.size
  | a::as => max (test x a) (cap x as)
/- Strict arithmetic in the repeated price check. The value for arbitrary inputs
   is identified with the original definition of pay below. -/
private def topN20 (a b : ℕ) := Nat.add b (Nat.sub a b)
private def lowN20 (a b : ℕ) := Nat.sub a (Nat.sub a b)
private def plainN20 (s b r u : ℕ) :=
  topN20 (Nat.mul r S) (Nat.add (Nat.mul b s) (Nat.mul u S))
private def stepsN20 (x : Quote) (a : Lot) (k : ℕ) :=
  lowN20 a.steps (Nat.div (Nat.sub (Nat.mul (x.one k)
    (Nat.mul (Nat.add a.steps 1) (Nat.sub a.stop x.time))) 1) a.denom)
private def sliceN20 (w d m j s r : ℕ) :=
  topN20 (Nat.div (Nat.mul (Nat.mul w s) j) m)
    (Nat.div (Nat.mul (Nat.mul (Nat.mul (Nat.mul w (Nat.add m 1)) r) S) j)
      (Nat.mul (Nat.mul (Nat.add j 1) d) m))
private def clipN20 (w d t s b r u : ℕ) :=
  let z := Nat.sub 100 t
  let p := Nat.mul z d
  let q := Nat.mul 100 b
  let v := Nat.mul w s
  cond (Nat.blt p q) (topN20 v (Nat.div (Nat.mul (Nat.mul w r) S) d))
    (cond (Nat.blt (Nat.mul t d) q)
      (topN20 (Nat.div (Nat.mul w (plainN20 s b r u)) d)
        (lowN20 v (Nat.div (Nat.mul (Nat.mul (Nat.mul w u) S) z) (Nat.sub p q)))) 0)
private def forSlot20 (x : Quote) (l : ℕ → ℕ) (a : Lot) (k : ℕ) :=
  let δ := Nat.sub a.stop x.time
  let b := Nat.mul δ (x.one k)
  let r := Nat.mul δ (x.rate k)
  let u := Nat.mul δ (l k)
  cond (Nat.ble 100 a.steps)
    (clipN20 a.weight a.denom (Nat.sub a.steps 100) x.size b r u)
    (cond (Nat.beq a.steps 0)
      (Nat.div (Nat.mul a.weight (plainN20 x.size b r u)) 10000000000000000)
      (sliceN20 a.weight a.denom a.steps (stepsN20 x a k) x.size r))
private def amountN20 (x : Quote) (l : ℕ → ℕ) (a : Lot) : ℕ :=
  Nat.casesOn (motive := fun _ => ℕ) a.anp (forSlot20 x l a 0) (fun j => forSlot20 x l a (Nat.succ j))
private def sumN20 (x : Quote) (l : ℕ → ℕ) : List Lot → ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ v => Nat.add (amountN20 x l a) v)
private def capN20 (x : Quote) : List Lot → ℕ :=
  List.rec (motive := fun _ => ℕ) x.size fun a _ v =>
    topN20 (Nat.div (Nat.mul (Nat.mul (Nat.sub a.stop x.time) (x.rate a.anp)) S) a.denom) v
def score (L : List Lot) (s : Scheme) : gil.Score :=
  fun x l => Nat.add (Nat.mul s.main x.q) (sumN20 {x with size := capN20 x L} l s.fE9)
private theorem top_eq20 (a b : ℕ) : topN20 a b = max a b := by
  change b + (a-b) = max a b
  omega
private theorem low_eq20 (a b : ℕ) : lowN20 a b = min a b := by
  change a - (a-b) = min a b
  omega
private theorem amount_eq20 (x : Quote) (l : ℕ → ℕ) (a : Lot) :
    amountN20 x l a = aas x l a := by
  have reduce : amountN20 x l a = forSlot20 x l a a.anp := by
    unfold amountN20
    generalize a.anp = k
    cases k <;> rfl
  rw [reduce]
  simp only [forSlot20, sliceN20, clipN20, plainN20, stepsN20, top_eq20,
    low_eq20, Bool.cond_eq_if, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq]
  unfold aas
  by_cases h : 100 ≤ a.steps
  · rw [if_pos h, if_neg (show a.steps ≠ 0 by omega), if_neg (Nat.not_lt.mpr h)]
    rfl
  simp only [if_neg h, if_pos (Nat.lt_of_not_ge h)] <;> rfl
private theorem sum_eq20 (x : Quote) (l : ℕ → ℕ) (L : List Lot) :
    sumN20 x l L = (L.map (aas x l)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change amountN20 x l a + sumN20 x l L = _
    rw [List.map_cons,List.sum_cons,amount_eq20,ih]
private theorem cap_eq20 (x : Quote) (L : List Lot) : capN20 x L = cap x L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change topN20 (test x a) (capN20 x L) = _
    rw [cap,ih,top_eq20]
theorem score_eq_pay20 (L : List Lot) (s : Scheme) (x : Quote) (l : ℕ → ℕ) :
    score L s x l = pay s {x with size := cap x L} l := by
  unfold score
  rw [sum_eq20,cap_eq20]
  rfl
theorem anp (h : gil.gii x l e z) (a : Lot) :
    value ((hHT x a.anp).one a.anp)+value (l a.anp)*(row e z a.anp).N ≤
    coord a.anp (row e z a.anp) := by
  simpa only [hHT,if_true,row] using h.2 a.anp
theorem nmp (h : gil.gii x l e z) (ha : nmj e z a) :
    value (test x a)*e.N ≤ 1 := by
  have hn : 0 ≤ e.N := (h.1 0).nonneg
  rcases eq_or_ne a.denom 0 with hd|hd
  · simp [test,hd,value,rat]
  have hp := (nkf (h.1 a.anp) (anp h a)).1.trans (nki ha)
  have hp' : (((a.stop-x.time)*x.rate a.anp:ℕ):ℚ)*e.N ≤ a.denom := by
    simpa only [hHT,if_true,row] using hp
  have hv : (test x a:ℚ)*e.N ≤ S := by
    apply floor_le (Nat.pos_of_ne_zero hd) hn
    rw [Nat.cast_mul,mul_right_comm,mul_comm _ (S:ℚ)]
    exact mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg _)
  unfold value rat
  norm_num [S] at hv ⊢
  linarith only [hv]
theorem av2 (h : gil.gii x l e z) (ha : ∀ a ∈ L, nmj e z a) :
    gil.gii {x with size := cap x L} l e z := by
  have hv : value (cap x L)*e.N ≤ 1 := by
    induction L with
    | nil => exact (h.1 0).count
    | cons a L ih =>
      rw [cap]
      rcases le_total (test x a) (cap x L) with h₁|h₁
      · rw [max_eq_right h₁]
        exact ih (fun j hj => ha j (List.mem_cons_of_mem _ hj))
      rw [max_eq_left h₁]
      exact nmp h (ha a (by simp))
  refine ⟨?_,h.2⟩
  intro j
  have q := h.1 j
  exact ⟨q.nonneg,q.hLi,q.child,q.slope,q.base,hv⟩
theorem a4T (h : gil.gii x l e z) (hh : 0 < a.denom) (hu : a.steps ≤ 150)
    (ha : nmj e z a) : budget (aas x l a)*e.N ≤ collect a (row e z a.anp) := by
  have he := nkg (h.1 a.anp) hh hu ha (anp h a)
  rw [show aas (hHT x a.anp) l a = aas x l a by
    simp only [aas,Quote.steps,hHT,if_true]] at he
  exact he
theorem nmm (h : gil.gii x l e z)
    (hc : ∀ a ∈ L, (0 < a.denom ∧ a.steps ≤ 150) ∧ nmj e z a) :
    budget (L.map (aas x l)).sum * e.N ≤
      (L.map (fun a => collect a (row e z a.anp))).sum := by
  induction L with
  | nil => simp [budget]
  | cons a L ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    rw [show budget (aas x l a+(L.map (aas x l)).sum) =
      budget (aas x l a)+budget (L.map (aas x l)).sum by unfold budget;push_cast;ring,add_mul]
    have ha := hc a (by simp)
    exact add_le_add (a4T h ha.1.1 ha.1.2 ha.2)
      (ih (fun j hj => hc j (List.mem_cons_of_mem _ hj)))
theorem nml (h : gil.gii x l e z)
    (hc : ∀ a ∈ s.fE9, (0 < a.denom ∧ a.steps ≤ 150) ∧ nmj e z a)
    (hp : 10000000000000000 ≤ pay s x l) : e.N ≤ charge s e z := by
  have hb : 1 ≤ budget (pay s x l) :=
    (one_le_div (by norm_num : (0:ℚ) < 10000000000000000)).mpr (by exact_mod_cast hp)
  have he : budget (pay s x l) = value s.main*value x.q+budget (s.fE9.map (aas x l)).sum := by
    unfold pay budget value rat;push_cast;ring
  rw [he] at hb
  apply le_trans (le_mul_of_one_le_left (h.1 0).nonneg hb)
  change (value s.main * value x.q + _) * e.N ≤ _
  rw [add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.1 0).child (Dual.gcn _)) (nmm h hc)
variable {ι : Type} {I : Finset ι} {r : ι → Entry} {v : ι → ℚ} {extra : ℚ}
theorem full (a : Lot)
    (hg : nh2 I (fun i => row (r i) (v i) a.anp) a) :
    a.Full I (fun i => row (r i) (v i) a.anp) := by
  obtain ⟨_,_,_,_,_,g,m,h⟩ := hg
  exact Lot.nmn g m h
theorem nmo {hi limit : ℕ} (hs : a7W s hi limit = true)
    (hm : 100000000 ≤ s.main) (hx : 0 ≤ extra)
    (hg : ∀ a ∈ s.fE9 ++ L, nh2 I (fun i => row (r i) (v i) a.anp) a)
    (hr : ∀ i ∈ I, gil.gij (score L s) (r i) (v i))
    (hq : (∑ i ∈ I, (r i).Q) + extra ≤ rat 200 hi) :
    (∑ i ∈ I, (r i).N) + extra ≤ budget limit := by
  simp only [a7W,Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
  have ok : ∀ a ∈ s.fE9, 0 < a.denom ∧ a.steps ≤ 150 :=
    fun a ha => ⟨hs.1.2 a ha,hs.2 a ha⟩
  have tab (a) (ha : a ∈ s.fE9 ++ L) := full a (hg a ha)
  have hc : ∀ i ∈ I, (r i).N ≤ charge s (r i) (v i) := by
    intro i hi'
    have capAll (a) (ha : a ∈ s.fE9 ++ L) : nmj (r i) (v i) a :=
      le_trans (single_le_sum (tab a ha).1 hi') (tab a ha).2
    obtain ⟨x,l,u,h⟩ := hr i hi'
    rw [score_eq_pay20] at h
    exact nml (av2 u (fun a ha => capAll a (List.mem_append_right _ ha)))
      (fun a ha => ⟨ok a ha,capAll a (List.mem_append_left _ ha)⟩) h
  rw [← hs.1.1,Scheme.agx]
  apply le_trans (add_le_add_left (sum_le_sum hc) _)
  unfold charge
  rw [sum_add_distrib,← mul_sum,add_right_comm]
  have hw : 1 ≤ value s.main := by
    unfold value rat
    apply (one_le_div (by norm_num : (0:ℚ) < 100000000)).mpr
    exact_mod_cast hm
  have hl := le_mul_of_one_le_left hx hw
  have hz := mul_le_mul_of_nonneg_left hq (Dual.gcn s.main)
  rw [mul_add] at hz
  refine le_trans (add_le_add ((add_le_add le_rfl hl).trans hz)
    (nmk (fun a ha => tab a (List.mem_append_left _ ha)) ok)) ?_
  unfold budget Dual.val Dual.unit rat
  push_cast
  exact le_of_eq (by ring)
end ahk.Certificate.a9e.a9c.aAy.kRX
end
section
namespace ahk.Certificate.a9e.a9c.aAy.hEF
open ahk.Dual
def aA8(m:avX)(stop:ℕ):Quote:=
 let p:bGG:=⟨stop,m.law.pay (stop-215000) 0,0,0,0,0,0,0,265*unit,0,0⟩
 hHR.extend (p.quote m.law.hi) 0 0
def charge(m:avX)(p:Part)(k:ℕ):Quote:=
 let f:=m.law.fixed k (m.aEe p)
 hHR.extend (f.quote m.law.hi) 0 0
def run(m:avX)(sc:gil.Score)(s:Script):ℕ→ Part→ℕ→Bool
 | 0,_,_=>false
 | n+1,p,i=>
  let c:=s.op i
  if c%4=0 then decide (10000000000000000≤ sc (charge m p s.kind) (fun _=>0))
  else
   let j:=(p.i+p.j)/2
   run m sc s n {p with j:=j} (i+1) &&
   run m sc s n {p with i:=j} (i+c/4)
def fits(m:avX)(sc:gil.Score)(s:Script):Bool:=
 run m sc s 30 (m.hHU s) 0
def small(m:avX):Bool:=
 hJ8 (m.n+1) (fun j=>decide (2100000000≤(m.row j).J)) &&
 decide (m.law.tax.s≤210000000∧22000≤ m.law.slope∧m.law.goal≤2100000)
theorem kRl{m:avX}(hs:small m=true):fE4.kRs m:=by
 rw[small,Bool.and_eq_true,hJ9,decide_eq_true_eq] at hs
 exact⟨fun j hj=>of_decide_eq_true (hs.1 j (Nat.lt_succ_of_le hj)),hs.2.1,hs.2.2.1,hs.2.2.2⟩
end ahk.Certificate.a9e.a9c.aAy.hEF
end

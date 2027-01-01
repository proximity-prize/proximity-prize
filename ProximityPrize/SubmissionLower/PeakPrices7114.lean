import ProximityPrize.SubmissionLower.RevisedBases
import ProximityPrize.SubmissionLower.Sky096
import ProximityPrize.SubmissionLower.RevisedMoves
import ProximityPrize.SubmissionLower.RevisedGates
import ProximityPrize.SubmissionLower.RevisedToll
import ProximityPrize.SubmissionLower.PeakForest7114
import ProximityPrize.SubmissionLower.PeakLedger7114
import ProximityPrize.SubmissionLower.PeakCoupons7114
import ProximityPrize.SubmissionLower.RibbonTiny
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionLower.PeakBridge18
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option synthInstance.maxHeartbeats 100000
/- AtlasPowerGrowth71 -/
noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Koala73.Geometry
open scoped Classical
variable{σ K L:Type} [Field K][Field L][Algebra K L]
local notation "R" => MvPolynomial σ K
variable{A B:Submodule K (MvPolynomial σ K)}{φ:MvPolynomial σ K →ₐ[K] L}
variable{P:Ideal (MvPolynomial σ K)}{n:ℕ}
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
theorem lead_monomial(n a:ℕ):
  Coeff (fun i:ℕ=>(↑(a*i^n):ℤ)) n ((n.factorial:ℤ)*a):=by
 induction n with
 | zero=>exact⟨0,by simp⟩
 | succ n ih=>
  have h:=coeff_affine ih 1 0
  convert h using 1
  · ext m;simp[pow_succ];ring
  · simp[Nat.factorial_succ];ring
theorem growth_from_coeff{f:ℕ→ℕ}{r:ℤ}
  (hc:Coeff (fun i=> ↑(f i)) n r)(hr:0<r):Growth f n:=by
 constructor
 · let a:=r.toNat+1
   have ha:r<(n.factorial:ℤ)*a:=by
    have hp:(1:ℤ)≤n.factorial:=by exact_mod_cast Nat.factorial_pos n
    have hl:r<(a:ℤ):=by unfold a;omega
    exact hl.trans_le (le_mul_of_one_le_left (by positivity) hp)
   obtain⟨k,hk⟩:=coeff_plus (lead_monomial n a) (scale_coeff hc (-1))
   obtain⟨p,hp⟩:=eventually_positive (d:=n)
    (f:=fun i=>(↑(a*i^n):ℤ)+(-1)*(f i:ℤ))
    (show ∃k, ∀i≥k,_ from ⟨k,fun i hi=>by rw[hk i hi];omega⟩)
   exact⟨p,a,fun i hi=>by have:=hp i hi;omega⟩
 · rintro j rfl ⟨m,b,hb⟩
   have hl:=hc.compare (coeff_up (lead_monomial j b) (Nat.lt_succ_self j))
    ⟨m,fun i hi=>by exact_mod_cast hb i hi⟩
   omega
end
/- AtlasPrimeGrowth71 -/
section
theorem Ratios.cover(h:Ratios φ)
  {A:Submodule K L}
  (hA : (1:L) ∈ A) (vars : ∀ i, φ («X» i) ∈ A) : Cover A := by
 have hp (f:MvPolynomial σ K):∃m:ℕ,φ f∈A^m:=by
  induction f using MvPolynomial.induction_on with
  | C a=>
   refine⟨0,?_⟩
   rw[show C a=algebraMap K (MvPolynomial σ K) a from rfl,φ.commutes]
   simp
  | add p q h1 h2=>
   obtain⟨m,hm⟩:=h1
   obtain⟨n,hn⟩:=h2
   refine⟨max m n,?_⟩
   rw[map_add]
   exact Submodule.add_mem _ (pow_inc hA (le_max_left _ _) hm) (pow_inc hA (le_max_right _ _) hn)
  | mul_X p i h1=>
   obtain⟨m,hm⟩:=h1
   refine⟨m+1,?_⟩
   rw[map_mul,pow_succ]
   exact Submodule.mul_mem_mul hm (vars i)
 apply cover_from_ratios
 intro x
 obtain⟨p,q,hq,rfl⟩:=h x
 obtain⟨m,hm⟩:=hp p
 obtain⟨n,hn⟩:=hp q
 refine⟨max m n,φ q,hq,pow_inc hA (le_max_right _ _) hn,?_⟩
 rw[mul_div_cancel₀ _ hq]
 exact pow_inc hA (le_max_left _ _) hm
theorem rank_table(φ:R →ₐ[K] L)(A B:Submodule K R)
  [Module.Finite K A][Module.Finite K B]:
  H (A.map φ.toLinearMap) (B.map φ.toLinearMap)=ranks A B (RingHom.ker φ):=by
 funext i j
 have he:Atlas71.cell (A.map φ.toLinearMap) (B.map φ.toLinearMap) (i,j) =
   (cell A B i j).map φ.toLinearMap:=by
  change (A.map φ.toLinearMap)^i*(B.map φ.toLinearMap)^j=_
  rw[←scaled_plain,←scaled_plain φ B,scaled_pow,scaled_pow,scaled_prod,
    one_pow,one_pow,one_mul,scaled_plain,cell]
 rw[H,Hilb,he,ranks,col_ker]
theorem rank_col(φ:R →ₐ[K] L)(A:Submodule K R)
  (h:Good A)(i:ℕ):
  col (RingHom.ker φ) (A^i)=term (A.map φ.toLinearMap) i:=by
 have:=(h.pow i).2
 rw[col_ker,term,Rk,←scaled_plain φ A,scaled_pow,one_pow,scaled_plain]
theorem prime_growth[Finite σ][Infinite K](φ:R →ₐ[K] L)(h:Good A)(ha:Ample A):
  Growth (Rk (A.map φ.toLinearMap)) (dim (RingHom.ker φ)):=by
 have:=h.2
 have h':=pure_symbol (RingHom.ker φ) h ha le_rfl
 simp_rw [rank_col φ A h] at h'
 apply growth_from_coeff h'
 have hp:=deg_positive (RingHom.ker_isPrime φ).ne_top h ha
 rw[deg,mixed] at hp
 exact_mod_cast hp
end
/- AtlasPrimeIndex71 -/
section
variable[Fintype σ][Infinite K]
theorem geom_pair_degree(hm:Ratios φ)(ha:Ample A)(hA:Good A)
  (hB:Good B)(hx:∀i,MvPolynomial.X i∈A)(hy:∀i,MvPolynomial.X i∈B)
  {u v:ℕ}(hg:Growth (Rk (A.map φ.toLinearMap)) (u+v))
  (hd:dim (RingHom.ker φ)≤u+v):
  ∃r:ℕ,Degree (H (A.map φ.toLinearMap) (B.map φ.toLinearMap)) u v r ∧
   mixed (RingHom.ker φ) (List.replicate v B ++ List.replicate u A)=r:=by
 have h₁:(1:L)∈A.map φ.toLinearMap:=⟨1,hA.1,map_one φ⟩
 have h₂:(1:L)∈B.map φ.toLinearMap:=⟨1,hB.1,map_one φ⟩
 have:=hA.2
 have:=hB.2
 obtain⟨r,_,hr⟩:=degree_exists h₁ h₂
  (hm.cover h₁ (fun i=>Submodule.mem_map_of_mem (hx i)))
  (hm.cover h₂ (fun i=>Submodule.mem_map_of_mem (hy i))) u v hg
 refine⟨r,hr,?_⟩
 obtain⟨k,hk⟩:=symbol_pair ha hA hB hd
 obtain⟨t,ht⟩:=hr
 have he:=rank_table φ A B
 rw[he] at ht
 have h:=(hk (t+k) (t+k) (by omega) (by omega)).symm.trans
  (ht _ _ (by omega) (fun _=>by omega) (fun _=>by omega))
 rw[mixed,h,Int.cast_natCast]
theorem geom_index_gen(hm:Ratios φ)(hA:Good A)(hB:Good B)
  (hx:∀i,MvPolynomial.X i∈A)(hy:∀i,MvPolynomial.X i∈B)
  (hg:Growth (Rk (A.map φ.toLinearMap)) (n+2))
  (hd:dim (RingHom.ker φ)≤n+2):
  mixed (RingHom.ker φ) (List.replicate (n+2) A) *
   mixed (RingHom.ker φ) (B::B::List.replicate n A) ≤
   mixed (RingHom.ker φ) (B::List.replicate (n+1) A)^2:=by
 have h₁:(1:L)∈A.map φ.toLinearMap:=⟨1,hA.1,map_one φ⟩
 have h₂:(1:L)∈B.map φ.toLinearMap:=⟨1,hB.1,map_one φ⟩
 have:=hA.2
 have:=hB.2
 have hf (u v:ℕ):=geom_pair_degree hm (ample_coords hA.1 hx) hA hB hx hy (u:=u) (v:=v)
 obtain⟨r,hr,pr⟩:=hf (u:=n+2) (v:=0) hg hd
 obtain⟨s,hs,ps⟩:=hf (u:=n+1) (v:=1) hg hd
 obtain⟨t,ht,pt⟩:=hf (u:=n) (v:=2) hg hd
 have he:=mixed_index h₁ h₂
  (hm.cover h₁ (fun i=>Submodule.mem_map_of_mem (hx i)))
  (hm.cover h₂ (fun i=>Submodule.mem_map_of_mem (hy i))) n 0 hg hr hs ht
 simp only[List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append] at pr ps pt ⊢
 rw[pr,pt,ps]
 exact_mod_cast he
theorem geom_index_any(hm:Ratios φ)(hA:Good A)(hB:Good B)
  (hx:∀i,MvPolynomial.X i∈A)(hg:Growth (Rk (A.map φ.toLinearMap)) (n+2))
  (hd:dim (RingHom.ker φ)≤n+2):
  mixed (RingHom.ker φ) (List.replicate (n+2) A) *
   mixed (RingHom.ker φ) (B::B::List.replicate n A) ≤
   mixed (RingHom.ker φ) (B::List.replicate (n+1) A)^2:=by
 have hy:∀i,MvPolynomial.X i∈A*B:=fun i=>le_prod hB.1 (hx i)
 have h:=geom_index_gen hm hA (hA.mul hB) hx hy hg hd
 have hl:=ProperList.replicate hA n
 have hs:dim (RingHom.ker φ)≤(A::List.replicate n A).length+1:=by simpa using hd
 have hb:dim (RingHom.ker φ)≤(B::List.replicate n A).length+1:=by simpa using hd
 have ht:dim (RingHom.ker φ)≤(A*B::List.replicate n A).length+1:=by simpa using hd
 simp only[List.replicate_succ] at h ⊢
 rw[mixed_mul (hl.cons (hA.mul hB)) ht hA hB,
  mixed_perm ((hl.cons (hA.mul hB)).cons hA) (by simpa using hd) (List.Perm.swap _ _ _),
  mixed_perm ((hl.cons (hA.mul hB)).cons hB) (by simpa using hd) (List.Perm.swap _ _ _),
  mixed_mul (hl.cons hA) hs hA hB,mixed_mul (hl.cons hB) hb hA hB,
  mixed_perm ((hl.cons hB).cons hA) (by simpa using hd) (List.Perm.swap _ _ _)] at h
 linarith only[h]
theorem prime_index(hp:P.IsPrime)(hA:Good A)(hB:Good B)
  (hx:∀i,MvPolynomial.X i∈A)(hd:dim P=n+2):
  mixed P (List.replicate (n+2) A) *
   mixed P (B::B::List.replicate n A) ≤
   mixed P (B::List.replicate (n+1) A)^2:=by
 have hu:=prime_growth (geomPoint P) hA (ample_coords hA.1 hx)
 have h:=geom_index_any (geom_ratios P) hA hB hx (n:=n)
 rw[ker_geomPoint,hd] at hu
 rw[ker_geomPoint] at h
 exact h hu hd.le
end
end Atlas71.Multi
end
namespace Iris71.Motion
set_option maxHeartbeats 2000000
theorem dominant_square(a b c:ℚ)
  (h:∀n:ℕ,(n:ℚ)^2*a≤((n:ℚ)*b+c)^2):a≤b^2:=by
 by_contra! hn
 have hp:=sub_pos.mpr hn
 obtain⟨n,hn⟩:=exists_nat_gt (max 1 ((2*b*c+c^2)/(a-b^2)))
 have ha:1<(n:ℚ):=lt_of_le_of_lt (le_max_left _ _) hn
 have hb:=(div_lt_iff₀ hp).mp (lt_of_le_of_lt (le_max_right _ _) hn)
 have hc:=mul_lt_mul_of_pos_left hb (show 0<(n:ℚ) by linarith only [ha])
 linarith only[h n,hc,mul_nonneg (sub_nonneg.mpr ha.le) (sq_nonneg c)]
theorem surface_reverse{w x t v u:ℚ}
  (hw:0≤w)(hu:0<u)(hwy:w≤v)(hvx:2*v≤x)
  (hi:w*(u^2*x+2*u*v*t)≤(u*v+v*u)^2):
  w*(t+u)≤x*u:=by
 rcases hw.eq_or_lt with he|he
 · rw[←he,zero_mul]
   exact mul_nonneg (by linarith only[hw,hwy,hvx]) hu.le
 have hv:=he.trans_le hwy
 apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (by norm_num:(0:ℚ)<2) hu) hv)
 linarith only[hi,mul_le_mul_of_nonneg_left hvx (mul_nonneg hw (sq_nonneg u)),
  mul_le_mul_of_nonneg_left hvx (mul_nonneg (mul_nonneg (by norm_num:(0:ℚ)≤2)
   (sq_nonneg u)) hv.le)]
end Iris71.Motion
noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Koala73.Geometry
open scoped Classical
variable{σ K:Type} [Field K][Fintype σ][Infinite K]
variable{A B C:Submodule K (MvPolynomial σ K)}{P:Ideal (MvPolynomial σ K)}
set_option maxHeartbeats 3000000
set_option maxRecDepth 23000
private theorem ix_single(h:Good A):ProperList [A]:=by simpa[ProperList] using h
private theorem ix_swap(hh:dim P=2)(ha:Good A)(hb:Good B):
  mixed P [A,B]=mixed P [B,A]:=
 mixed_perm ((ix_single hb).cons ha) hh.le (List.Perm.swap _ _ [])
private theorem ix_nat(hh:dim P=2)(ha:Good A)(hb:Good B):
  ∃n:ℕ,mixed P [A,B]=n:=by
 have h:=symbol_lower (I:=P) ((ix_single hb).cons ha) hh.le
 refine⟨(symbol P [A,B]).toNat,?_⟩
 unfold mixed
 rw[←Int.cast_natCast,Int.toNat_of_nonneg h]
theorem motion_index(hp:P.IsPrime)(hh:dim P=2)(ha:Good A)(hb:Good B):
  mixed P [A,A]*mixed P [B,B]≤ mixed P [A,B]^2:=by
 let L:=standard σ K
 have hl:Good L:=standard_good _ _
 apply Iris71.Motion.dominant_square _ _ (mixed P [L,B])
 intro n
 have hn:=ha.pow n
 have hq:=hn.mul hl
 have hsub:A^n≤A^n*L:=le_prod hl.1
 have hx:∀i,MvPolynomial.X i∈A^n*L:=by
  rw[mul_comm]
  exact fun i=>le_prod hn.1 (show MvPolynomial.X i∈L from
   by simp[L,standard,mem_restrictTotalDegree])
 have hh₁:=prime_index hp hq hb hx (n:=0) hh
 change mixed P [A^n*L,A^n*L]*mixed P [B,B]≤ mixed P [B,A^n*L]^2 at hh₁
 rw[ix_swap hh hb hq,mixed_mul (ix_single hb) hh.le hn hl,
  mixed_pow (ix_single hb) hh.le ha] at hh₁
 have hle:(n:ℚ)^2*mixed P [A,A]≤ mixed P [A^n*L,A^n*L]:=by
  have hs:=mixed_mono (ix_single hn) hh.le hn hq hsub
  rw[ix_swap hh hq hn] at hs
  have ht:=hs.trans (mixed_mono (ix_single hq) hh.le hn hq hsub)
  rw[mixed_pow (ix_single hn) hh.le ha,ix_swap hh ha hn,
   mixed_pow (ix_single ha) hh.le ha] at ht
  linarith only[ht]
 rw[←mul_assoc]
 exact(mul_le_mul_of_nonneg_right hle
  (mixed_nonneg ((ix_single hb).cons hb) hh.le)).trans hh₁
theorem motion_reverse_pair(hp:P.IsPrime)(hh:dim P=2)
  (ha:Good A)(hb:Good B)(hc:Good C)
  (hu:0< mixed P [A,C])
  (h₁:mixed P [A,A]≤ mixed P [A,B])
  (h₂:2*mixed P [A,B]≤ mixed P [B,B]):
  mixed P [A,A]*(mixed P [B,C]+mixed P [A,C])≤ mixed P [B,B]*mixed P [A,C]:=by
 obtain⟨u,he⟩:=ix_nat hh ha hc
 obtain⟨v,hf⟩:=ix_nat hh ha hb
 let D:=B^u*C^v
 have hbu:=hb.pow u
 have hcv:=hc.pow v
 have hd:Good D:=hbu.mul hcv
 have hw:=mixed_nonneg ((ix_single ha).cons ha) hh.le
 have ht:=mixed_nonneg ((ix_single hc).cons hc) hh.le (I:=P)
 have h₃:=motion_index hp hh ha hd
 have hsum {E:Submodule K (MvPolynomial σ K)} (h:Good E):
   mixed P [E,D]=(u:ℚ)*mixed P [B,E]+v*mixed P [C,E]:=by
  rw[ix_swap hh h hd]
  unfold D
  rw[mixed_mul (ix_single h) hh.le hbu hcv,mixed_pow (ix_single h) hh.le hb,
   mixed_pow (ix_single h) hh.le hc]
 rw[hsum hd,hsum hb,hsum hc,hsum ha,ix_swap hh hc hb,
  ix_swap hh hb ha,ix_swap hh hc ha,←he,←hf] at h₃
 apply Iris71.Motion.surface_reverse hw hu h₁ h₂
 linarith only[h₃,mul_nonneg (mul_nonneg hw (sq_nonneg (mixed P [A,B]))) ht]
end Atlas71.Multi
end
section
set_option maxHeartbeats 1250000
/- IrisGeoDirectPlane -/
section
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
variable{Z₀:Ideal R}{F:R}{d:ℕ}{k u l w:ℚ}
local notation "U" => axisU
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem row_plane_low(q:PlaneLaw Z₀ F d)(hp:Z₀.IsPrime)(hd:dim Z₀=3)
  (hi:seedIdeal Z₀= ⊥)(hv:dim (planeIdeal Z₀)=3)(hx:1≤planeX F)
  (hy:planeY F=1)(hu:0≤u)(hl:0≤l):
  row (planeX F) (planeY F) (planeHeight F) k u l w (graphArea Z₀) ≤
   u*(indexX Z₀+graphArea Z₀ B₁ B₁)+l*(indexS Z₀+planeX F*indexX Z₀)+
   reciprocal k*extra (planeX F) (planeY F) (depthM Z₀) (depthN Z₀) w:=by
 have hs:=seed_first hi
 have hw:=graph_width hp hd hv
 rw[graph_height q] at hw
 have hₓ:(1:ℚ)≤planeX F:=by exact_mod_cast hx
 have hU:graphArea Z₀ U S=(d:ℚ)*planeY F:=(graph_seed hp hd hs axisU_good).trans q.value
 have hL:graphArea Z₀ B₁ S=(d:ℚ)*planeX F:=(graph_seed hp hd hs (frame_good ..)).trans q.total
 have hM:graphArea Z₀ B₂ S=2*depthM Z₀:=by
  rw[graph_seed hp hd hs (frame_good ..),depthM];ring
 have hv':graphArea Z₀ B₂ U=indexX Z₀:=rfl
 rw[row,hU,hL,hM,hv',graph_height q]
 apply add_le_add
 · apply add_le_add
   · apply mul_le_mul_of_nonneg_left _ hu
     rw[hy,Nat.cast_one]
     exact le_of_eq (by ring)
   apply mul_le_mul_of_nonneg_left _ hl
   linarith only[graph_pair hd,mul_le_mul_of_nonneg_left hw
    (show 0≤(planeX F:ℚ)-1/2 by linarith only[hₓ])]
 rw[extra,depth_value q]
 exact le_of_eq (by ring)
end Iris71.Geo.Flow
end
end
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Hollow
open Koala73.Geometry MvPolynomial Finset Flow Ruling Atlas71 Atlas71.Multi Atlas71.Last Iris71.Certificate.Corridor.Section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "v" => MvPolynomial.X
/- IrisHollowSlots -/
section
variable{P:Ideal R}{n m k:ℕ}{axis:Bool}
abbrev view(e:Fin n→Fin 5) (P:Ideal R):=
 P.comap (rename e:MvPolynomial (Fin n) Ω →ₐ[Ω] R)
theorem nested(P:Ideal R)(e:Fin m→Fin 5)(f:Fin n→Fin m):
  (view e P).comap (rename f:MvPolynomial (Fin n) Ω →ₐ[Ω] _)=view (e ∘ f) P:=by
 ext g
 simp only[view,Ideal.mem_comap,rename_rename]
theorem lower(hp:P.IsPrime)(e:Fin n→Fin 5)(f:Fin m→Fin 5)
  (h:∀i, ∃j,f j=e i):dim (view e P)≤dim (view f P):=by
 choose k hk using h
 have he:f ∘ k=e:=funext hk
 have hq:(view f P).IsPrime:=hp.comap _
 have hd:=dim_pullback (rename k) hq
 rw[nested,he] at hd
 exact hd
theorem equal(hp:P.IsPrime)(e:Fin n→Fin 5)(f:Fin m→Fin 5)
  (h:∀i, ∃j,f j=e i)(h':∀i, ∃j,e j=f i):
  dim (view e P)=dim (view f P):=
 (lower hp e f h).antisymm (lower hp f e h')
def reorder:Fin 5→Fin 5:= ![0,3,4,1,2]
def swapJets:Fin 5→Fin 5:= ![0,2,1,3,4]
def three:Fin 3→Fin 5:= ![0,3,4]
abbrev swapped(P:Ideal R):=view swapJets P
abbrev sorted(P:Ideal R):=view reorder P
theorem full_dim(hp:P.IsPrime)(e:Fin 5→Fin 5)(he:Function.Surjective e):
  dim (view e P)=dim P:=by
 have h:=equal hp e id (fun i=>⟨e i,rfl⟩) he
 have h₀:view id P=P:=by ext x;simp[view]
 rwa[h₀] at h
theorem sorted_dim(hp:P.IsPrime):dim (sorted P)=dim P:=
 full_dim hp _ (fun i=>⟨(![0,3,4,1,2]:Fin 5→Fin 5) i,by fin_cases i<;>rfl⟩)
theorem swapped_dim(hp:P.IsPrime):dim (swapped P)=dim P:=
 full_dim hp _ (fun i=>⟨swapJets i,by fin_cases i<;>rfl⟩)
theorem seed_lower(h:Parent P axis)(e:Fin n→Fin 5)
  (he:∀i, ∃j,e j=seedSlot slots i):2≤dim (view e P):=by
 have hh:=lower h.prime (seedSlot slots) e he
 change dim (seedIdeal P)≤_ at hh
 rwa[h.seeds,dim_zero_ideal,Fintype.card_fin] at hh
theorem plane_lower(h:Parent P axis):2≤dim (planeIdeal P):=by
 apply seed_lower h planeVar
 intro i;fin_cases i
 · exact⟨2,rfl⟩
 exact⟨3,rfl⟩
theorem three_dim(h:Parent P axis)(hv:dim (planeIdeal P)=2):
  dim (view three P)=2:=by
 apply le_antisymm
 · rw[←hv]
   exact lower h.prime three planeVar (fun i=>⟨(![0,2,3]:Fin 3→Fin 4) i,
    by fin_cases i<;>rfl⟩)
 exact seed_lower h three (fun i=>⟨i.succ,by fin_cases i<;>rfl⟩)
end
section
variable{P:Ideal R}{axis:Bool}{F:R}{d:ℕ}
/- IrisHollowPlane -/
section
theorem sorted_jets(P:Ideal R):jetIdeal (sorted P)=view three P:=by
 have he:reorder ∘ xSlot slots=three:=by funext i;fin_cases i<;>rfl
 rw[←he]
 exact nested ..
theorem reordered_three(hp:P.IsPrime):
  dim (removeOne 3 (sorted P))=dim (planeIdeal P):=by
 unfold removeOne sorted projectVar
 rw[nested]
 exact equal hp (reorder ∘ retainVar 3) planeVar
  (fun i=>⟨(![0,2,3,1]:Fin 4→Fin 4) i,by fin_cases i<;>rfl⟩)
  (fun i=>⟨(![0,3,1,2]:Fin 4→Fin 4) i,by fin_cases i<;>rfl⟩)
theorem reordered_four(hp:P.IsPrime):
  dim (removeOne 4 (sorted P))=dim (planeIdeal (swapped P)):=by
 unfold removeOne sorted projectVar planeIdeal swapped
 rw[nested,nested]
 exact equal hp (reorder ∘ retainVar 4) (swapJets ∘ planeVar)
  (fun i=>⟨(![0,2,3,1]:Fin 4→Fin 4) i,by fin_cases i<;>rfl⟩)
  (fun i=>⟨(![0,3,1,2]:Fin 4→Fin 4) i,by fin_cases i<;>rfl⟩)
theorem replane(h:Parent P axis)(hv:dim (planeIdeal P)=2):
  dim (planeIdeal (swapped P))=3:=by
 have hs:(sorted P).IsPrime:=h.prime.comap _
 have hd:dim (removeOne 3 (sorted P))<dim (sorted P):=by
  rw[reordered_three h.prime,hv,sorted_dim h.prime,h.size]
  decide
 rw[←reordered_four h.prime,extra_t hs hd,sorted_jets,cylinder_dim
  (I:=view three P) (h.prime.comap _),three_dim h hv]
theorem three_inj:Function.Injective three:=by
 intro i j;fin_cases i<;>fin_cases j<;>decide
theorem no_slope(h:Parent P axis)(hv:dim (planeIdeal P)=2)
  (q:PlaneLaw (swapped P) F d):planeY F=0:=by
 obtain⟨p,hp,he⟩:=prime_view h.prime three_inj
  (show dim (view three P)+1=Fintype.card (Fin 3) by rw[three_dim h hv,Fintype.card_fin])
 have hm:rename three p∈P:=by
  change p∈view three P
  rw[view,he]
  exact Ideal.mem_span_singleton_self _
 have hu:swapJets ∘ three=three:=by funext i;fin_cases i<;>rfl
 have hs:rename three p∈swapped P:=by
  rw[swapped,view,Ideal.mem_comap,rename_rename,hu]
  exact hm
 have hz (i:Fin 5) (hi:i=1∨i=2):degreeOf i (rename three p)=0:=by
  by_contra hh
  obtain⟨j,_,hj⟩:=mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hh)
  subst i
  fin_cases j<;>revert hi<;>decide
 exact Nat.eq_zero_of_le_zero ((var_dvd 1 ((q.test _ (hz 2 (.inr rfl))).mp hs)
  hp.ne_zero).trans (hz 1 (.inl rfl)).le)
theorem stable(hw:degreeOf 2 F=0)(hy:planeY F=0):
  rename swapJets F=F:=by
 obtain⟨p,hp⟩:=exists_rename_eq_of_vars_subset_range F three three_inj (by
  intro i hi
  have hn:=mem_vars_iff_degreeOf_ne_zero.mp hi
  fin_cases i
  · exact⟨0,rfl⟩
  · exact(hn hy).elim
  · exact(hn hw).elim
  · exact⟨1,rfl⟩
  exact⟨2,rfl⟩)
 have hu:swapJets ∘ three=three:=by funext i;fin_cases i<;>rfl
 rw[←hp,rename_rename,hu]
theorem scalar_mem(q:PlaneLaw (swapped P) F d)(hy:planeY F=0):F∈P:=by
 have hh:=q.mem
 rwa[swapped,view,Ideal.mem_comap,stable q.free hy] at hh
theorem swapped_law(h:Parent P axis)(hv:dim (planeIdeal P)=2):
  ∃F d,PlaneLaw (swapped P) F d∧planeY F=0∧F∈P:=by
 obtain⟨F,d,q⟩:=plane_law (P:=swapped P) (h.prime.comap _)
  ((swapped_dim h.prime).trans h.size) (replane h hv)
 exact⟨F,d,q,no_slope h hv q,scalar_mem q (no_slope h hv q)⟩
end
/- IrisHollowWidth -/
section
variable{l:List System}
open Iris71.Height
abbrev flipMap:R →ₐ[Ω] R:=rename swapJets
theorem swap_inj:Function.Injective swapJets:=by
 intro i j;fin_cases i<;>fin_cases j<;>decide
theorem carry_axis(i:Fin 5)(hi:swapJets i=i):
  carry flipMap (varied Ω (v i:R))=varied Ω (v i:R):=by
 simp[carry,flipMap,varied,Submodule.map_span,hi]
theorem carry_u:carry flipMap axisU=axisU:=carry_axis _ rfl
theorem carry_s:carry flipMap S=S:=by rw[S_varied,carry_axis _ rfl]
theorem carry_t:carry flipMap T=T:=by rw[T_varied,carry_axis _ rfl]
theorem carry_frame:carry flipMap (frame 1 1)≤frame 1 2:=by
 rintro _ ⟨f,hf,rfl⟩
 change rename swapJets f∈frame 1 2
 rw[frame,boxSpace,mem_restrictSupport_iff]
 intro m hm
 rw[Finset.mem_coe,support_rename_of_injective swap_inj] at hm
 obtain⟨a,ha,rfl⟩:=Finset.mem_image.mp hm
 change f∈frame 1 1 at hf
 rw[frame,boxSpace,mem_restrictSupport_iff] at hf
 have h₁:a 0+a 1+a 2≤1:=(hf ha).1
 have h₂:a 3≤0:=(hf ha).2.2 0
 have h₃:a 4≤0:=(hf ha).2.2 1
 have he (i:Fin 5):Finsupp.mapDomain swapJets a (swapJets i)=a i:=
  Finsupp.mapDomain_apply_of_injective swap_inj _ _
 let b:=Finsupp.mapDomain swapJets a
 change b (swapJets 0)+b (swapJets 2)+b (swapJets 1)≤1 ∧
  b (swapJets 2)+2*b (swapJets 1)≤2∧ ∀j:Fin 2,b (seedSlot slots j)≤_
 unfold b
 simp only[he]
 refine⟨by omega,by clear * - h₁; omega,?_⟩
 intro j
 fin_cases j
 · exact(he 3).trans_le h₂
 exact(he 4).trans_le h₃
theorem projected(hp:P.IsPrime)(hd:dim P=3)(hl:ProperList l)(hn:l.length=3):
  mixed (swapped P) l≤ mixed P (l.map (carry flipMap)):=by
 have he:dim P=dim (P.comap flipMap):=(swapped_dim hp).symm
 have h₀:dim (P.comap flipMap)≤l.length:=by rw[←he,hd,hn]
 obtain⟨e,h₁,h₂⟩:=projection_degree hp flipMap he
 rw[h₂ l hl h₀]
 exact le_mul_of_one_le_left (mixed_nonneg hl h₀) (by exact_mod_cast h₁)
theorem front_scale_gen(hd:dim P=3)(hl:ProperList l)(hn:l.length=2)
  (k:ℕ)(h₀:k≤14448):
  k*mixed P (carry flipMap (frame 1 1)::l) ≤ mixed P («Y»::l) := by
 have hd':dim P≤l.length+1:=by rw[hd,hn]
 have h₁:=mixed_mono hl hd' (carry_good _ (frame_good 1 1)) (frame_good 1 2) carry_frame
 have hy : Good «Y» := frame_good 88024 28896
 have h₂:=frame_power (n:=k) (d:=1) (w:=2) (m:=1) (by omega) (by omega)
 have h₃:=mixed_mono hl hd' ((frame_good 1 2).pow k) (hy.pow 1) h₂
 rw[mixed_pow hl hd' (frame_good 1 2),pow_one] at h₃
 exact(mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg k)).trans h₃
theorem front_scale(hd:dim P=3)(hl:ProperList l)(hn:l.length=2):
  14448*mixed P (carry flipMap (frame 1 1)::l) ≤ mixed P («Y»::l) := by
 simpa only[Nat.cast_ofNat] using front_scale_gen hd hl hn 14448 le_rfl
theorem base_scale_gen(hd:dim P=3)(hl:ProperList l)(hn:l.length=2)
  (k:ℕ)(hk:k≤88024):
  k*mixed P (axisU::l) ≤ mixed P («Y»::l) := by
 have hd':dim P≤l.length+1:=by rw[hd,hn]
 have hy : Good «Y» := frame_good 88024 28896
 have h₂:=(axisU_cap k).trans
  (frame_power (n:=k) (d:=1) (w:=0) (m:=1) (by omega) (by omega))
 have h₃:=mixed_mono hl hd' (axisU_good.pow k) (hy.pow 1) h₂
 rw[mixed_pow hl hd' axisU_good,pow_one] at h₃
 exact h₃
theorem base_scale(hd:dim P=3)(hl:ProperList l)(hn:l.length=2):
  88024*mixed P (axisU::l) ≤ mixed P («Y»::l) := by
 simpa only[Nat.cast_ofNat] using base_scale_gen hd hl hn 88024 le_rfl
end
/- IrisHollowDegrees -/
section
open Iris71.Height
open Iris71.Dual (θ)
theorem scalar_degree(h:Parent P axis)(q:PlaneLaw (swapped P) F d):
  (θ/2)*(planeX F:ℚ)≤degreeG P:=by
 have hl:ProperList [S,T]:=(proper1 T_good).cons S_good
 have hu:=projected h.prime h.size (hl.cons (frame_good 1 1)) rfl
 simp only[List.map_cons,List.map_nil,carry_s,carry_t,q.total] at hu
 have hd:=front_scale h.size hl rfl
 have he:(planeX F:ℚ)≤d*(planeX F:ℚ):=
  le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast q.pos)
 unfold θ degreeG
 linarith only[he,hu,hd]
theorem scalar_side(h:Parent P axis){L:System}(hl:Good L)(hc:carry flipMap L=L)
  (hw:mixed (swapped P) [axisU,frame 1 1,L]=mixed (swapped P) [frame 1 1,frame 1 1,L]):
  θ/2*mixed (swapped P) [frame 1 1,frame 1 1,L] ≤ mixed P [«Y»,«Y»,L]/88024^2 := by
 have hv:=frame_good 1 1
 have hy : Good «Y» := frame_good ..
 have hp:=proper1 hl
 have h₀:=projected h.prime h.size ((hp.cons hv).cons axisU_good) rfl
 simp only[List.map_cons,List.map_nil,carry_u,hc,hw] at h₀
 have h₁:=base_scale h.size (hp.cons (carry_good flipMap hv)) rfl
 rw[three_swap h.size hy (carry_good flipMap hv) hl] at h₁
 have h₂:=front_scale h.size (hp.cons hy) rfl
 unfold θ
 linarith only[h₀,h₁,h₂]
theorem scalar_heights(h:Parent P axis)(hv:dim (planeIdeal P)=2)
  (q:PlaneLaw (swapped P) F d):
  (θ/2)*(planeB F:ℚ)≤degreeI P∧(θ/2)*(planeA F:ℚ)≤degreeJ P:=by
 obtain⟨h₁,h₂⟩:=plane_widths (P:=swapped P) (h.prime.comap _)
  ((swapped_dim h.prime).trans h.size) (replane h hv)
 have hi:=scalar_side h S_good carry_s h₁
 have hj:=scalar_side h T_good carry_t h₂
 rw[q.first] at hi
 rw[q.second] at hj
 have hm (n:ℕ):(θ/2)*(n:ℚ)≤(θ/2)*(d*(n:ℚ)):=
  mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _)
   (by exact_mod_cast q.pos)) (by norm_num[θ])
 exact⟨(hm _).trans hi,(hm _).trans hj⟩
end
/- IrisHollowStatic -/
section
variable{f:JetRing}{i j:ℕ}
def lastW:Fin 5→Fin 5:= ![0,1,3,4,2]
def lastJet:Fin 3→Fin 5:= ![0,1,4]
def firstPair:Fin 2→Fin 4:= ![0,1]
theorem end_base(P:Ideal R):base (n:=4) (view lastW P)=planeIdeal P:=by
 have he:lastW ∘ (Fin.castSucc:Fin 4→Fin 5)=planeVar:=by
  funext i;fin_cases i<;>rfl
 rw[base,incl,nested,he]
 rfl
theorem end_dim(hp:P.IsPrime):dim (view lastW P)=dim P:=
 full_dim hp _ (fun i=>⟨(![0,1,4,2,3]:Fin 5→Fin 5) i,by fin_cases i<;>rfl⟩)
theorem last_roll(f:JetRing):
  roll Ω 4 (rename lastJet f) =
   Polynomial.map (rename firstPair:PairRing →ₐ[Ω] Ring4).toRingHom (roll Ω 2 f):=by
 let h:=(roll Ω 4).toAlgHom.comp (rename lastJet)
 let h':=(Polynomial.mapAlgHom (rename firstPair)).comp (roll Ω 2).toAlgHom
 have he:h=h':=by
  ext i:1
  change roll Ω 4 (rename lastJet (v i)) =
   Polynomial.map (rename firstPair:PairRing →ₐ[Ω] Ring4).toRingHom (roll Ω 2 (v i))
  induction i using Fin.lastCases with
  | last=>
   rw[rename_X,roll_X,Polynomial.map_X]
   exact roll_X (n:=4)
  | cast i=>
   rw[rename_X]
   have hv:lastJet i.castSucc=(firstPair i).castSucc:=by fin_cases i<;>rfl
   rw[hv,←rename_X Fin.castSucc (firstPair i),roll_rename,←rename_X Fin.castSucc i,
    roll_rename,Polynomial.map_C]
   exact(congrArg Polynomial.C (rename_X firstPair i).symm)
 exact AlgHom.congr_fun he f
theorem jet_free(hp:Parent P false)(hv:dim (planeIdeal P)=2)
  (q:JetLaw P f i j):degreeOf 2 (fromJet f)=0:=by
 have hP:(view lastW P).IsPrime:=hp.prime.comap _
 have hd:dim (base (n:=4) (view lastW P))<dim (view lastW P):=by
  rw[end_base,hv,end_dim hp.prime,hp.size]
  decide
 have hm:rename lastJet f∈view lastW P:=by
  have he:lastW ∘ lastJet=xSlot slots:=by funext k;fin_cases k<;>rfl
  rw[view,Ideal.mem_comap,rename_rename,he];exact q.mem
 rw[←cylinder_of_dim hP hd,end_base,cylinder_mem,last_roll] at hm
 have hn:roll Ω 2 f≠0:=fun h=>q.prime.ne_zero (by
  rw[(map_eq_zero_iff _ (roll Ω 2).injective).mp h,map_zero])
 let M:=(roll Ω 2 f).natDegree
 let a:=(roll Ω 2 f).coeff M
 have hu:a≠0:=Polynomial.leadingCoeff_ne_zero.mpr hn
 have hh:fromPair a∈P:=by
  have he:planeVar ∘ firstPair=pairVar:=by funext k;fin_cases k<;>rfl
  have h:=hm M
  rw[Polynomial.coeff_map,planeIdeal,Ideal.mem_comap] at h
  change rename planeVar (rename firstPair a)∈P at h
  rw[rename_rename,he] at h
  exact h
 have ht:fromPair a≠0:=(map_ne_zero_iff _ (rename_injective _ pair_inj)).mpr hu
 have hi:Fixed (fromPair a):=
  ⟨pair_excludes a 3 Dp,pair_excludes a 4 Dp⟩
 exact Nat.eq_zero_of_le_zero ((var_dvd 2 ((q.test hp hi).mp hh) ht).trans
  (pair_excludes a 2 le_rfl).le)
end
end
end Iris71.Geo.Hollow
/- IrisEchoLinked -/
section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→ Sheet}{cv:κ→ Curve}
theorem Parent.projection{axis:Bool}(hp:Parent P axis):
  dim (planeIdeal P)=2∨(dim (planeIdeal P)=3∧ ∃F d,PlaneLaw P F d):=by
 have hl:=Hollow.plane_lower hp
 have hu:dim (planeIdeal P)≤3:=
  (dim_pullback (MvPolynomial.rename planeVar:MvPolynomial (Fin 4) Ω →ₐ[Ω] R)
   hp.prime).trans hp.size.le
 by_cases h:dim (planeIdeal P)=2
 · exact .inl h
 have he:dim (planeIdeal P)=3:=by omega
 exact .inr ⟨he,plane_law hp.prime hp.size he⟩
end Iris71.Geo
end
end
end
end
noncomputable section
namespace Iris71.Geo.Still
set_option backward.isDefEq.respectTransparency false
open Koala73.Geometry MvPolynomial Finset Flow Ruling Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "ι" => algebraMap (Polynomial L) BaseField
open scoped Classical
variable{H:Raw}{i:ℕ}{x:Fin 5→BaseField}{y:Polynomial L}
variable{d a:ℕ}{Γ:Finset K}{g:Decoders}{s:K}
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
theorem correct72(hx:∀i:Fin 5,i≠0→dX (x i)=0)(hz:eval x H=0)
  (hy:x 0=ι y)(hb:eval x (den H)≠0)(hi:i≤136637):
  eval x (num H i)=eval x (den H)^i*ι (Polynomial.hasseDeriv i y):=by
 have hL:eval x (loss H)=dX (eval x (den H)):=by
  apply mul_left_cancel₀ hb
  rw[←map_mul,←regular,exact_eval hx hz]
 induction i with
 | zero=>rw[num,eval_X,hy,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
 | succ i ih=>
  rw[num,map_mul,eval_C,map_sub,exact_eval hx hz,map_mul,map_mul,map_natCast,hL,ih (by omega),
   dX_mul,dX_pow,Motor.hasse_step]
  apply mul_left_cancel₀ (Motor.nbe7 hi)
  rw[←mul_assoc,mul_inv_cancel₀ (Motor.nbe7 hi),one_mul]
  cases i with
  | zero=>simp
  | succ i=>
   simp only[Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
   ring
theorem nBq9(hz:∀z∈Γ,eval (pair g s z) (down (includeRaw H))=0)
  (hb:∀z∈Γ,eval (pair g s z) (down (includeRaw (den H)))≠0):
  Tuned.Reads (pair g s) g Γ (down (includeRaw (den H))) (fun i=>down (includeRaw (num H i))) 136637:=by
 intro z hm i hi
 have he:=hz z hm
 have hn:=hb z hm
 rw[short_eval,map_eq_zero_iff _ (algebraMap BaseField Ω).injective] at he
 rw[short_eval,map_ne_zero_iff _ (algebraMap BaseField Ω).injective] at hn
 rw[short_eval,short_eval,correct72 (short_zero g s z) he (y:=liftPoly (g z)) rfl hn hi,map_mul,map_pow,
  liftPoly,Polynomial.hasseDeriv_map]
 rfl
theorem not3(h:Bound H d 0 ![a,0])(hd:1≤d)(ha:1≤a):
  Tuned.Ladder ⊥ (panel d a) (down (includeRaw (den H)))
   (fun i=>down (includeRaw (num H i))):=by
 refine⟨panel_good ..,?_⟩
 intro J _ _ hj
 obtain⟨i,hi⟩:=coord_moves hj
 obtain⟨U,he,hU⟩:=panel_coord hd ha i
 refine⟨down U,by rw[he];exact hi,?_⟩
 exact Tuned.Quill.descend_fit (Tuned.fits_box (Nat.zero_le _) hU (den_tile h) (fun i _=>num_tile h hd i))
end Iris71.Geo.Still
end
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Still
open Koala73.Geometry MvPolynomial Finset Flow Ruling Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{H:Raw}{d a:ℕ}{f:PairRing}{Γ:Finset K}{g:Decoders}{s z:K}
/- IrisStillSupport -/
section
theorem up_omit(f:PairRing)(i:Fin 5)(hi:i=1∨i=2∨i=4):
  degreeOf i (up f)=0:=by
 by_contra h
 obtain⟨j,_,he⟩:=mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
 subst i
 fin_cases j<;>revert hi<;>decide
theorem up_first(f:PairRing):degreeOf 3 (up f)=degreeOf 0 f:=
 degreeOf_rename_of_injective Radial.scalar_inj 0
theorem up_second(f:PairRing):degreeOf 0 (up f)=degreeOf 1 f:=
 degreeOf_rename_of_injective Radial.scalar_inj 1
theorem lift_bound(l:Lift (up f) H):
  Bound H (degreeOf 1 f) 0 ![degreeOf 0 f,0]:=by
 apply bound_iff.mpr
 intro m hm
 rw[←raw_support] at hm
 have hu:=l.small hm
 have h₀:=degreeOf_le_iff.mp (up_second f).le m hu
 have h₁:=degreeOf_le_iff.mp (up_omit f 1 (.inl rfl)).le m hu
 have h₂:=degreeOf_le_iff.mp (up_omit f 2 (.inr (.inl rfl))).le m hu
 have h₃:=degreeOf_le_iff.mp (up_first f).le m hu
 have h₄:=degreeOf_le_iff.mp (up_omit f 4 (.inr (.inr rfl))).le m hu
 exact⟨by omega,by clear * - h₁ h₂; omega,h₃,h₄⟩
theorem up_down(h:Bound H d 0 ![a,0]):up (down (includeRaw H))=includeRaw H:=by
 have hh:∀i:Fin 5,i=1∨i=2∨i=4→degreeOf i (includeRaw H)=0:=by
  intro i hi
  rw[raw_var]
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mpr
  intro m hm
  have hu:=bound_iff.mp h m hm
  change _∧_∧_∧m 4≤0 at hu
  rcases hi with rfl|rfl|rfl<;>omega
 obtain⟨p,hp⟩:=Radial.scalar_pre (hh 2 (.inr (.inl rfl))) (hh 1 (.inl rfl))
  (hh 4 (.inr (.inr rfl)))
 change up p=includeRaw H at hp
 rw[←hp,down_up]
theorem down_degrees(h:Bound H d 0 ![a,0]):
  degreeOf 0 (down (includeRaw H))≤a∧degreeOf 1 (down (includeRaw H))≤d:=by
 rw[←up_first,←up_second,up_down h,raw_var,raw_var]
 refine⟨degreeOf_le_iff.mpr (fun _ hm=>(bound_iff.mp h _ hm).2.2.1),?_⟩
 exact degreeOf_le_iff.mpr fun _ hm=>
  le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) (bound_iff.mp h _ hm).1
theorem down_sample(l:Lift (up f) H)(hz:aeval (pair g s z) f=0):
  eval (pair g s z) (down (includeRaw H))=0:=by
 rw[←aeval_eq_eval,←pair_eval,up_down (lift_bound l),raw_eval]
 exact(congrArg _ (l.zeros _ _ _ ((pair_eval ..).trans hz))).trans (map_zero _)
end
/- IrisStillPrice -/
section
variable{h:ℕ}{t:Finset K}
theorem derivative_cut(l:Lift (up f) H)(hd:f∣down (includeRaw H))
  (hu:0<degreeOf 1 f)(hl:degreeOf 1 f<p7000):
  ¬ f∣down (includeRaw (pderiv 0 H)):=by
 have h:=lift_bound l
 have hn:down (includeRaw H)≠0:=
  fun he=>l.ne ((up_down h).symm.trans (by rw[he,map_zero]))
 have he:=((down_degrees h).2).antisymm (var_dvd 1 hd hn)
 have ht:degreeOf 0 (includeRaw H)=degreeOf 1 f:=by
  rw[←up_down h,up_second,he]
 have hw:pderiv 0 (includeRaw H)≠0:=
  pderiv_ne_zero_of_natCast_ne_zero _ _ (by rw[ht];exact nat_ne hu hl)
 have hb:includeRaw (pderiv 0 H)=pderiv 0 (includeRaw H):=
  (pderiv_map ..).symm
 have hz:=up_down (u_bound h)
 have hx:down (includeRaw (pderiv 0 H))≠0:=
  fun he=>hw (hb.symm.trans (hz.symm.trans (by rw[he,map_zero])))
 intro ha
 have hc:=var_dvd 1 ha hx
 rw[←up_second (down (includeRaw (pderiv 0 H))),hz,hb] at hc
 have hh:=hc.trans (degreeOf_pderiv_le_sub_one ..)
 rw[ht] at hh
 omega
theorem price(hg:Ruling.Tuned.Agreement g s t h)(hh:h≤5566)(hs:Γ⊆t)
  (hf:Prime f)(hj:dim (Ideal.span {f})=1)
  (ha:1≤degreeOf 0 f)(hu:1≤degreeOf 1 f)(hl:degreeOf 1 f<p7000)
  (hz:∀z∈Γ,aeval (pair g s z) f=0):
  (Γ.card:ℚ)≤528026*(degreeOf 0 f:ℚ)*degreeOf 1 f:=by
 have hn:up f≠0:=fun he=>hf.ne_zero ((down_up f).symm.trans (by rw[he,map_zero]))
 obtain⟨H,l⟩:=choose_lift hn
 have hF:=lift_bound l
 have hv (z) (hm:z∈Γ):=down_sample l (hz z hm)
 by_cases hd:f∣down (includeRaw H)
 case neg=>
  have ht:=intersection (Γ:=Γ) (pair_inj g s).injOn hf hd le_rfl le_rfl
   (down_degrees hF).1 (down_degrees hF).2 hz
   (fun z hm=>by rw[aeval_eq_eval];exact hv z hm)
  apply ht.trans
  gcongr
  norm_num
 let D:=down (includeRaw (pderiv 0 H))
 let bad (z:K):=aeval (pair g s z) D=0
 let L:=Γ.filter bad
 let U:=Γ.filter (fun z=> ¬bad z)
 have hu':U⊆Γ:=filter_subset _ _
 have hB (z) (hm:z∈U):
   eval (pair g s z) (down (includeRaw (den H)))≠0:=by
  have he:aeval (pair g s z) D≠0:=(mem_filter.mp hm).2
  rw[aeval_eq_eval] at he
  rw[den,map_pow,map_pow,map_pow]
  exact pow_ne_zero _ he
 have ht:=intersection (Γ:=L) (pair_inj g s).injOn hf (derivative_cut l hd hu hl) le_rfl le_rfl
  (down_degrees (u_bound hF)).1 (down_degrees (u_bound hF)).2
  (fun z hm=>hz z (mem_filter.mp hm).1) (fun z hm=>(mem_filter.mp hm).2)
 have hr:=nBq9 (fun z hm=>hv z (hu' hm)) hB
 have hi:=(Ideal.span_singleton_prime hf.ne_zero).mpr hf
 have hc:=(not3 hF hu ha).total hg hh (hu'.trans hs) hr hB (pair_inj g s).injOn
  hi bot_le hj (fun z hm=>by
   rw[mem_zeroLocus_iff]
   intro p hp
   obtain⟨q,rfl⟩:=Ideal.mem_span_singleton.mp hp
   rw[map_mul,hz z (hu' hm),zero_mul])
 have hm:(L.card:ℚ)+U.card=Γ.card:=by exact_mod_cast card_filter_add_card_filter_not bad
 have hx:=(panel_area hf.ne_zero le_rfl le_rfl)
 rw[List.replicate_succ,List.replicate_zero,pow_one] at hc
 linarith only[ht,hm,hx,hc]
end
end Iris71.Geo.Still
section
namespace Iris71.Geo.Hollow
open Koala73.Geometry MvPolynomial Finset Flow Ruling Atlas71 Atlas71.Multi Atlas71.Last
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "v" => MvPolynomial.X
variable{P:Ideal R}{axis:Bool}{F:R}{d:ℕ}
open Still
variable{f:PairRing}{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}
theorem no_single(hp:P.IsPrime)(hf:F∈P)(hn:F≠0)
  (i:Fin 5)(hi:Nonconstant P i)(hs:∀j:Fin 5,j≠i→degreeOf j F=0):
  False:=by
 let e:=slotsT.trans (Equiv.swap 4 i)
 let k:Fin 1→Fin 5:=fun _=>i
 have he:e (.inr 0)=i:=Equiv.swap_apply_left (4:Fin 5) i
 have hm:seedPoly e Ω 0=v i:=congrArg v he
 have hu:independent e P:=single_independent e hp (by rw[hm];exact hi)
 have hh:(aeval (R:=Ω) (seedPoly e Ω))=rename k:=by
  ext j:1
  rw[aeval_X,rename_X]
  fin_cases j
  exact hm
 rw[independent,hh] at hu
 obtain⟨p,rfl⟩:=exists_rename_eq_of_vars_subset_range F k
  (fun _ _ _=>Subsingleton.elim ..) (by
   intro j hj
   exact⟨0,(show j=i from Classical.byContradiction fun h=>mem_vars_iff_degreeOf_ne_zero.mp hj
    (hs j h)).symm⟩)
 change p∈view k P at hf
 rw[view,hu,Ideal.mem_bot] at hf
 exact hn (by rw[hf,map_zero])
theorem pair_dim(hp:Parent P axis)(hf:Prime f)(hm:up f∈P):
  dim (Ideal.span {f})=1:=by
 let J:=Ideal.span {f}
 have hi:J.IsPrime:=(Ideal.span_singleton_prime hf.ne_zero).mpr hf
 have hd:=(NZ.bot hf.ne_zero).cut_dim (n:=1) (by simp)
 rw[bot_sup_eq] at hd
 by_contra hn
 have hz:dim J=0:=by change dim J≤1 at hd;change dim J≠1 at hn;omega
 let:J.IsPrime:=hi
 let:Module.Finite Ω (PairRing ⧸ J):=
  moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hz
 let π:=Ideal.Quotient.mkₐ Ω J
 obtain⟨a,ha⟩:=closed_const (IsIntegral.of_finite Ω (π (v 1))).isAlgebraic
 have hh:v 1-MvPolynomial.C a∈J:=by
  rw[←Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
  exact ha
 have he:J≤P.comap up:=Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)
 have ht:=he hh
 rw[Ideal.mem_comap,up,map_sub,rename_X,rename_C] at ht
 exact hp.value a ht
theorem scalar_price(hp:Parent P axis)(hf:Prime F)(hm:F∈P)
  (hw:degreeOf 2 F=0)(hy:planeY F=0)(hb:planeB F=0)
  (hd:planeX F<p7000)(pk:Ruling.Tuned.Agreement g s t h)(hl:h≤5566)
  (hs:Γ⊆t)(hz:On g s P Γ):
  (Γ.card:ℚ)≤528026*(planeA F:ℚ)*planeX F:=by
 have hu:0<degreeOf 0 F:=by
  by_contra! he
  apply no_single hp.prime hm hf.ne_zero 3 (seed_first hp.seeds)
  intro i hi
  fin_cases i
  · exact Nat.eq_zero_of_le_zero he
  · exact hy
  · exact hw
  · exact(hi rfl).elim
  exact hb
 have ha:0<degreeOf 3 F:=by
  by_contra! he
  apply no_single hp.prime hm hf.ne_zero 0 hp.value
  intro i hi
  fin_cases i
  · exact(hi rfl).elim
  · exact hy
  · exact hw
  · exact Nat.eq_zero_of_le_zero he
  exact hb
 have hx:degreeOf 0 F≤planeX F:=by
  apply degreeOf_le_iff.mpr
  intro m hh
  exact le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
   (show m 0+m 1+m 2≤planeX F from Finset.le_sup (f:=jetF slots) hh)
 obtain⟨f,hf'⟩:=Radial.scalar_pre hw hy hb
 change up f=F at hf'
 have hn:f≠0:=fun he=>hf.ne_zero (hf'.symm.trans (by rw[he,map_zero]))
 subst F
 have hi:=(Ideal.isPrime_span_singleton_of_prime hf).comap up
 rw[up,pull_span Radial.scalar_inj] at hi
 have hq:=(Ideal.span_singleton_prime hn).mp hi
 rw[up_first] at ha
 rw[up_second] at hu hx
 have ht:=Still.price pk hl hs hq (pair_dim hp hq hm) ha hu (hx.trans_lt hd)
  (fun z hΓ=>(pair_eval ..).symm.trans (hz z hΓ _ hm))
 unfold planeA
 rw[up_first]
 exact ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx) (by positivity))
end Iris71.Geo.Hollow
end
end
end
section
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet Sheet.Six
variable{P:Panel}{H:Law}{d:Exp}{E i j:ℕ}
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem nv99(hn:H≠0)(hm:degreeOf 2 H<p)
  (hx:jetDegree H≤2)(hv:degreeOf 1 H≤1)(he:seedDegree H≤E)
  (hc:Counts g Γ H):
  ∃P:Panel,P≠0∧jdeg P≤2∧degreeOf 1 P≤1∧degreeOf 3 P≤E ∧
   Solves (raw g) Γ P:=by
 obtain⟨P,b,hb,h₀,h₁,h₂,h₃⟩:=clear_exists (pack H) (pack_degree2 H)
 have hp:P≠0:=by
  intro hz
  rw[hz,map_zero] at h₀
  exact mul_ne_zero (C_ne_zero.mpr hb) (pack_ne hm hn) h₀.symm
 refine⟨P,hp,h₁.trans ((pack_jdeg H).trans hx),h₂.trans ((pack_degree1 H).trans hv),
  h₃.trans ((pack_degree3 H).trans he),?_⟩
 intro z hz
 apply RatFunc.algebraMap_injective L
 rw[raw,←embed_eval,map_zero,h₀,map_mul,lifted,pack_eval]
 exact mul_eq_zero_of_right _ (hc z hz)
theorem nkR6(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hn:H≠0)(hm:degreeOf 2 H<p)(hx:jetDegree H≤2)(hv:degreeOf 1 H≤1)
  (he:seedDegree H≤32000000000)(hc:Counts g Γ H):Γ.card≤313803000000041:=by
 obtain⟨P,hp,hx,hv,hz,hs⟩:=nv99 hn hm hx hv he hc
 exact raw_weak h hΓ hp hv (hx.trans Dp)
  (thin_of hv (by have:=slope_deg P;omega)) hz le_rfl hs
end Pressure
end Quartz72
end
end
/- AtlasDivOffset71 -/
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
namespace DivisorBox
variable{u v α β m:ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{w a₀ b₀:ℕ}
variable{D:ℕ}{t:ℚ}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}
variable{V₀:Finset K}
open Soft.Twist (σ)
open MvPolynomial (eval aeval degreeOf_le_iff)
open K1_14 (liftPoly)
open Koala7000.IsolatedJet22J (Poly4)
variable{Δ:Finset K}{z₀:K}
open Slope Flow
open Quartz72 (Law jetDegree Counts)
theorem ncd4(hn:F≠0)(hs:degreeOf 2 F=0)
  (hz:∀z∈Δ,aeval (point g w₀ z) F=0):
  ∃G:Law,G≠0∧jetDegree G≤planeX F ∧
   degreeOf 1 G≤planeY F∧degreeOf 2 G≤planeA F ∧
   degreeOf 3 G≤planeB F∧Counts g Δ G:=by
 obtain⟨H,l⟩:=choose_lift hn
 have hd (i:Fin 5):degreeOf i (includeRaw H)≤degreeOf i F:=
  degreeOf_le_iff.mpr fun m hm=>degreeOf_le_iff.mp le_rfl m (l.small hm)
 have hv:degreeOf 1 F≤planeY F:=le_rfl
 have hw:degreeOf 2 H=0:=by
  rw[←raw_var];exact Nat.eq_zero_of_le_zero ((hd 2).trans hs.le)
 obtain⟨G,hG⟩:=physical_pre hw
 have hg:G≠0:=by
  intro hh
  exact l.ne (by rw[←hG,hh,map_zero])
 refine⟨offset (moveSeeds w₀) G,(map_ne_zero_iff _ (translate (moveSeeds w₀)).injective).mpr hg,
  ?_,?_,?_,?_,?_⟩
 · change Quartz71.jetDegree (offset (moveSeeds w₀) G)≤_
   rw[offset_width,←embed_width,hG]
   exact Finset.sup_mono l.small
 · rw[offset_degree,←embed_degree,hG]
   exact(hd 1).trans hv
 · rw[offset_degree,←embed_degree,hG]
   exact hd 3
 · rw[offset_degree,←embed_degree,hG]
   exact hd 4
 intro z hz'
 change eval (Quartz71.point g z) (offset (moveSeeds w₀) G)=0
 apply coeffIn.injective
 rw[←embed_eval,hG,raw_eval,l.zeros _ _ _ (hz z hz'),map_zero,map_zero]
end DivisorBox
end Iris71.Geo
end
end
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
section
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable{g:Decoders}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 23000
structure Live72(g:Decoders) (w:K) (t Γ:Finset K) (h:ℕ) (P:Ideal R) (r:Entry):Prop where
 parent:Parent P (isAxis P)
 cover:On g w P Γ
 subset:Γ⊆t
 data:Tuned.Agreement g w t h
 span:Span72 h
 count:r.N*Settlement.scale≤Γ.card
 reserve:r.N*Settlement.scale+586300000000*r.H+41700000000*r.J≤Γ.card
 base:degreeG P≤r.G
 first:degreeI P≤4*Lines.B*(r.H-r.G/2)
 second:degreeJ P≤4*Lines.A*(r.J-r.G/2)
 axisScale:isAxis P=true →
  10751/1000*degreeG P≤r.G∧10751/1000*degreeI P≤4*Lines.B*(r.H-r.G/2) ∧
  10751/1000*degreeJ P≤4*Lines.A*(r.J-r.G/2)
 front:r.G/2≤r.H
 back:r.G/2≤r.J
 left:r.H≤1460
 right:r.J≤1460
 high:val 6000000*r.H<r.N
 wide:val 3030000*r.J<r.N
 ordinary:isAxis P=false→degreeG P=r.G ∧
  degreeI P=4*Lines.B*(r.H-r.G/2)∧degreeJ P=4*Lines.A*(r.J-r.G/2)
namespace Live72
variable(q:Live72 g w t Γ h P r)
include q
theorem degrees:0≤r.G∧r.G≤2920∧0≤r.H∧0≤r.J:=by
 have h0:=(degreeG_nn q.parent).trans q.base
 exact⟨h0,by linarith only[q.front,q.left],
  (div_nonneg h0 Dp).trans q.front,(div_nonneg h0 Dp).trans q.back⟩
theorem banStatic(hm:F∈P)(hn:F≠0)(hf:MvPolynomial.degreeOf 2 F=0)
  (hs:Fixed F)(hx:(planeX F:ℚ)≤234*r.H):False:=by
 have hu:=hx.trans (mul_le_mul_of_nonneg_left q.left (by norm_num))
 have hl:planeX F<p7000:=by
  exact_mod_cast hu.trans_lt (show(234:ℚ)*1460<p7000 by norm_num[p7000])
 have hon:=nbe5 q.data q.span q.subset hn hf hs hl (fun z hz=>q.cover z hz _ hm)
 have hc:=q.count.trans hon
 have hp:=mul_le_mul hx hu (Nat.cast_nonneg _) (mul_nonneg (by norm_num) q.degrees.2.2.1)
 have hi:=q.high
 norm_num[Dual.val,Dual.unit,rat] at hi
 unfold Settlement.scale at hc
 linarith only[hi,hc,hp,q.degrees.2.2.1]
theorem banScalar(hm:F∈P)(hn:Prime F)(hf:MvPolynomial.degreeOf 2 F=0)
  (hy:planeY F=0)(hb:planeB F=0)(hx:(planeX F:ℚ)≤22000)
  (ha:(planeA F:ℚ)≤1000*r.J):False:=by
 have hl:planeX F<p7000:=by
  exact_mod_cast hx.trans_lt (show(22000:ℚ)<p7000 by norm_num[p7000])
 have hon:=Hollow.scalar_price q.parent hn hm hf hy hb hl q.data q.span.high q.subset q.cover
 have hc:=q.count.trans hon
 have hp:=mul_le_mul ha hx (Nat.cast_nonneg _) (mul_nonneg (by norm_num) q.degrees.2.2.2)
 have hi:=q.wide
 norm_num[Dual.val,Dual.unit,rat] at hi
 unfold Settlement.scale at hc
 linarith only[hi,hc,hp,q.degrees.2.2.2]
theorem hollow(hv:dim (planeIdeal P)=2):
  isAxis P=true∧ ∃F d,PlaneLaw (Hollow.swapped P) F d∧F∈P∧planeY F=0 ∧
   1≤planeB F:=by
 obtain⟨F,d,p,hy,hf⟩:=Hollow.swapped_law q.parent hv
 have hs:=Hollow.scalar_heights q.parent hv p
 by_cases hb:planeB F=0
 · have hx:=(Hollow.scalar_degree q.parent p).trans (q.base.trans q.degrees.2.1)
   have ha:=hs.2.trans q.second
   norm_num[θ,Lines.A] at hx ha
   exact(q.banScalar hf p.prime p.free hy hb (by linarith only[hx])
    (by linarith only[ha,q.degrees.1,q.degrees.2.2.2])).elim
 refine⟨?_,F,d,p,hf,hy,by omega⟩
 have hi:0<degreeI P:=
  (mul_pos (show 0<θ/2 by norm_num[θ]) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb))).trans_le hs.1
 by_contra hn
 have pa:=q.parent
 rw[Bool.eq_false_iff.mpr hn] at pa
 obtain⟨f,i,j,b⟩:=jet_law pa
 have hw:=Hollow.jet_free pa hv b
 have hu:=jet_size b hi
 rw[←jet_width] at hu
 have hh:=q.first
 norm_num[Link.c,θ,Lines.B] at hu hh
 exact q.banStatic b.mem b.prime.ne_zero hw (fixed_jet f)
  (by linarith only[hu,hh,q.degrees.1,q.degrees.2.2.1])
theorem planar(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d):
  (planeX F:ℚ)≤4*r.G∧(planeA F:ℚ)≤260*(r.J-r.G/2) ∧
  (planeB F:ℚ)≤23*(r.H-r.G/2) ∧
  (1≤planeB F∨(1≤planeA F∧1≤planeY F)):=by
 have hd:(1:ℚ)≤d:=by exact_mod_cast p.pos
 have hpos:0≤2*θ-θ^2:=by norm_num[θ]
 have hu:=(p.fee_le q.parent.size).trans q.base
 have hi:=(mul_le_mul_of_nonneg_left
  (le_mul_of_one_le_left (Nat.cast_nonneg (planeB F)) hd) hpos).trans
   ((p.lowerI q.parent.prime q.parent.size hv).trans q.first)
 have hj:=(mul_le_mul_of_nonneg_left
  (le_mul_of_one_le_left (Nat.cast_nonneg (planeA F)) hd) hpos).trans
   ((p.lowerJ q.parent.prime q.parent.size hv).trans q.second)
 norm_num[θ,Plane.fee,Lines.A,Lines.B] at hu hi hj
 have hx:(planeX F:ℚ)≤4*r.G:=by
  linarith only[hu,Nat.cast_nonneg (α:=ℚ) (planeY F),q.degrees.1]
 have ha:(planeA F:ℚ)≤260*(r.J-r.G/2):=by linarith only[hj,q.back]
 have hb:(planeB F:ℚ)≤23*(r.H-r.G/2):=by linarith only[hi,q.front]
 refine⟨hx,ha,hb,?_⟩
 by_cases he:planeB F=0
 · by_cases h₀:planeA F=0
   · exact(q.banStatic p.mem p.prime.ne_zero p.free ⟨h₀,he⟩
      (by linarith only[hx,q.front,q.degrees.1])).elim
   by_cases hy:planeY F=0
   · exact(q.banScalar p.mem p.prime p.free hy he (by linarith only[hx,q.degrees.2.1])
      (by linarith only[ha,q.degrees.1,q.degrees.2.2.2])).elim
   exact Or.inr ⟨by omega,by omega⟩
 exact Or.inl (by omega)
end Live72
end
section
open Iris71.Geo Iris71.Geo.Ruling Auction Iris71.Dual
open scoped Classical
variable{g:Decoders}{w:K}{t Γ Δ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}
variable{N:Net Ω (Fin 5)}{G C M f k:ℕ}{E:ℚ}{D:Interval.Terms E}
variable{L:Layers (value M)}{i j:Bin}{cut:K→Ideal R}{b:QuotePanel}
set_option maxHeartbeats 3800000
set_option maxRecDepth 23000
theorem Regular.nfm1(q:Regular N C i j g w t Δ cut)
  (s:Selection N G C E L f (Settlement.lane k) i j)
  (hp:P∈sponsors N C i Δ cut)(hn:P≠ ⊥)
  (o:OpenGroup b (postedRow N C i D Δ cut P)):
  let y:=postedRow N C i D Δ cut P
  y.N*Settlement.scale+586300000000*y.H+41700000000*y.J≤(fiber Δ (home N C i cut) P).card:=by
 let y:=postedRow N C i D Δ cut P
 have ha:0≤ ∑A∈mine (kids Δ cut) (seating N C i) P,adjustment N C i A:=by
  apply sum_nonneg
  intro A hA
  have hc:=q.kid (mem_filter.mp hA).1
  unfold adjustment
  split
  · exact surfaceLoss_nn hc.2.2.1
  next hn=>
   have hd:=(hc.2.2.2.resolve_right (fun h=>hn h.1)).2.size
   have h₁:0≤lineR A:=mixed_nonneg (l:=[T]) (by simpa[ProperList] using T_good) hd.le
   have h₂:=lineN_nn hd.le
   have h₃:=lineH_nn hd.le
   have h₄:0≤timeL (closeTime i N C (seating N C i A)):=by
    have h₅:=(seated N C i A).low q.time hc.1 hc.2.2.1
    norm_num[timeL,lastAt,value,rat] at h₅ ⊢
    linarith only[h₅]
   unfold lineError
   positivity
 have hb:0≤y.H:=by
  simp only[y,postedRow,registerRow,ite_eq_right hn]
  exact firstProjection.actual_nn s.survey.scale.large (q.sponsor hp hn).1
 have hy:0<y.N:=(mul_nonneg (Dual.val_nn _) hb).trans_lt o.2.2.1
 have hv:reserveAt E P=586300000000*y.H+41700000000*y.J:=by
  simp only[y,postedRow,registerRow,reserveAt,posted,ite_eq_right hn]
 have hc:586300000000*y.H+41700000000*y.J≤ max 0 (chargedAt N C i E Δ cut P):=
  hv.ge.trans ((le_add_of_nonneg_right ha).trans (le_max_right ..))
 dsimp only
 rw[add_assoc]
 apply(add_le_add le_rfl hc).trans
 unfold y at hy
 unfold postedRow registerRow at hy ⊢
 simp only at hy ⊢
 unfold netSamples at hy ⊢
 rw[max_eq_right ((lt_max_iff.mp hy).resolve_left (lt_irrefl _)).le]
 rw[div_mul_cancel₀ _ Settlement.Frame.scale_pos.ne',sub_add_cancel]
theorem Regular.live72(q:Regular N C i j g w t Δ cut)
  (s:Selection N G C E L f (Settlement.lane k) i j)(d:Limits M k D)
  (ha:Tuned.Agreement g w t h)(hs:Span72 h)(he:10751/1000≤E)
  (hp:P∈sponsors N C i Δ cut)(hn:P≠ ⊥)
  (o:OpenGroup b (postedRow N C i D Δ cut P)):
  Live72 g w t (fiber Δ (home N C i cut) P) h P (postedRow N C i D Δ cut P):=by
 have p:=(q.sponsor hp hn).1
 have hl:=q.projection_limits s d hp
 have h₀:=s.survey.scale.large
 have h₁:=degreeG_nn p
 have hm:1≤ multiplier (isAxis P) E:=by unfold multiplier;split<;>first | exact le_rfl | linarith only[he]
 have h₂:0≤degreeI P:=by
  change 0≤firstProjection.I P
  exact div_nonneg (mixed_nonneg ((repeat_pair jet_good firstProjection.gu).cons jet_good) p.size.le) (by norm_num)
 have h₃:0≤degreeJ P:=by
  change 0≤ secondProjection.I P
  exact div_nonneg (mixed_nonneg ((repeat_pair jet_good secondProjection.gu).cons jet_good) p.size.le) (by norm_num)
 refine⟨p,q.sponsors_on,fun z hz=>q.sub (fiber_mem.mp hz).1,ha,hs,?_,q.nfm1 s hp hn o,?_,?_,?_,?_,?_,?_,
  hl.1,hl.2.1,o.2.2.1,o.2.2.2,?_⟩
 · exact(le_div_iff₀ Settlement.Frame.scale_pos).mp (netSamples_le _ _)
 · simp only[postedRow,registerRow,ite_eq_right hn]
   exact le_mul_of_one_le_left h₁ hm
 · simp only[postedRow,registerRow,ite_eq_right hn]
   let u:=multiplier (isAxis P) E
   change degreeI P≤4*Lines.B*(u*(degreeG P/2+degreeI P/(4*Lines.B))-u*degreeG P/2)
   apply(le_mul_of_one_le_left h₂ hm).trans_eq
   change u*degreeI P=_
   norm_num[Lines.B];ring
 · simp only[postedRow,registerRow,ite_eq_right hn]
   let u:=multiplier (isAxis P) E
   change degreeJ P≤4*Lines.A*(u*(degreeG P/2+degreeJ P/(4*Lines.A))-u*degreeG P/2)
   apply(le_mul_of_one_le_left h₃ hm).trans_eq
   change u*degreeJ P=_
   norm_num[Lines.A];ring
 · simp only[postedRow,registerRow,ite_eq_right hn]
   intro ax
   have ht:10751/1000≤ multiplier (isAxis P) E:=by rw[multiplier,if_pos ax];exact he
   let u:=multiplier (isAxis P) E
   refine⟨mul_le_mul_of_nonneg_right ht h₁,?_,?_⟩
   · change _≤4*Lines.B*(u*(degreeG P/2+degreeI P/(4*Lines.B))-u*degreeG P/2)
     apply(mul_le_mul_of_nonneg_right ht h₂).trans_eq
     change u*degreeI P=_
     norm_num[Lines.B];ring
   change _≤4*Lines.A*(u*(degreeG P/2+degreeJ P/(4*Lines.A))-u*degreeG P/2)
   apply(mul_le_mul_of_nonneg_right ht h₃).trans_eq
   change u*degreeJ P=_
   norm_num[Lines.A];ring
 · simp only[postedRow,registerRow,ite_eq_right hn]
   exact first_half P _ h₀ p
 · simp only[postedRow,registerRow,ite_eq_right hn]
   exact second_half P _ h₀ p
 intro no
 simp only[postedRow,registerRow,ite_eq_right hn,no]
 refine⟨(one_mul _).symm,?_,?_⟩
 · change degreeI P=4*Lines.B*(1*(degreeG P/2+degreeI P/(4*Lines.B))-1*degreeG P/2)
   norm_num[Lines.B];ring
 change degreeJ P=4*Lines.A*(1*(degreeG P/2+degreeJ P/(4*Lines.A))-1*degreeG P/2)
 norm_num[Lines.A];ring
end
end Iris71.Certificate.Corridor.Section
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section.Live72
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Auction Iris71.Dual
open MvPolynomial (degreeOf aeval)
open scoped Classical
variable{g:Decoders}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}
variable(q:Live72 g w t Γ h P r)
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
include q
theorem na63:∃u B V J a,Quartz72.Input u g t B V J a w:=by
 obtain⟨u,B,V,J,a,ch,hit,ha⟩:=q.data
 have:=q.span.low
 have:=q.span.high
 refine⟨u,B,V,J,a,ch,hit,?_,?_⟩<;>have:=q.span.low<;>omega
theorem shortValue{D:ℕ}(hm:∀z∈Γ,aeval (point g w z) F=0)
  (hn:F≠0)(hf:degreeOf 2 F=0)(hy:planeY F=0)
  (ha:planeA F<p7000)(hx:planeX F≤D)(hd:2≤D)(hu:D≤448):
  10000*Γ.card≤10000*D+10000*(planeA F+p7000*planeB F) +
   89000*(D-1)*(planeA F+p7000*planeB F):=by
 obtain⟨u,B,V,J,a,i⟩:=q.na63
 obtain⟨G,hG,hx',hy',ha',hb',hc⟩:=DivisorBox.ncd4 hn hf hm
 exact i.value_small q.subset hG ((Quartz72.degree0_jetDegree G).trans (hx'.trans hx))
  (Nat.eq_zero_of_le_zero (hy'.trans hy.le)) (ha'.trans_lt ha)
  (by unfold Quartz72.seedDegree;exact Nat.add_le_add ha' (Nat.mul_le_mul_left _ hb')) hd hu hc
theorem banShort(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (hy:planeY F=0):137≤planeX F:=by
 by_contra! hx
 obtain⟨_,ha,hb,h⟩:=q.planar hv p
 have h₀:1≤planeB F:=h.resolve_right fun k=>by omega
 have h₁:(1:ℚ)≤planeB F:=by exact_mod_cast h₀
 have ha':planeA F<p7000:=by
  have hb':(planeA F:ℚ)≤400000:=by linarith only[ha,q.degrees.1,q.right]
  exact_mod_cast hb'.trans_lt (show(400000:ℚ)<p7000 by norm_num[p7000])
 have he:=q.shortValue (D:=136) (fun z hz=>q.cover z hz _ p.mem) p.prime.ne_zero
  p.free hy ha' (by omega) Dp Dp
 have hv':=Nat.cast_le (α:=ℚ) |>.mpr he
 norm_num[p7000] at hv'
 have high:=q.high
 have wide:=q.wide
 norm_num[Dual.val,Dual.unit,rat] at high wide
 have hc:=q.count
 unfold Settlement.scale at hc
 linarith only[h₁,ha,hb,hv',high,wide,hc,q.degrees.1,q.degrees.2.2.2]
theorem dropLift{H:Flow.Raw}(p:PlaneLaw P F d)(hy:planeY F=1)
  (hx:planeX F≤6)(ha:planeA F≤450000)(hb:planeB F≤30)
  (l:Flow.Lift F H)(h₀:¬ F∣Flow.includeRaw H):Γ.card≤15000000000000:=by
 have hi (i:Fin 5):degreeOf i (Flow.includeRaw H)≤degreeOf i F:=
  MvPolynomial.degreeOf_le_iff.mpr fun m hm=>MvPolynomial.degreeOf_le_iff.mp le_rfl m (l.small hm)
 have hu:planeX (Flow.includeRaw H)≤planeX F:=Finset.sup_mono l.small
 let R₀:=Slope.det F (Flow.includeRaw H)
 have hA:planeA R₀≤900000:=(Slope.det_degree 3).trans
  ((Nat.add_le_add ha ((hi 3).trans ha)).trans Dp)
 have hB:planeB R₀≤60:=(Slope.det_degree 4).trans
  ((Nat.add_le_add hb ((hi 4).trans hb)).trans Dp)
 have hW:degreeOf 2 R₀=0:=
  Nat.eq_zero_of_le_zero ((Slope.det_degree 2).trans (by have:=hi 2;rw[p.free] at *;omega))
 have hY:=Slope.det_free hy.le ((hi 1).trans hy.le)
 have hX:=Slope.det_width hx (hu.trans hx)
 have hn:=Slope.det_ne p.prime hy h₀
 have hz (z) (hz:z∈Γ):aeval (point g w z) R₀=0:=by
  have hF:=q.cover z hz F p.mem
  dsimp only[R₀]
  rw[Slope.det,map_sub,map_mul,map_mul,Flow.raw_eval,
   l.zeros _ _ _ hF,hF,map_zero,mul_zero,zero_mul,sub_self]
 have hq:=q.shortValue (D:=11) hz hn hW hY (hA.trans_lt Dp) hX Dp Dp
 unfold p7000 at hq
 clear * - hA hB hq; omega
theorem lowCount(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (hx:planeX F≤4)(hy:planeY F=1)(hb:1≤planeB F)
  (h₂:planeB F≤20)(h₃:planeX F=4→planeB F≤5):
  r.N≤Dual.val 417619641:=by
 have ha:planeA F≤450000:=by
  have hd:=(q.planar hv p).2.1
  exact_mod_cast (show(planeA F:ℚ)≤450000 by linarith only[hd,q.right,q.degrees.1])
 have ht:Γ.card≤392000*(p7000*5+450100):=by
  obtain⟨H,l⟩:=Flow.choose_lift p.prime.ne_zero
  by_cases he:F∣Flow.includeRaw H
  · obtain⟨G,j⟩:=Slope.represent l he p q.cover
    obtain⟨u,B,V,J,a,i⟩:=q.na63
    by_cases h₁:planeX F=4
    · exact(i.wide_quartic q.subset j.irred (j.width.trans_le hx) (j.slope.trans hy)
       (j.first.trans_le ha) (j.second.symm ▸ hb) (j.second.trans_le (h₃ h₁)) j.samples).trans
       (Nat.mul_le_mul_left _ (Nat.add_le_add_left (by have:=j.first;omega) _))
    have hq:Quartz72.seedDegree G+7≤42614578667:=by
     have h₄:=j.second.trans_le h₂
     have h₅:=j.first.trans_le ha
     unfold Quartz72.seedDegree Soft.Twist.p
     clear * - h₄ h₅; omega
    exact(i.general_cubic q.subset Dp j.irred.ne_zero
     (j.first.trans_le ha |>.trans_lt Dp) (j.width.trans_le (by omega))
     (j.slope.trans hy).le hq j.samples).trans Dp
  exact(q.dropLift p hy (hx.trans Dp) ha (h₂.trans Dp) l he).trans Dp
 have hh:=q.reserve.trans (Nat.cast_le (α:=ℚ) |>.mpr ht)
 have hg:=(p.one_le q.parent.size (by omega)).trans q.base
 norm_num[Settlement.scale,p7000] at hh
 norm_num[Dual.val,Dual.unit,rat]
 linarith only[hh,hg,q.front,q.degrees.2.2.2]
end Iris71.Certificate.Corridor.Section.Live72
end
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open Soft.Twist (p)
open Koala7000.IsolatedJet22J (p7000)
open Koala7014.RevisedJet22J (lamMode1 Kcost1)
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
set_option maxHeartbeats 3800000
set_option maxRecDepth 22000
theorem Curve.nh0x{d k:ℕ}(hd:d≤1700)(hk:k≤136637):
  1000*lamMode1 178286 k (d,0,0,0)<129*p7000 ∧
  Kcost1 178286 k (d,0,0,0)≤94000:=by
 have hl:lamMode1 178286 k (d,0,0,0)≤26293691:=by
  apply(lam_mono hk).trans
  refine(Koala7014.RevisedJet22J.nbE5 _ _ _).trans ?_
  refine(Koala7014.RevisedJet22J.ncU9).trans ?_
  change 15384*(d-0)+Koala7014.RevisedJet22J.nao2 (d-0)+136637*0≤26293691
  have:=Koala7014.RevisedJet22J.nbs4 (d-0)
  omega
 constructor
 · change _<274861129857
   omega
 unfold Kcost1
 dsimp only
 apply max_le Dp
 set n:=129*p7000-1000*lamMode1 178286 k (d,0,0,0)
 have h:248567438857≤n:=by
  change 248567438857≤274861129857-_
  omega
 have hp:0<n:=by omega
 rw[Nat.div_le_iff_le_mul_add_pred (Nat.mul_pos hp hp)]
 change 40000*274861129857*(274861129857+n)+n*n-1≤_
 have h₂:40000*274861129857*(274861129857+n)≤94000*(n*n):=by
  have hx:=Nat.mul_le_mul_right n h
  nlinarith only[h,hx]
 clear * - h h₂; omega
theorem Input.nEs8(h:Input r g t B V F a w)(hΓ:Γ⊆t){H:Law}
  (hn:H≠0){D E:ℕ}(hd:degreeOf 0 H≤D)(hv:degreeOf 1 H=0)
  (hm:degreeOf 2 H<p)(he:seedDegree H≤E)(hhi:D≤1699)
  (hh:Counts g Γ H):
  10000*Γ.card≤10000*D+10000*E+94000*(D+1)*E:=by
 obtain⟨heps,hk⟩:=Curve.nh0x (d:=D+1) (k:=131071+(B.natDegree-a)) (by omega)
  (by have:=h.upper;omega)
 refine h.scalar_cost hΓ (pack_ne hm hn)
  (Nat.eq_zero_of_le_zero ((pack_degree1 H).trans hv.le)) (pack_degree2 H)
  ((pack_degree0 H).trans hd) ((pack_degree3 H).trans he) (by omega) (by omega)
  (hhi.trans_lt Dp) heps hk ?_
 intro z hz
 rw[pack_scalar hv]
 exact hh z hz
end Quartz72
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section.Live72
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Auction Iris71.Dual
section
open MvPolynomial (degreeOf)
open scoped Classical
variable{g:Decoders}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}
variable(q:Live72 g w t Γ h P r)
set_option maxHeartbeats 3800000
set_option maxRecDepth 22000
include q
theorem scalarAxis(axis:isAxis P=true)(hn:F≠0)(hm:F∈P)
  (hf:degreeOf 2 F=0)(hy:planeY F=0)
  (hx:θ/2*(planeX F:ℚ)≤degreeG P)(ha:θ/2*(planeA F:ℚ)≤degreeJ P)
  (hb:θ/2*(planeB F:ℚ)≤degreeI P):
  False:=by
 obtain⟨hg,hi,hj⟩:=q.axisScale axis
 norm_num[Lines.A,Lines.B,θ] at hi hj hx ha hb
 have hx':(planeX F:ℚ)≤57/100*r.G:=by linarith only[hx,hg,q.degrees.1]
 have ha':(planeA F:ℚ)≤81*r.J:=by linarith only[ha,hj,q.degrees.1,q.degrees.2.2.2]
 have hb':(planeB F:ℚ)≤714/100*(r.H-r.G/2):=by linarith only[hb,hi,q.front]
 have hx₀:(planeX F:ℚ)≤1699:=by linarith only[hx',q.degrees.2.1]
 have ha₀:(planeA F:ℚ)≤120000:=by linarith only[ha',q.right]
 have h₀:planeA F<p7000:=by
  exact_mod_cast ha₀.trans_lt (show(120000:ℚ)<p7000 by norm_num[p7000])
 obtain⟨u,B,V,J,a,i⟩:=q.na63
 obtain⟨G,hG,hxG,hyG,haG,hbG,hc⟩:=DivisorBox.ncd4 hn hf (fun z hz=>q.cover z hz _ hm)
 have hu:=i.nEs8 (E:=planeA F+p7000*planeB F) q.subset hG
  ((Quartz72.degree0_jetDegree G).trans hxG) (Nat.eq_zero_of_le_zero (hyG.trans hy.le))
  (haG.trans_lt h₀) (Nat.add_le_add haG (Nat.mul_le_mul_left _ hbG)) (by exact_mod_cast hx₀) hc
 have h₁:=mul_le_mul hx₀ ha' (Nat.cast_nonneg _) (by norm_num)
 have h₂:=mul_le_mul hx' hb' (Nat.cast_nonneg _) (mul_nonneg (by norm_num) q.degrees.1)
 have hs:=q.reserve
 have ht:=Nat.cast_le (α:=ℚ) |>.mpr hu
 norm_num[p7000] at ht
 have high:=q.high
 norm_num[Dual.val,Dual.unit,rat] at high
 have hh:=mul_le_mul_of_nonneg_right q.left q.degrees.2.2.1
 unfold Settlement.scale at hs
 linarith only[ht,hs,h₁,h₂,hx',ha',hb',q.degrees.1,q.degrees.2.2.1,q.degrees.2.2.2,
  q.front,sq_nonneg (r.H-r.G),sq_nonneg r.H,high,hh]
theorem shortAxis(hv:dim (planeIdeal P)=2):
  False:=by
 obtain⟨axis,F,d,p,hf,hy,hb⟩:=q.hollow hv
 obtain⟨hi,hj⟩:=Hollow.scalar_heights q.parent hv p
 exact q.scalarAxis axis p.prime.ne_zero hf p.free hy (Hollow.scalar_degree q.parent p) hj hi
theorem flatAxis(axis:isAxis P=true)(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (hy:planeY F=0):False:=by
 have hval (n:ℕ):θ/2*(n:ℚ)≤(2*θ-θ^2)*((d:ℚ)*n):=
  (mul_le_mul_of_nonneg_right (by norm_num[θ]:θ/2≤2*θ-θ^2) (Nat.cast_nonneg n)).trans
   (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (by exact_mod_cast p.pos)) (by norm_num[θ]))
 apply q.scalarAxis axis p.prime.ne_zero p.mem p.free hy _
  ((hval _).trans (p.lowerJ q.parent.prime q.parent.size hv))
  ((hval _).trans (p.lowerI q.parent.prime q.parent.size hv))
 have h₁:=p.fee_le q.parent.size
 rw[Plane.fee,hy,Nat.cast_zero,mul_zero,add_zero] at h₁
 unfold θ at *
 linarith only[h₁,Nat.cast_nonneg (α:=ℚ) (planeX F)]
end
section
open scoped Classical
variable{g:Decoders}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}
variable(q:Live72 g w t Γ h P r)
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
include q
theorem axisCubic(axis:isAxis P=true)(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (hy:planeY F=1):4≤planeX F:=by
 by_contra! hx
 obtain⟨hg,hi,_⟩:=q.axisScale axis
 have h₁:=p.fee_le q.parent.size
 have h₂:=(mul_le_mul_of_nonneg_left
  (le_mul_of_one_le_left (Nat.cast_nonneg (planeB F)) (by exact_mod_cast p.pos:(1:ℚ)≤d))
  (by norm_num[θ]:0≤2*θ-θ^2)).trans (p.lowerI q.parent.prime q.parent.size hv)
 rw[Plane.fee,hy,Nat.cast_one] at h₁
 norm_num[Lines.B,θ] at h₁ h₂ hi
 have hv₁:10751/1000≤r.G:=by linarith only[hg,p.one_le q.parent.size (by omega)]
 have hb:(planeB F:ℚ)≤214/100*(r.H-r.G/2):=by linarith only[h₂,hi,q.front]
 have ha:planeA F≤450000:=by
  have hd:=(q.planar hv p).2.1
  exact_mod_cast (show(planeA F:ℚ)≤450000 by linarith only[hd,q.right,q.degrees.1])
 obtain⟨u,B,V,J,a,i⟩:=q.na63
 obtain⟨G,hG,hxG,hyG,haG,hbG,hc⟩:=DivisorBox.ncd4 p.prime.ne_zero p.free
  (fun z hz=>q.cover z hz _ p.mem)
 have he:Quartz72.seedDegree G≤450000+Soft.Twist.p*planeB F:=
  Nat.add_le_add (haG.trans ha) (Nat.mul_le_mul_left _ hbG)
 have hs:=q.count
 have ht:=q.high
 norm_num[Dual.val,Dual.unit,rat] at ht
 unfold Settlement.scale at hs
 have hq:=haG.trans_lt (ha.trans_lt (show 450000<Soft.Twist.p by decide))
 by_cases h₀:planeX F≤2∧planeB F≤14
 · have he':=Quartz72.Pressure.nkR6 i q.subset hG hq (hxG.trans h₀.1)
    (hyG.trans hy.le) (he.trans (by unfold Soft.Twist.p;clear * - h₀; omega)) hc
   have h₃:=Nat.cast_le (α:=ℚ) |>.mpr he'
   push_cast at h₃
   linarith only[h₃,ht,hs,hv₁,q.front]
 have hs':=i.general_cubic q.subset (E:=p7000*max (planeB F) 20+450010)
  (by unfold p7000;clear * -; omega) hG hq (hxG.trans (by omega)) (hyG.trans hy.le)
  (by unfold p7000 Soft.Twist.p at *;clear * - he; omega) hc
 have h₃:=Nat.cast_le (α:=ℚ) |>.mpr hs'
 norm_num[p7000] at h₃
 have h₄:((46999549990-2130706433*max (planeB F) 20:ℕ):ℚ)≤4385421330:=by
  exact_mod_cast (show 46999549990-2130706433*max (planeB F) 20≤4385421330 by clear * -; omega)
 by_cases hb₀:20≤planeB F
 · have hu:(20:ℚ)≤planeB F:=by exact_mod_cast hb₀
   rw[max_eq_left hu] at h₃
   linarith only[h₃,h₄,ht,hs,hv₁,hb,hu]
 have hu:(planeB F:ℚ)≤20:=by exact_mod_cast (show planeB F≤20 by omega)
 rw[max_eq_right hu] at h₃
 rcases lt_or_ge (planeX F) 3 with u|u
 · have hv':(15:ℚ)≤planeB F:=by exact_mod_cast (show 15≤planeB F by omega)
   linarith only[h₃,h₄,ht,hs,hv₁,hb,hv']
 have hv':(3:ℚ)≤planeX F:=by exact_mod_cast u
 linarith only[h₃,h₄,ht,hs,hg,h₁,hv',q.front]
theorem cuts(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d):
  (planeX F:ℚ)≤4*r.G∧(planeA F:ℚ)≤260*(r.J-r.G/2) ∧
  (planeB F:ℚ)≤23*(r.H-r.G/2) ∧
  (1≤planeB F∨(1≤planeA F∧1≤planeY F)) ∧
  (planeY F=0→137≤planeX F) ∧
  (isAxis P=true→1≤planeY F∧(planeY F=1→4≤planeX F)) ∧
  Dual.val 15000000≤r.G:=by
 obtain⟨hx,ha,hb,hm⟩:=q.planar hv p
 have h₀:=q.banShort hv p
 refine⟨hx,ha,hb,hm,h₀,fun h=>⟨Nat.pos_of_ne_zero (q.flatAxis h hv p),q.axisCubic h hv p⟩,?_⟩
 have h₁:(1:ℚ)≤planeX F:=by
  exact_mod_cast (show 1≤planeX F by have:=p.xy;omega)
 norm_num[Dual.val,Dual.unit,rat]
 linarith only[h₁,hx]
theorem plane:
  dim (planeIdeal P)=3∧ ∃F d,PlaneLaw P F d:=by
 rcases q.parent.projection with hv|h
 · exact(q.shortAxis hv).elim
 exact h
end
end Iris71.Certificate.Corridor.Section.Live72
end
noncomputable section
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{J C:Ideal R}{F:R}{P:Phase}{s:K}
variable{G:Decoders}{Γ t:Finset K}{h l w M N:ℕ}{x m n g η:ℚ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
section
theorem nc5y(ht:Tuning72 P h)(hc:2*max (59883+(P.L₀:ℚ)) ((513+P.L₀)/θ)≤P.L₂)
  (hm:n≤ m)(hn:0≤n)(hg:Plane.fee θ m n≤g)
  (hl:(l:ℚ)≤2*m)(hw:(w:ℚ)≤2*n):
  ((nav3 h:ℚ)+513)*l+59370*w≤P.L₂*g:=by
 have hu:=Link.high_weight (B:=513+P.L₀) (R:=59883+P.L₀) Dual.slope (by positivity)
  (by linarith) hl hw hm hn hg
 have hg':=hn.trans ((Dual.slope.le_fee hm).trans hg)
 have hy:=mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℚ)).mpr ht.value) (Nat.cast_nonneg l)
 unfold Link.weight Link.factor at hu
 linarith only[hu,hy,mul_le_mul_of_nonneg_right hc hg']
end
section
theorem Flow.Branch.no0m(q:Flow.Branch C F)(hp:C.IsPrime)
  (hs:Nonconstant C 3)(hl:C≤J)(hj:J.IsPrime)(hd:dim J=1)
  (he:pEquation∈J)(hs':Nonconstant J 3)(hu:Nonconstant J 0)(hn:lineN J<p7000)
  (hz:On G s J Γ)(pk:naf3 G s t h)(ht:Tuning72 P h)(hΓ:Γ⊆t)
  (hc:2*max (59883+(P.L₀:ℚ)) ((513+P.L₀)/θ)≤P.L₂)(hg:Plane.fee θ m n≤g)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=2*n)
  (hb:Plane.DirectBox (planeX F) (planeY F) (lineN J) m n):
  reciprocal (P.L₂*g)*Γ.card ≤
   (2*m-2*n)*mixed J [axisU]+(2*n-1)*mixed J [frame 1 1]:=by
 obtain⟨A,hA,hy,hx,ha⟩:=q.over hp hs
 apply via_line hj hd hs'
 intro E _ _ _ _ _ f hf
 apply via_line (show(projected true J).IsPrime from hj.comap _)
  (projected_line hj hd hs' true) (projected_varies hs' true)
 intro E' _ _ _ _ _ f' hf'
 have b:Plane.DirectBox (Plane.total A) A.natDegree (finrank (Generic 1) E') m n:=by
  rw[hx,hy,←hf'.degree]
  exact⟨hb.one,hb.order,hb.horizontal,hb.vertical,hb.more,(line_projection_le hj hd hs' true).trans hb.size⟩
 obtain⟨l,w,hl₀,hw₀,hl₁,hw₁,hfit⟩:=b.caps hM hN
 have hv:0<A.natDegree:=by exact_mod_cast (show(0:ℚ)<A.natDegree from lt_of_lt_of_le (by norm_num) b.one)
 have hr:=hfit.span hA (hf'.plane_zero (hl q.mem) q.free ha) hv (hf'.adjoin_pair he)
 have htop:lifted f' l w= ⊤ := top_unique (hr.ge.trans (lift_plane f'))
 have hn₀:0≤n:=(Nat.cast_nonneg _).trans hb.vertical
 have hx:=nc5y (l:=l) (w:=w) ht hc hb.more hn₀ hg
  (by linarith only[hl₁]) (by linarith only[hw₁])
 have hs₀:=hf.flat_span (d:=l) (w:=w) hf' htop
 simp only[flatCaps,ite_true] at hs₀
 have hbill:=hf.nl2Z (w:=w) (d:=l) (x:=P.L₂*g) hd.le hu hz pk ht hΓ hn hw₀ hl₀ hx hs₀
 exact hbill.trans (direct_caps hd.le hl₁ hw₁)
end
end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo.Flow
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
section
open Module Submodule MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Plane (takeUV insertUV Triple)
local notation "v" => MvPolynomial.X
local notation "Biv" => Polynomial (Polynomial (Generic 1))
local notation "Quad" => MvPolynomial (Fin 4) (Generic 1)
local notation "toFour" => (rename Fin.castSucc : Triple (Generic 1) →ₐ[Generic 1] Quad)
variable{J C:Ideal R}{F Q:R}{P:Phase}{s:K}
variable{G:Decoders}{Γ t:Finset K}{h d:ℕ}{x m n g η D:ℚ}
theorem Branch.ncY7(q:Branch C F)(hp:C.IsPrime)
  (hs:Nonconstant C 3)(hy:planeY F=0)(hl:C≤J)(hj:J.IsPrime)(hd:dim J=1)
  (hs':Nonconstant J 3)(hu:Nonconstant J 0)(hn:lineN J<p7000)
  (hz:On G s J Γ)(pk:naf3 G s t h)(ht:Tuning72 P h)(hΓ:Γ⊆t)
  (hx:(((nav3 h):ℕ):ℚ)*planeX F≤x)(hm:(planeX F:ℚ)≤D):
  reciprocal x*Γ.card≤D*mixed J [axisU]:=by
 apply via_line hj hd hs'
 intro E _ _ _ _ _ f hf
 have hv:1≤planeX F:=by rw[q.value_degree hy];exact q.value_pos hp hs hy
 exact(hf.nc0f hd.le hu hz pk ht hΓ hn hv hx
  ((q.scalar_poly hp hs hy hl hf).trans (Nat.le_succ _))).trans
  (mul_le_mul_of_nonneg_right hm (mixed_nonneg (proper1 axisU_good) hd.le))
theorem nc5x(hj:J.IsPrime)(hd:dim J=1)(hs':Nonconstant J 3)
  (hu:Nonconstant J 0)(hn:lineN J<p7000)(hz:On G s J Γ)
  (pk:naf3 G s t h)(ht:Tuning72 P h)(hΓ:Γ⊆t)
  (hD:2≤D)(hj':lineN J≤D):
  reciprocal (P.L₀*D)*Γ.card≤(D-1)*mixed J [axisU]:=by
 apply via_line hj hd hs'
 intro E _ _ _ _ _ f hf
 have h₁:1≤ ⌊D-1⌋₊ := Nat.le_floor (by push_cast;linarith only[hD])
 have h₂:=Nat.floor_le (by linarith only[hD]:0≤D-1)
 have hx:(((nav3 h):ℕ):ℚ)*⌊D-1⌋₊ ≤ P.L₀*D:=
  mul_le_mul (Nat.cast_le.mpr ht.value) (by linarith only[h₂]) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
 rw[hf.degree] at hj'
 have h₃:finrank (Generic 1) E≤ ⌊D-1⌋₊+1:=by
  apply Nat.sub_le_iff_le_add.mp
  apply Nat.le_floor
  rw[Nat.cast_sub (Module.finrank_pos (R:=Generic 1) (M:=E)),Nat.cast_one]
  linarith only[hj']
 exact(hf.nc0f hd.le hu hz pk ht hΓ hn h₁ hx ((minpoly.natDegree_le _).trans h₃)).trans
  (mul_le_mul_of_nonneg_right h₂ (mixed_nonneg (proper1 axisU_good) hd.le))
end
section
open Module Submodule MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{J C:Ideal R}{F Q:R}{P:Phase}{s:K}
variable{G:Decoders}{Γ t:Finset K}{h d:ℕ}{x y m n g η D:ℚ}
inductive Fare72(P:Phase) (m n g:ℚ) (x y:ℕ):ℚ→ℚ→ℚ→ Prop
 | high (hn:1≤n) (M N:ℕ) (hm:(M:ℚ)=2*m) (hv:(N:ℚ)=2*n):
  Fare72 P m n g x y (P.L₂*g) (2*m-2*n) (2*n-1)
 | scalar (hn:n=0) (hm:2≤ m):
  Fare72 P m n g x y (P.L₂*g) m (1/8)
 | low (hx:x≤6) (hy:y≤1):
  Fare72 P m n g x y (P.L₀*lowDegree g) (lowDegree g-1) (1/8)
 | cut {D:ℚ} (hx:x≤6) (hy:y≤1) (hD:7≤D) (hd:D≤lowDegree g)
   (hf:2*m+max 0 ((x:ℚ)-2)*n≤D):
  Fare72 P m n g x y (P.L₀*lowDegree g) (D-1) (1/8)
theorem Fare72.prices{x y:ℕ}{k u l:ℚ}(q:Fare72 P m n g x y k u l)(hm:n≤ m)(hg:0≤g):
  0≤k∧0≤u∧1/8≤l:=by
 cases q with
 | high hn _ _ _ _=>
  exact⟨by positivity,by linarith only[hm],by linarith only[hn]⟩
 | scalar _ h=>exact⟨by positivity,by linarith only[h],le_rfl⟩
 | low _ _=>
  have hh:10≤lowDegree g:=le_max_left _ _
  exact⟨mul_nonneg (Nat.cast_nonneg _) (by linarith only[hh]),by linarith only[hh],le_rfl⟩
 | cut _ _ hD hd _=>
  exact⟨mul_nonneg (Nat.cast_nonneg _) (by linarith only[hd,hD]),by linarith only[hD],le_rfl⟩
theorem low_cut{r xBound V:ℚ}
  (hb:V≤(xBound-1-1)*r+(1+1)*m)(hr:0≤r)(hn:r≤n)
  (hf:2*m+max 0 (xBound-2)*n≤D):V≤D:=by
 have h₀:=mul_le_mul_of_nonneg_right (le_max_right (0:ℚ) (xBound-2)) hr
 have h₁:=mul_le_mul_of_nonneg_left hn (le_max_left (0:ℚ) (xBound-2))
 linarith only[h₀,h₁,hb,hf]
theorem LawBudget.ni3l(b:LawBudget C F Q m n)(hj:J.IsPrime)(hd:dim J=1)
  (hl:C≤J)(hq:Q∈J)(hs:Nonconstant J 3)(hu:Nonconstant J 0)
  (hz:On G s J Γ)(pk:naf3 G s t h)(ht:Tuning72 P h)(hΓ:Γ⊆t)
  (hx:planeX F≤6)(hy:planeY F≤1)(hD:7≤D)(hd':D≤lowDegree g)
  (hf:2*m+max 0 ((planeX F:ℚ)-2)*n≤D):
  reciprocal (P.L₀*lowDegree g)*Γ.card≤(D-1)*mixed J [axisU]:=by
 have hn:=b.small hj hd hl hq
 rcases b.cut.kind with ⟨hy',_,_⟩ | ⟨N,A,hc⟩
 · have hx':(planeX F:ℚ)≤6:=by exact_mod_cast hx
   exact b.branch.ncY7 b.prime b.seed hy' hl hj hd hs hu hn hz pk ht hΓ
    (mul_le_mul (Nat.cast_le.mpr ht.value) (by linarith only[hx',hD,hd'])
     (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith only[hx',hD,hd'])
 have h₁:planeY F=1:=le_antisymm hy hc.vertical
 rw[h₁] at hc
 have h₂:=b.bound hc
 rw[Nat.cast_one] at h₂
 have h₃:=low_cut h₂ b.lower b.value hf
 apply le_trans (mul_le_mul_of_nonneg_right
  (reciprocal_anti (mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg P.L₀))) (Nat.cast_nonneg _))
 exact nc5x hj hd hs hu hn hz pk ht hΓ (by linarith only[hD])
  ((component_cut b.prime b.size b.cut.proper hj hd hl hq (proper1 S_good) rfl
   (varied_good _) (varied_var _)).trans h₃)
theorem LawBudget.no4q(b:LawBudget C F Q m n)(hj:J.IsPrime)(hd:dim J=1)
  (hl:C≤J)(hq:Q∈J)(hs:Nonconstant J 3)(hu:Nonconstant J 0)
  (hz:On G s J Γ)(pk:naf3 G s t h)(ht:Tuning72 P h)(hΓ:Γ⊆t)
  (hg:Plane.fee θ m n≤g)(hx:planeX F≤6)(hy:planeY F≤1):
  reciprocal (P.L₀*lowDegree g)*Γ.card≤(lowDegree g-1)*mixed J [axisU]:=by
 have hD:10≤lowDegree g:=le_max_left _ _
 have hn:=b.small hj hd hl hq
 rcases b.cut.kind with ⟨hy',_,_⟩ | ⟨N,D,hc⟩
 · have hx':(planeX F:ℚ)≤6:=by exact_mod_cast hx
   exact b.branch.ncY7 b.prime b.seed hy' hl hj hd hs hu hn hz pk ht hΓ
    (mul_le_mul (Nat.cast_le.mpr ht.value) (by linarith only[hx',hD])
     (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith only[hx',hD])
 have h₁:planeY F=1:=le_antisymm hy hc.vertical
 rw[h₁] at hc
 exact nc5x hj hd hs hu hn hz pk ht hΓ (by linarith only[hD])
  ((component_cut b.prime b.size b.cut.proper hj hd hl hq (proper1 S_good) rfl
   (varied_good _) (varied_var _)).trans (b.low hc hx hg))
end
section
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{J C:Ideal R}{F Q:R}{P:Phase}{s:K}
variable{G:Decoders}{Γ t:Finset K}{h x y M N:ℕ}{m n g η D k u l:ℚ}
theorem LawBudget.neZ0(b:LawBudget C F Q m n)(hj:J.IsPrime)(hd:dim J=1)
  (hl:C≤J)(hq:Q∈J)(hs:Nonconstant J 3)(hu:Nonconstant J 0)
  (hz:On G s J Γ)(pk:naf3 G s t h)(ht:Tuning72 P h)(hΓ:Γ⊆t)
  (hc:2*max (59883+(P.L₀:ℚ)) ((513+P.L₀)/θ)≤P.L₂)(hg:Plane.fee θ m n≤g)(hy:planeY F=0):
  reciprocal (P.L₂*g)*Γ.card≤ m*mixed J [axisU]:=by
 have hs₁:0≤ m:=le_trans (by norm_num) b.min
 have hs₂:=(Nat.cast_nonneg _).trans b.height
 have hh:=nc5y (l:=planeX F) (w:=0) ht hc b.order hs₂ hg
  (by linarith only[b.width,hs₁]) (by push_cast;linarith only[hs₂])
 rw[Nat.cast_zero,mul_zero,add_zero] at hh
 exact b.branch.ncY7 b.prime b.seed hy hl hj hd hs hu (b.small hj hd hl hq)
  hz pk ht hΓ (by linarith only[hh,Nat.cast_nonneg (α:=ℚ) (planeX F)]) b.width
theorem LawBudget.nob2(b:LawBudget C F Q m n)(hj:J.IsPrime)(hd:dim J=1)
  (hl:C≤J)(hq:Q∈J)(hs:Nonconstant J 3)(hu:Nonconstant J 0)
  (hz:On G s J Γ)(pk:naf3 G s t h)(ht:Tuning72 P h)(hΓ:Γ⊆t)
  (hc:2*max (59883+(P.L₀:ℚ)) ((513+P.L₀)/θ)≤P.L₂)(hg:Plane.fee θ m n≤g)
  (hx:planeX F≤x)(hy:planeY F≤y)(q:Fare72 P m n g x y k u l):
  reciprocal k*Γ.card≤u*mixed J [axisU]+l*mixed J [frame 1 1]:=by
 have h₀:=mixed_nonneg (proper1 axisU_good) hd.le
 have h₁:=h₀.trans (line_pair_le hd.le)
 cases q with
 | cut hx' hy' hD hd' hf=>
  have hle:max (0:ℚ) ((planeX F:ℚ)-2)≤ max 0 ((x:ℚ)-2):=
   max_le_max le_rfl (sub_le_sub (Nat.cast_le.mpr hx) le_rfl)
  have hn:=b.lower.trans b.value
  have h₃:=(add_le_add (le_refl (2*m)) (mul_le_mul_of_nonneg_right hle hn)).trans hf
  exact(b.ni3l hj hd hl hq hs hu hz pk ht hΓ (hx.trans hx') (hy.trans hy') hD hd' h₃).trans
   (le_add_of_nonneg_right (mul_nonneg (by norm_num) h₁))
 | low hx' hy'=>
  exact(b.no4q hj hd hl hq hs hu hz pk ht hΓ hg (hx.trans hx') (hy.trans hy')).trans
   (le_add_of_nonneg_right (mul_nonneg (by norm_num) h₁))
 | scalar hn _=>
  have hv:planeY F=0:=Nat.eq_zero_of_le_zero
   (by exact_mod_cast b.height.trans_eq hn)
  exact(b.neZ0 hj hd hl hq hs hu hz pk ht hΓ hc hg hv).trans
   (le_add_of_nonneg_right (mul_nonneg (by norm_num) h₁))
 | high hn M N hM hN=>
  rcases b.cut.kind with ⟨hv,_,_⟩ | ⟨a,d,hp⟩
  · apply(b.neZ0 hj hd hl hq hs hu hz pk ht hΓ hc hg hv).trans
    linarith only[mul_nonneg (sub_nonneg.mpr b.min) h₀,mul_le_mul_of_nonneg_left
     (line_pair_le hd.le) (show 0≤2*n-1 by linarith only[hn])]
  exact b.branch.no0m b.prime b.seed hl hj hd (hl b.graph) hs hu (b.small hj hd hl hq)
   hz pk ht hΓ hc hg hM hN (b.direct hp b.width b.height b.cut.proper hj hd hl hq)
end
section
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval)
variable{J C Z₀:Ideal R}{L:List (Ideal R)}{F Q:R}{P:Phase}{s:K}
variable{G:Decoders}{Γ t:Finset K}{h x y:ℕ}{m n g η k u l:ℚ}
theorem LawBudget.sum72(b:LawBudget C F Q m n)(hz:On G s C Γ)(pk:naf3 G s t h)
  (ht:Tuning72 P h)(hΓ:Γ⊆t)(hr:Clear C G s Γ)(hc:2*max (59883+(P.L₀:ℚ)) ((513+P.L₀)/θ)≤P.L₂)
  (hg:Plane.fee θ m n≤g)(hx:planeX F≤x)(hy:planeY F≤y)
  (q:Fare72 P m n g x y k u l):
  reciprocal k*Γ.card≤u*mixed C [varied Ω Q,axisU]+l*mixed C [varied Ω Q,frame 1 1]+
   reciprocal k*mixed C [varied Ω Q,S]:=by
 obtain⟨L,hL⟩:=proper_cut b.prime b.cut.proper (show dim C=1+1 from b.size)
 have h₀:=q.prices b.order ((b.lower.trans b.value).trans ((Dual.slope.le_fee b.order).trans hg))
 have hl₀:=(reciprocal_eighth k).trans h₀.2.2
 have hl₁:=(reciprocal_nn k).trans hl₀
 apply le_trans _ (split_cost hL b.size h₀.2.1 hl₁ (reciprocal_nn k))
 apply div_sum hL b.prime b.size b.cut.proper hz
  (fun z hz'=>b.cut.zeros _ _ _ (hz z hz' _ b.branch.mem)) (reciprocal_nn k)
 intro J hj Γ' hsub h'
 obtain⟨hJ,hl,hf,hj'⟩:=hL.has J hj
 have hu:=mixed_nonneg (proper1 axisU_good) hj'.le
 have hv:=hu.trans (line_pair_le hj'.le)
 have hs:=mul_nonneg (reciprocal_nn k) (lineN_nn hj'.le)
 by_cases h₃:Nonconstant J 3
 · by_cases h₁:Nonconstant J 0
   · exact(b.nob2 hJ hj' hl hf h₃ h₁ h' pk ht (hsub.trans hΓ) hc hg hx hy q).trans
      (le_add_of_nonneg_right hs)
   have hh:=nbE7 h' h₁ pk ht (hsub.trans hΓ)
   exact(mul_le_mul_of_nonneg_left (hh.trans (lineN_pos hJ hj' h₃)) (reciprocal_nn k)).trans
    (le_add_of_nonneg_left (add_nonneg (mul_nonneg h₀.2.1 hu) (mul_nonneg hl₁ hv)))
 have hh:=(hr.weaken le_rfl hsub).vertical hJ hj' hl (hl b.graph) h₃ h'
 exact(mul_le_mul hl₀ hh (Nat.cast_nonneg _) hl₁).trans
  ((le_add_of_nonneg_left (mul_nonneg h₀.2.1 hu)).trans (le_add_of_nonneg_right hs))
end
section
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{C:Ideal R}{F Q:R}{P:Phase}{s:K}
variable{G:Decoders}{Γ t:Finset K}{h x y:ℕ}{m n g η k u l a w:ℚ}
local notation "U" => axisU
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem LawBudget.nc4Q(b:LawBudget C F Q m n)(hz:On G s C Γ)(pk:naf3 G s t h)
  (ht:Tuning72 P h)(hΓ:Γ⊆t)(hr:Clear C G s Γ)(hc:2*max (59883+(P.L₀:ℚ)) ((513+P.L₀)/θ)≤P.L₂)
  (hg:Plane.fee θ m n≤g)(hx:planeX F≤x)(hy:planeY F≤y)
  (q:Fare72 P m n g x y k u l)(ha:(planeA F:ℚ)≤a)(hw:0≤w):
  reciprocal k*Γ.card≤row x y a k u l w (area C):=by
 have h₀:=q.prices b.order ((b.lower.trans b.value).trans ((Dual.slope.le_fee b.order).trans hg))
 apply(b.sum72 hz pk ht hΓ hr hc hg hx hy q).trans
 apply add_le_add
 · exact add_le_add
    (mul_le_mul_of_nonneg_left (b.cut.upper b.prime b.size.le ha (Nat.cast_le.mpr hy)) h₀.2.1)
    (mul_le_mul_of_nonneg_left (b.cut.second b.size.le ha (Nat.cast_le.mpr hx))
     (le_trans (by norm_num) h₀.2.2))
 exact mul_le_mul_of_nonneg_left ((b.cut.seed b.prime b.size b.seed
  (Nat.cast_le.mpr hx) (Nat.cast_le.mpr hy)).trans (le_add_of_nonneg_right
   (mul_nonneg hw (positive2 b.size.le (frame_good ..) S_good)))) (reciprocal_nn k)
end
section
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{Z₀:Ideal R}{F:R}{d:ℕ}{P:Phase}{z:Entry}{Γ:Finset K}
variable{k u l v:ℚ}
section
def na0K(g:ℚ):ℚ:=550230*(g/θ)^2
def na0L(m:ℚ):ℚ:=275113*m
structure Trial72(P:Phase) (z:Entry) (Z₀:Ideal R) (F:R) (d:ℕ) (Γ:Finset K):Prop where
 parent:Parent Z₀ false
 view:dim (planeIdeal Z₀)=3
 law:PlaneLaw Z₀ F d
 total:1≤planeX F
 active:1≤planeB F
 size:degreeG Z₀=z.G
 left:degreeI Z₀=z.I
 right:degreeJ Z₀=z.R
 cap:z.R≤300000
 usable:z.N=0∨z.N*Census.scale+na0K z.G≤Γ.card
 paid:∀k u l:ℚ,Fare72 P (depthM Z₀) (depthN Z₀) z.G (planeX F) (planeY F) k u l →
  reciprocal k*Γ.card ≤
   row (planeX F) (planeY F) (planeHeight F) k u l (na0L (depthM Z₀)) (graphArea Z₀)
theorem Trial72.factor(q:Trial72 P z Z₀ F d Γ):
  Link.jet θ (indexS Z₀) (indexX Z₀)≤ inflate*Census.p*z.I:=by
 have hh:=graph_price q.parent.size
 rw[q.left,q.right] at hh
 have hi:=q.law.lowerI q.parent.prime q.parent.size q.view
 rw[q.left] at hi
 have hb:(1:ℚ)≤(d:ℚ)*planeB F:=one_le_mul_of_one_le_of_one_le
  (by exact_mod_cast q.law.pos) (by exact_mod_cast q.active)
 apply hh.trans
 norm_num[p7000,θ,inflate,Census.p] at hi ⊢
 linarith only[q.cap,hi,hb]
end
section
theorem Trial72.loss(q:Trial72 P z Z₀ F d Γ):
  extra (planeX F) (planeY F) (depthM Z₀) (depthN Z₀)
   (na0L (depthM Z₀))≤na0K z.G:=by
 have hx:=depth_width q.parent.size q.law
 have hy:=depth_height q.law
 have ho:=depth_order q.parent.size
 have hm:=(show(1:ℚ)≤planeX F by exact_mod_cast q.total).trans hx
 have hm':=le_trans (by norm_num:(0:ℚ)≤1) hm
 apply(extra_bound ho hx (hy.trans ho) ((Nat.cast_nonneg _).trans hy)).trans
 have hh:=pow_le_pow_left₀ hm' (depth_global q.law q.parent.size q.size.le) 2
 unfold na0L na0K
 linarith only[hh,mul_le_mul_of_nonneg_left hm hm',hm']
theorem Trial72.bill(q:Trial72 P z Z₀ F d Γ)
  (hf:Fare72 P (depthM Z₀) (depthN Z₀) z.G (planeX F) (planeY F) k u l)(hv:0≤v)
  (hr:u*((planeY F+1/2:ℚ)*indexX Z₀)+l*(indexS Z₀+planeX F*indexX Z₀) ≤
   v*Link.jet θ (indexS Z₀) (indexX Z₀)):
  reciprocal k*z.N*Census.scale≤ inflate*Census.p*z.I*v:=by
 have ho:=depth_order q.parent.size
 have hg:=(graph_fee q.parent.size).trans q.size
 have hn:=(Nat.cast_nonneg _).trans (depth_height q.law)
 have h₀:=hf.prices ho (hn.trans ((Dual.slope.le_fee ho).trans hg.le))
 have hh:=(q.paid k u l hf).trans (row_plane q.law q.parent.prime q.parent.size
  q.parent.seeds q.view q.total h₀.2.1 (by linarith only[h₀.2.2]))
 have hi:=(graph_index q.parent.size).jet_nn Dual.slope
 have ht:=mul_le_mul_of_nonneg_left q.factor hv
 rcases q.usable with he|he
 · rw[he,mul_zero,zero_mul]
   exact mul_nonneg (hi.trans q.factor) hv
 linarith only[hr,ht,hh,mul_le_mul_of_nonneg_left (add_le_add_right q.loss
  (z.N*Census.scale) |>.trans he) (reciprocal_nn k)]
theorem Trial72.bill_low(q:Trial72 P z Z₀ F d Γ)
  (hy:planeY F=1)(hf:Fare72 P (depthM Z₀) (depthN Z₀) z.G (planeX F) (planeY F) k u l)(hv:0≤v)
  (hr:u*(indexX Z₀+graphArea Z₀ (frame 1 1) (frame 1 1))+l*(indexS Z₀+planeX F*indexX Z₀) ≤
   v*Link.jet θ (indexS Z₀) (indexX Z₀)):
  reciprocal k*z.N*Census.scale≤ inflate*Census.p*z.I*v:=by
 have ho:=depth_order q.parent.size
 have hg:=(graph_fee q.parent.size).trans q.size
 have hn:=(Nat.cast_nonneg _).trans (depth_height q.law)
 have h₀:=hf.prices ho (hn.trans ((Dual.slope.le_fee ho).trans hg.le))
 have hh:=(q.paid k u l hf).trans (row_plane_low q.law q.parent.prime q.parent.size
  q.parent.seeds q.view q.total hy h₀.2.1 (by linarith only[h₀.2.2]))
 have hi:=(graph_index q.parent.size).jet_nn Dual.slope
 have ht:=mul_le_mul_of_nonneg_left q.factor hv
 rcases q.usable with he|he
 · rw[he,mul_zero,zero_mul]
   exact mul_nonneg (hi.trans q.factor) hv
 linarith only[hr,ht,hh,mul_le_mul_of_nonneg_left (add_le_add_right q.loss
  (z.N*Census.scale) |>.trans he) (reciprocal_nn k)]
end
end
end
section
open Module Submodule Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Iris71.Dual Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
variable{Z₀:Ideal R}{F:R}{d:ℕ}{P:Phase}{z:Entry}{Γ:Finset K}
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
private theorem plane_compare(hd:dim Z₀=3){A:System}(ha:Good A):
  mixed Z₀ [B₁,B₁,A]≤ mixed Z₀ [B₁,B₂,A] ∧
  2*mixed Z₀ [B₁,B₂,A]≤ mixed Z₀ [B₂,B₂,A]:=by
 have h:=jet_index ((proper1 ha).cons (frame_good 1 1)) hd.le
 rw[three_swap hd (frame_good 2 2) (frame_good 1 1) ha] at h
 have h₀:=mixed_nonneg (((proper1 ha).cons (frame_good 1 1)).cons (frame_good 1 1)) hd.le
 exact⟨by linarith only[h,h₀],jet_index ((proper1 ha).cons (frame_good 2 2)) hd.le⟩
theorem motion_S(hp:Parent Z₀ false)(hu:0< mixed Z₀ [B₁,S,T]):
  mixed Z₀ [B₁,B₁,S]*(mixed Z₀ [B₂,S,T]+mixed Z₀ [B₁,S,T]) ≤
   mixed Z₀ [B₂,B₂,S]*mixed Z₀ [B₁,S,T]:=by
 let:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
 let j:=generic slotsS Ω
 let e:=liftSystem (Generic 1) j
 have hs:=seed_first hp.seeds
 have h:=independent_slotsS hp.prime hs
 have h₀:=generic_dimension slotsS hp.prime h
 rw[hp.size,Fintype.card_fin] at h₀
 have h₁:dim (Z₀.map j)=2:=by unfold j;omega
 have h₂:=_root_.Atlas71.Multi.motion_reverse_pair (generic_prime slotsS hp.prime h).1 h₁
  ((frame_good 1 1).change_system (Generic 1) j)
  ((frame_good 2 2).change_system (Generic 1) j) (T_good.change_system (Generic 1) j)
 have he {A B:System} (ha:Good A) (hb:Good B):
   mixed (Z₀.map j) [e A,e B]=mixed Z₀ [A,B,S]:=
  (mixed_slotsS hp.prime hs ((proper1 hb).cons ha) hp.size.le).symm.trans
   (rotate3 hp.size.le S_good ha hb)
 have ht {A:System} (ha:Good A):
   mixed (Z₀.map j) [e A,e T]=mixed Z₀ [A,S,T]:=
  (he ha T_good).trans (mixed_perm (((proper1 S_good).cons T_good).cons ha)
   hp.size.le ((List.Perm.swap _ _ []).cons _))
 rw[ht (frame_good 1 1),ht (frame_good 2 2),
  he (frame_good 1 1) (frame_good 1 1),he (frame_good 1 1) (frame_good 2 2),
  he (frame_good 2 2) (frame_good 2 2)] at h₂
 exact h₂ hu (plane_compare hp.size S_good).1 (plane_compare hp.size S_good).2
theorem motion_T(hp:Parent Z₀ false)(hu:0< mixed Z₀ [B₁,S,T]):
  mixed Z₀ [B₁,B₁,T]*(mixed Z₀ [B₂,S,T]+mixed Z₀ [B₁,S,T]) ≤
   mixed Z₀ [B₂,B₂,T]*mixed Z₀ [B₁,S,T]:=by
 let:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
 let j:=generic slotsT Ω
 let e:=liftSystem (Generic 1) j
 have hs:=seed_other hp.seeds
 have h:=independent_slotsT hp.prime hs
 have h₀:=generic_dimension slotsT hp.prime h
 rw[hp.size,Fintype.card_fin] at h₀
 have h₁:dim (Z₀.map j)=2:=by unfold j;omega
 have h₂:=_root_.Atlas71.Multi.motion_reverse_pair (generic_prime slotsT hp.prime h).1 h₁
  ((frame_good 1 1).change_system (Generic 1) j)
  ((frame_good 2 2).change_system (Generic 1) j) (S_good.change_system (Generic 1) j)
 have he {A B:System} (ha:Good A) (hb:Good B):
   mixed (Z₀.map j) [e A,e B]=mixed Z₀ [A,B,T]:=
  (mixed_slotsT hp.prime hs ((proper1 hb).cons ha) hp.size.le).symm.trans
   (rotate3 hp.size.le T_good ha hb)
 rw[he (frame_good 1 1) S_good,he (frame_good 2 2) S_good,
  he (frame_good 1 1) (frame_good 1 1),he (frame_good 1 1) (frame_good 2 2),
  he (frame_good 2 2) (frame_good 2 2)] at h₂
 exact h₂ hu (plane_compare hp.size T_good).1 (plane_compare hp.size T_good).2
private theorem motion_pair_total{a b c d u v m p:ℚ}(hp:0≤p)
  (h₁:a*(u+v)≤c*v)(h₂:b*(u+v)≤d*v):
  (p*a+b)*(2*(u/2)+v)≤(2*((p*c+d-m)/2)+m)*v:=by
 calc
  _=p*(a*(u+v))+b*(u+v):=by ring
  _≤p*(c*v)+d*v:=add_le_add (mul_le_mul_of_nonneg_left h₁ hp) h₂
  _=_:=by ring
theorem Trial72.motion(q:Trial72 P z Z₀ F d Γ)(hy:planeY F=1):
  0≤graphArea Z₀ B₁ B₁ ∧
  2*graphArea Z₀ B₁ B₁≤ indexX Z₀ ∧
  graphArea Z₀ B₁ B₁*(2*depthM Z₀+depthN Z₀*planeX F) ≤
   (2*indexS Z₀+indexX Z₀)*(depthN Z₀*planeX F) ∧
  0<depthN Z₀∧depthN Z₀*planeX F≤depthM Z₀:=by
 have h:depthN Z₀=(d:ℚ):=by rw[depth_value q.law,hy,Nat.cast_one,mul_one]
 rw[h]
 have hn:0<(d:ℚ):=by exact_mod_cast q.law.pos
 refine⟨graph_nn q.parent.size (frame_good _ _) (frame_good _ _),
  graph_width q.parent.prime q.parent.size q.view,?_,hn,depth_total q.parent.size q.law⟩
 have hu:0< mixed Z₀ [B₁,S,T]:=by
  rw[q.law.total]
  exact mul_pos hn (by exact_mod_cast q.total)
 have h₁:=motion_S q.parent hu
 have h₂:=motion_T q.parent hu
 rw[←q.law.total]
 unfold indexS graphArea depthM
 exact motion_pair_total (m:=indexX Z₀) (Nat.cast_nonneg (α:=ℚ) p7000) h₁ h₂
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
section
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{Z₀ C:Ideal R}{F:R}{d:ℕ}{P:Phase}{z:Entry}{Γ:Finset K}
theorem Trial72.proper(q:Trial72 P z Z₀ F d Γ)(h:1≤planeY F∨2≤planeX F):
  ProperBill P z:=by
 have hm:=depth_width q.parent.size q.law
 have hn:=depth_height q.law
 have hg:=(graph_fee q.parent.size).trans q.size
 have hi:=graph_index q.parent.size
 by_cases hy:1≤planeY F
 · have hv:1≤depthN Z₀:=le_trans (by exact_mod_cast hy) hn
   obtain⟨M,hM⟩:=depth_nat q.parent.size
   obtain⟨N,hN⟩:=depth_nat' q.law
   exact q.bill (.high hv M N hM hN) (Link.high_pos Dual.slope _).le
    (high_direct hi hm hn (depth_order q.parent.size) hv hg.le)
 have hx:=h.resolve_left hy
 have hy':planeY F=0:=by omega
 have he:depthN Z₀=0:=by rw[depth_value q.law,hy',Nat.cast_zero,mul_zero]
 have hv:2≤depthM Z₀:=le_trans (by exact_mod_cast hx) hm
 rw[he] at hg hn
 exact q.bill (.scalar he hv) (Link.high_pos Dual.slope _).le (scalar_direct hi hm hn hv hg.le)
section
variable{x m n g D:ℚ}
open Plane Link
theorem low_shape{Q b w xBound A v:ℚ}
  (hi:Index b Q)(hw:0≤w)(hw':2*w≤Q)
  (hm:w*(2*m+n*x)≤(2*b+Q)*(n*x))(hn:0≤n)
  (hx:x≤xBound)(hX:xBound≤6)(hd:7≤D)(hA:10≤A)
  (hr:3*D/2≤A ∨
   (0≤v∧v*(2*m+n*xBound)≤D∧3*D/2+v*(3*n*xBound/2-m)≤A∧2*v*n*xBound≤183/1000*A)):
  (D-1)*(Q+w)+(1/8)*(b+x*Q)≤(A/a θ)*Link.jet θ b Q:=by
 have hnn:0≤A:=by linarith only[hA]
 have h₁:D*(Q+w)≤A*Q+183/1000*A*(b-Q/2):=by
  rcases hr with ht|⟨hv,hD,hu,hr⟩
  · linarith only[mul_le_mul_of_nonneg_left hw' (show 0≤D by linarith only[hd]),
     mul_le_mul_of_nonneg_right ht hi.pos,mul_nonneg hnn hi.base]
  have h₂:w*(2*m+n*xBound)≤(2*b+Q)*(n*xBound):=by
   linarith only[hm,mul_nonneg (show 0≤2*b+Q-w by linarith only[hi.cap,hi.pos,hw'])
    (mul_nonneg hn (sub_nonneg.mpr hx))]
  have h₃:=mul_le_mul_of_nonneg_left h₂ hv
  have h₄:=mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hw')
  linarith only[h₃,h₄,mul_le_mul_of_nonneg_right hu hi.pos,mul_le_mul_of_nonneg_right hr hi.base]
 have h₂:(1/8+183/1000*A)/c θ≤A/a θ:=by
  norm_num[θ,a,c];linarith only[hA]
 apply le_trans _ (hi.factor Dual.slope h₂ (le_refl _))
 linarith only[h₁,hw,hi.pos,mul_le_mul_of_nonneg_right (hx.trans hX) hi.pos]
theorem low_shape_4{Q b w:ℚ}
  (hi:Index b Q)(hw:0≤w)(hw':2*w≤Q)
  (hm:w*(2*m+n*x)≤(2*b+Q)*(n*x))(hn:0<n)(hm':0≤ m)
  (hx:x≤4)(hg:Plane.fee θ m n≤g):
  ∃D:ℚ,7≤D∧D≤lowDegree g∧2*m+max 0 (x-2)*n≤D ∧
   (D-1)*(Q+w)+(1/8)*(b+x*Q)≤((1304/1000*lowDegree g)/a θ)*Link.jet θ b Q:=by
 have h₀:10≤lowDegree g:=le_max_left _ _
 have h₁:val 610000000*g≤lowDegree g:=le_max_right _ _
 norm_num[Plane.fee,θ,val,Certificate.rat,unit] at hg h₁
 let D:ℚ:=max 7 (2*m+2*n)
 have hd:7≤D:=le_max_left _ _
 refine⟨D,hd,max_le (by linarith only[h₀]) (by linarith only[hg,h₁,hn,hm']),?_,?_⟩
 · have h₂:max 0 (x-2)≤(2:ℚ):=max_le (by norm_num) (by linarith only[hx])
   exact(add_le_add (le_refl _) (mul_le_mul_of_nonneg_right h₂ hn.le)).trans (le_max_right _ _)
 apply low_shape (v:=390/1000) hi hw hw' hm hn.le hx (by norm_num) hd (by linarith only[h₀])
 by_cases he:3*D/2≤1304/1000*lowDegree g
 · exact Or.inl he
 right
 have he':7≤2*m+2*n:=by
  by_contra! ha
  rw[show D=7 from max_eq_left ha.le] at he
  linarith only[he,h₀]
 rw[show D=2*m+2*n from max_eq_right he'] at he ⊢
 exact⟨by norm_num,by linarith only[he,hg,h₁,hn,hm'],
  by linarith only[he,hg,h₁,hn,hm'],by linarith only[he,hg,h₁,hn,hm']⟩
theorem low_shape_5{Q b w:ℚ}
  (hi:Index b Q)(hw:0≤w)(hw':2*w≤Q)
  (hm:w*(2*m+n*x)≤(2*b+Q)*(n*x))(hn:0<n)(hm':0≤ m)
  (hx:x≤5)(hg:Plane.fee θ m n≤g):
  ∃D:ℚ,7≤D∧D≤lowDegree g∧2*m+max 0 (x-2)*n≤D ∧
   (D-1)*(Q+w)+(1/8)*(b+x*Q)≤((1413/1000*lowDegree g)/a θ)*Link.jet θ b Q:=by
 have h₀:10≤lowDegree g:=le_max_left _ _
 have h₁:val 610000000*g≤lowDegree g:=le_max_right _ _
 norm_num[Plane.fee,θ,val,Certificate.rat,unit] at hg h₁
 let D:ℚ:=max 7 (2*m+3*n)
 have hd:7≤D:=le_max_left _ _
 refine⟨D,hd,max_le (by linarith only[h₀]) (by linarith only[hg,h₁,hn,hm']),?_,?_⟩
 · have h₂:max 0 (x-2)≤(3:ℚ):=max_le (by norm_num) (by linarith only[hx])
   exact(add_le_add (le_refl _) (mul_le_mul_of_nonneg_right h₂ hn.le)).trans (le_max_right _ _)
 apply low_shape (v:=171/1000) hi hw hw' hm hn.le hx (by norm_num) hd (by linarith only[h₀])
 by_cases he:3*D/2≤1413/1000*lowDegree g
 · exact Or.inl he
 right
 have he':7≤2*m+3*n:=by
  by_contra! ha
  rw[show D=7 from max_eq_left ha.le] at he
  linarith only[he,h₀]
 rw[show D=2*m+3*n from max_eq_right he'] at he ⊢
 exact⟨by norm_num,by linarith only[he,hg,h₁,hn,hm'],
  by linarith only[he,hg,h₁,hn,hm'],by linarith only[he,hg,h₁,hn,hm']⟩
end
theorem Trial72.cut_4(q:Trial72 P z Z₀ F d Γ)(hx:planeX F≤4)(hy:planeY F=1):
  reciprocal (P.L₀*lowDegree z.G)*z.N*Census.scale ≤
   inflate*Census.p*z.I*((1304/1000*lowDegree z.G)/Plane.a θ):=by
 obtain⟨hw,hw',hm,hn,hm'⟩:=q.motion hy
 have hv:=(mul_nonneg hn.le (Nat.cast_nonneg _)).trans hm'
 have hg:=(graph_fee q.parent.size).trans q.size
 obtain⟨D,hD,hd,hf,hr⟩:=low_shape_4 (graph_index q.parent.size) hw hw' hm hn hv
  (by exact_mod_cast hx) hg.le
 have hp:=(lowDegree_pos z.G).le
 exact q.bill_low hy (.cut (by omega) hy.le hD hd hf) (div_nonneg (by positivity) Dual.slope.ap.le) hr
theorem Trial72.cut_5(q:Trial72 P z Z₀ F d Γ)(hx:planeX F≤5)(hy:planeY F=1):
  reciprocal (P.L₀*lowDegree z.G)*z.N*Census.scale ≤
   inflate*Census.p*z.I*((1413/1000*lowDegree z.G)/Plane.a θ):=by
 obtain⟨hw,hw',hm,hn,hm'⟩:=q.motion hy
 have hv:=(mul_nonneg hn.le (Nat.cast_nonneg _)).trans hm'
 have hg:=(graph_fee q.parent.size).trans q.size
 obtain⟨D,hD,hd,hf,hr⟩:=low_shape_5 (graph_index q.parent.size) hw hw' hm hn hv
  (by exact_mod_cast hx) hg.le
 have hp:=(lowDegree_pos z.G).le
 exact q.bill_low hy (.cut (by omega) hy.le hD hd hf) (div_nonneg (by positivity) Dual.slope.ap.le) hr
theorem Trial72.low(q:Trial72 P z Z₀ F d Γ)(hx:planeX F≤6)(hy:planeY F≤1):
  LowBill P z:=by
 have hD:10≤lowDegree z.G:=le_max_left _ _
 have hp:0≤lowDegree z.G:=le_trans (by norm_num) hD
 exact q.bill (.low hx hy) (div_nonneg (by positivity) Dual.slope.ap.le)
  (low_direct (graph_index q.parent.size) (by exact_mod_cast hx) (by exact_mod_cast hy) hD)
end
section
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
section
variable{C Z₀ J:Ideal R}{P:Phase}{s:K}
variable{G:Decoders}{Γ t:Finset K}{h:ℕ}{m n:ℚ}
local notation "v" => MvPolynomial.X
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem nep8{h₀:ℕ}(hb:SpanBudget C m n)(h:Parent Z₀ false)(hf:PairFull Z₀)
  (hl:Z₀≤C)(hi:¬ PairFull C)(hz:On G s C Γ)(hr:Clear C G s Γ)
  (pk:naf3 G s t h₀)(ht:Tuning72 P h₀)(hΓ:Γ⊆t)(hm:m≤20000):
  (Γ.card:ℚ)≤na0L m*mixed C [B₂,S]:=by
 have hs:=positive2 hb.size.le (frame_good 2 2) S_good
 have hm₀:=(hb.lower.trans hb.value).trans hb.order
 rcases Γ.eq_empty_or_nonempty with he|he
 · rw[he,Finset.card_empty,Nat.cast_zero,na0L];positivity
 obtain⟨f,hn,he',hw⟩:=static_width hb h hf hl hi hz hr he
 have h₁:=hw.trans hb.jet
 have h₂:2*(planeX (fromPair f):ℚ)≤ mixed C [B₂,S]:=
  (mul_le_mul_of_nonneg_left hw (by norm_num:(0:ℚ)≤2)).trans
   (jet_index (proper1 S_good) hb.size.le)
 have hd:planeX (fromPair f)<p7000:=by
  exact_mod_cast ((h₁.trans hm).trans_lt (show(20000:ℚ)<p7000 by norm_num[p7000]))
 apply(nbe5 pk ⟨ht.low,ht.high⟩ hΓ hn (pair_excludes f 2 le_rfl)
  ⟨pair_excludes f 3 Dp,pair_excludes f 4 Dp⟩ hd
  (fun z h'=>hz z h' _ he')).trans
 unfold na0L
 linarith only[mul_le_mul h₁ h₂ (by positivity) hm₀,sq_nonneg (planeX (fromPair f):ℚ)]
end
section
variable{C Z₀ J:Ideal R}{P:Phase}{s:K}{F:R}
variable{G:Decoders}{Γ t:Finset K}{h d:ℕ}{k u l g η:ℚ}
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem nna6(q:PlaneLaw Z₀ F d)(hp:Parent Z₀ false)(hv:dim (planeIdeal Z₀)=3)
  (hx:1≤planeX F)(ha:planeA F<p7000)(hb:1≤planeB F)
  (hg:degreeG Z₀=g)(h₁:g≤3400)(hj:degreeJ Z₀≤300000)
  (h₂:(planeX F:ℚ)*degreeJ Z₀≤570000000)(hp':ParentProbe Z₀ F)
  (pk:naf3 G s t h)(ht:Tuning72 P h)(hc:2*max (59883+(P.L₀:ℚ)) ((513+P.L₀)/θ)≤P.L₂)(hΓ:Γ⊆t)
  (hz:On G s Z₀ Γ)(hr:Clear Z₀ G s Γ)
  (hf:Fare72 P (depthM Z₀) (depthN Z₀) g (planeX F) (planeY F) k u l):
  reciprocal k*Γ.card ≤
   row (planeX F) (planeY F) (planeHeight F) k u l (na0L (depthM Z₀)) (graphArea Z₀):=by
 obtain⟨L,hL⟩:=proper_cut hp.prime (graph_proper hp.seeds) (show dim Z₀=2+1 from hp.size)
 have hfee:=((graph_fee hp.size).trans hg).le
 have hd:=depth_order hp.size
 have h₀:=(Nat.cast_nonneg _).trans (depth_height q)
 have hpos:=hf.prices hd (h₀.trans ((Dual.slope.le_fee hd).trans hfee))
 have hpos':=(reciprocal_eighth k).trans hpos.2.2
 have hpos'':=(reciprocal_nn k).trans hpos'
 have hw:0≤na0L (depthM Z₀):=mul_nonneg (by norm_num) (h₀.trans hd)
 have hm:=(depth_global q hp.size (hg.le.trans h₁)).trans (show(3400:ℚ)/θ≤20000 by norm_num[θ])
 have hx':(1:ℚ)≤planeX F:=by exact_mod_cast hx
 have ha':0≤planeHeight F:=by unfold planeHeight;positivity
 apply graph_charge hL hp.prime hp.size hp.seeds hz hx' (Nat.cast_nonneg _) ha'
  hpos.2.1 hpos'' hw
 intro C hC Γ' hsub h'
 obtain⟨hc',hl,he,hs⟩:=hL.has C hC
 have hvac:=row_vacant (k:=k) (y:=planeY F) hs.le hx' (Nat.cast_nonneg _) ha'
  hpos.2.1 hpos'' hw
 by_cases hs':Nonconstant C 3
 · have hb':=graph_span hL hp.prime hp.size hp.seeds hC hs'
    (le_refl _) (show mixed Z₀ [B₂,S,T]≤2*depthM Z₀ by unfold depthM;linarith) hd
   have hr':=hr.weaken hl hsub
   by_cases hi:PairFull C
   · have hu:=regular_choice q hp hv hj h₂ hc' hs hs' hl hi he hp'
     obtain⟨H,Q,b,hX,hY,hA⟩:=law_choice q hp hl hb' (hg.le.trans h₁) ha hi hu
     exact b.nc4Q h' pk ht (hsub.trans hΓ) hr' hc hfee hX hY hf hA hw
   have hu:=nep8 hb' hp (moving_full q hb) hl hi h' hr' pk ht (hsub.trans hΓ) hm
   exact((mul_le_mul_of_nonneg_left hu (reciprocal_nn k)).trans
    (le_add_of_nonneg_left (mul_nonneg hpos'' (positive2 hs.le (frame_good ..) (frame_good ..))))).trans hvac
 have hu:=graph_vertical hp (moving_full q hb) hc' hs hl he hs' h'
 exact((mul_le_mul hpos' hu (Nat.cast_nonneg _) hpos'').trans
  (le_add_of_nonneg_right (mul_nonneg (reciprocal_nn k)
   (mul_nonneg hw (positive2 hs.le (frame_good ..) S_good))))).trans hvac
end
section
open scoped Classical
variable{Z₀ J J':Ideal R}{f:JetRing}{a b:ℕ}
variable{G:Decoders}{s x y:K}{Γ t:Finset K}{h:ℕ}{P:Phase}
local notation "std" => standard (Fin 3) Ω
local notation "v" => MvPolynomial.X
theorem nw71(pk:naf3 G s t h)(ht:Tuning72 P h)(hΓ:Γ⊆t)
  (Z₀:Ideal R)(W:Ideal JetRing):(ridgeOn Z₀ G s Γ W).card≤1:=by
 obtain⟨r,B,V,F,a,hp,_⟩:=pk.input ht.low ht.high
 apply Finset.card_le_one.mpr
 intro x hx y hy
 obtain⟨hx₀,J,q,hx₁,hx₂⟩:=Finset.mem_filter.mp hx
 obtain⟨hy₀,J',_,hy₁,hy₂⟩:=Finset.mem_filter.mp hy
 have hh:=q.common hx₁ hy₁ (hx₂.trans hy₂.symm)
 exact Quartz72.Curve.decoder_inj hp Quartz72.Curve.value (hΓ hx₀) (hΓ hy₀)
  ((algebraMap BaseField Ω).injective hh)
theorem nd8P(hp:Parent Z₀ false)(hf:JetLaw Z₀ f b a)
  (hw:0<degreeOf 2 f)(hd:f.totalDegree<p7000)
  (pk:naf3 G s t h)(ht:Tuning72 P h)(hΓ:Γ⊆t):
  ((ridgeSamples Z₀ G s Γ).card:ℚ)≤(f.totalDegree:ℚ)^2:=by
 obtain⟨hn,hm⟩:=static_partial hf hw hd
 have hd₀:dim (jetIdeal Z₀)=1+1:=hp.jets
 obtain⟨L,hL⟩:=proper_cut (hp.prime.comap fromJet) hn hd₀
 apply le_trans _ (static_lines hp hf hL hm)
 rw[←one_mul ((ridgeSamples Z₀ G s Γ).card:ℚ)]
 apply list_count (f:=ridgeOn Z₀ G s Γ) _ zero_le_one
 · intro W hW
   obtain⟨hw,_,_,hd'⟩:=hL.has W hW
   rw[one_mul]
   exact le_trans (by exact_mod_cast nw71 pk ht hΓ Z₀ W) (jet_line_pos hw hd')
 intro z hz
 obtain⟨hz',J,q,hj⟩:=Finset.mem_filter.mp hz
 have hi:=(fixed_dimension q.prime q.graph q.seed).trans q.dim_one
 exact⟨jetIdeal J,hL.full _ (q.prime.comap fromJet) (fun _ h=>q.parent h)
  (q.cut hf) hi,Finset.mem_filter.mpr ⟨hz',J,q,hj,rfl⟩⟩
theorem nhX8(hp:Parent Z₀ false)(hf:JetLaw Z₀ f b a)
  (hw:0<degreeOf 2 f)(hi:0<degreeI Z₀)(hu:degreeI Z₀≤19000)
  (pk:naf3 G s t h)(ht:Tuning72 P h)(hΓ:Γ⊆t):
  ∃Γ'⊆Γ,Clear Z₀ G s Γ' ∧
   (Γ.card:ℚ)≤(Γ':Finset K).card+(degreeI Z₀/Link.c θ)^2:=by
 have hj:=jet_size hf hi
 have hd:f.totalDegree<p7000:=by
  have he:=hj.trans (div_le_div_of_nonneg_right hu (Link.c_pos Dual.slope).le)
  exact_mod_cast he.trans_lt (show(19000:ℚ)/Link.c θ<p7000 by norm_num[Link.c,θ,p7000])
 have hh:=(nd8P hp hf hw hd pk ht hΓ).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 2)
 refine⟨_,Finset.sdiff_subset,clear_rest Z₀ G s Γ,?_⟩
 have ha:ridgeSamples Z₀ G s Γ⊆Γ:=Finset.filter_subset _ _
 have he:=congrArg (Nat.cast (R:=ℚ)) (Finset.card_sdiff_add_card_eq_card ha)
 rw[Nat.cast_add] at he
 exact he.symm.le.trans (add_le_add (le_refl _) hh)
end
end
end
end Iris71.Geo.Flow
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
set_option backward.isDefEq.respectTransparency false
open Iris71.Dual Iris71.Geo Iris71.Census Iris71.Link Iris71.Plane
open Koala73.Geometry
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
set_option maxHeartbeats 3300000
set_option maxRecDepth 22000
def na6h(r:Entry):Entry:=
 {r with H:=r.G/2+Lines.B*(r.H-r.G/2)/B,J:=r.G/2+Lines.A*(r.J-r.G/2)/Dual.A}
theorem left72(r:Entry):(na6h r).I=4*Lines.B*(r.H-r.G/2):=by
 norm_num[Entry.I,na6h,Lines.B,B]
<;>ring
theorem ncV3(r:Entry):(na6h r).R=4*Lines.A*(r.J-r.G/2):=by
 norm_num[Entry.R,na6h,Lines.A,Dual.A]
<;>ring
structure Numbers72(p:Tariff):Prop where
 balance:2*max (59883+(p.phase.L₀:ℚ)) ((513+p.phase.L₀)/θ)≤p.phase.L₂
 low:p.tax.low=6823
 high:p.tax.high=37301
 limit:p.phase.L₂≤276686
 tier:(p.phase.L₀≤11641∧p.tax.g₁=215494)∨p.tax.g₁=218356
 second:p.tax.g₂=4368
 third:p.tax.g₃=358
 linear:p.tax.d₁=560653
 quiet:(p.phase.L₀≤11641∧p.tax.d₂=149729)∨p.tax.d₂=150241
 weight:(p.phase.L:ℚ)≤p.phase.L₂*Plane.a θ
variable{r:Entry}{p:Tariff}{x:ℚ}
theorem Numbers72.high_bound(b:Numbers72 p)(hn:0≤r.N)(hg:0≤r.G)(hf:r.G/2≤r.H)
  (hh:ProperBill p.phase (na6h r))(hx:r.G≤x):
  r.G/2+p.tax.highRate x*r.N≤r.H:=by
 have h₀:=reciprocal_anti (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg p.tax.L₂))
 unfold ProperBill at hh
 rw[left72] at hh
 have hi:=mul_nonneg (show 0≤4*Lines.B by norm_num[Lines.B]) (sub_nonneg.mpr hf)
 have h₁:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hn)
  scale_pos.le).trans hh
 have h₂:=(high_pos Dual.slope _).trans_le (high_cost hg hx)
 have h₃:=h₁.trans (mul_le_mul_of_nonneg_left (high_cost hg hx)
  (mul_nonneg (mul_nonneg inflate_pos.le p_pos.le) hi))
 have h₄:37301*inflate*Census.p*(4*Lines.B)≤ scale:=by norm_num[inflate,Census.p,Lines.B,scale]
 rw[add_comm,←le_sub_iff_add_le,Tax.highRate,b.high,Nat.cast_ofNat,div_mul_eq_mul_div]
 apply(div_le_iff₀ h₂).mpr
 apply le_of_mul_le_mul_right _ scale_pos
 linarith only[h₃,mul_le_mul_of_nonneg_right h₄ (mul_nonneg (sub_nonneg.mpr hf) h₂.le)]
theorem Numbers72.low_bound_4(b:Numbers72 p)(hn:0≤r.N)(hf:r.G/2≤r.H)
  (hh:reciprocal (p.phase.L₀*lowDegree r.G)*r.N*Census.scale ≤
   inflate*Census.p*(na6h r).I*((1304/1000*lowDegree r.G)/a θ)) (hx:r.G≤x):
  r.G/2+p.tax.lowRate 11 x*r.N≤r.H:=by
 have hd:lowDegree r.G≤lowDegree x:=
  max_le_max le_rfl (mul_le_mul_of_nonneg_left hx (val_nn _))
 have h₀:=reciprocal_anti (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg p.tax.L₀))
 rw[left72] at hh
 have hi:=mul_nonneg (show 0≤4*Lines.B by norm_num[Lines.B]) (sub_nonneg.mpr hf)
 have h₁:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hn)
  scale_pos.le).trans hh
 have hd':(1304/1000*lowDegree r.G)/a θ≤(1304/1000*lowDegree x)/a θ:=by
  apply div_le_div_of_nonneg_right _ Dual.slope.ap.le
  linarith only[hd]
 have h₂:=h₁.trans (mul_le_mul_of_nonneg_left hd'
  (mul_nonneg (mul_nonneg inflate_pos.le p_pos.le) hi))
 have h₃:7848*inflate*Census.p*(4*Lines.B)*(1304/1000)≤ scale*a θ:=by
  norm_num[inflate,Census.p,Lines.B,a,θ,scale]
 have htax:p.tax.lowAt 11=7848:=by rw[Tax.lowAt,b.low];decide
 rw[add_comm,←le_sub_iff_add_le,Tax.lowRate,htax,Nat.cast_ofNat,div_mul_eq_mul_div]
 apply(div_le_iff₀ (lowDegree_pos _)).mpr
 apply le_of_mul_le_mul_right _ (mul_pos scale_pos Dual.slope.ap)
 rw[←mul_div_assoc] at h₂
 have h₄:=(le_div_iff₀ Dual.slope.ap).mp h₂
 linarith only[h₄,mul_le_mul_of_nonneg_right h₃
  (mul_nonneg (sub_nonneg.mpr hf) (lowDegree_pos x).le)]
theorem Numbers72.low_bound_5(b:Numbers72 p)(hn:0≤r.N)(hf:r.G/2≤r.H)
  (hh:reciprocal (p.phase.L₀*lowDegree r.G)*r.N*Census.scale ≤
   inflate*Census.p*(na6h r).I*((1413/1000*lowDegree r.G)/a θ)) (hx:r.G≤x):
  r.G/2+p.tax.lowRate 10 x*r.N≤r.H:=by
 have hd:lowDegree r.G≤lowDegree x:=
  max_le_max le_rfl (mul_le_mul_of_nonneg_left hx (val_nn _))
 have h₀:=reciprocal_anti (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg p.tax.L₀))
 rw[left72] at hh
 have hi:=mul_nonneg (show 0≤4*Lines.B by norm_num[Lines.B]) (sub_nonneg.mpr hf)
 have h₁:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hn)
  scale_pos.le).trans hh
 have hd':(1413/1000*lowDegree r.G)/a θ≤(1413/1000*lowDegree x)/a θ:=by
  apply div_le_div_of_nonneg_right _ Dual.slope.ap.le
  linarith only[hd]
 have h₂:=h₁.trans (mul_le_mul_of_nonneg_left hd'
  (mul_nonneg (mul_nonneg inflate_pos.le p_pos.le) hi))
 have h₃:7242*inflate*Census.p*(4*Lines.B)*(1413/1000)≤ scale*a θ:=by
  norm_num[inflate,Census.p,Lines.B,a,θ,scale]
 have htax:p.tax.lowAt 10=7242:=by rw[Tax.lowAt,b.low];decide
 rw[add_comm,←le_sub_iff_add_le,Tax.lowRate,htax,Nat.cast_ofNat,div_mul_eq_mul_div]
 apply(div_le_iff₀ (lowDegree_pos _)).mpr
 apply le_of_mul_le_mul_right _ (mul_pos scale_pos Dual.slope.ap)
 rw[←mul_div_assoc] at h₂
 have h₄:=(le_div_iff₀ Dual.slope.ap).mp h₂
 linarith only[h₄,mul_le_mul_of_nonneg_right h₃
  (mul_nonneg (sub_nonneg.mpr hf) (lowDegree_pos x).le)]
end Iris71.Certificate.Corridor.Auction
end
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 9600000
set_option maxRecDepth 43000
theorem nextNumber{k:ℕ}{l:List Bin}{i:Bin}
  (h:Numbers72 (venue k i).sheet.law)
  (next:∀j∈l,Numbers72 (venue k j).sheet.law):
  ∀j∈i::l,Numbers72 (venue k j).sheet.law:=by
 intro j hj
 rcases List.mem_cons.mp hj with rfl|u
 · exact h
 exact next j u
theorem costPair0:2*max (59883+((11146:ℕ):ℚ)) ((513+((11146:ℕ):ℚ))/θ)≤((267738:ℕ):ℚ):=by norm_num[θ]
theorem weightPair0:((51301:ℕ):ℚ)≤((267738:ℕ):ℚ)*Plane.a θ:=by norm_num[Plane.a,θ]
theorem costPair1:2*max (59883+((11641:ℕ):ℚ)) ((513+((11641:ℕ):ℚ))/θ)≤((268674:ℕ):ℚ):=by norm_num[θ]
theorem weightPair1:((51769:ℕ):ℚ)≤((268674:ℕ):ℚ)*Plane.a θ:=by norm_num[Plane.a,θ]
theorem costPair2:2*max (59883+((15470:ℕ):ℚ)) ((513+((15470:ℕ):ℚ))/θ)≤((276686:ℕ):ℚ):=by norm_num[θ]
theorem weightPair2:((55775:ℕ):ℚ)≤((276686:ℕ):ℚ)*Plane.a θ:=by norm_num[Plane.a,θ]
theorem numbersBand0:∀i∈Settlement.lane 0,Numbers72 (venue 0 i).sheet.law:=
 fun _ h=>by simp[Settlement.lane] at h
theorem numbersBand1:∀i∈Settlement.lane 1,Numbers72 (venue 1 i).sheet.law:=
 nextNumber (i:=b1_0) (show Numbers72 na6k.sheet.law from ⟨costPair0,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair0⟩) <|
 nextNumber (i:=b1_1) (show Numbers72 na7B.sheet.law from ⟨costPair0,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair0⟩) <|
 nextNumber (i:=b1_2) (show Numbers72 na7c.sheet.law from ⟨costPair0,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair0⟩) <|
 nextNumber (i:=b1_3) (show Numbers72 na7k.sheet.law from ⟨costPair0,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair0⟩) <|
 nextNumber (i:=b1_4) (show Numbers72 na7t.sheet.law from ⟨costPair0,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair0⟩) <|
 nextNumber (i:=b1_5) (show Numbers72 na7C.sheet.law from ⟨costPair0,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair0⟩) <|
 nextNumber (i:=b1_6) (show Numbers72 na7d.sheet.law from ⟨costPair0,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair0⟩) <|
 nextNumber (i:=b1_7) (show Numbers72 na7l.sheet.law from ⟨costPair0,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair0⟩) <|
 nextNumber (i:=b1_8) (show Numbers72 na7u.sheet.law from ⟨costPair0,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair0⟩) <|
 nextNumber (i:=b1_9) (show Numbers72 na7D.sheet.law from ⟨costPair0,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair0⟩) <|
 nextNumber (i:=b1_10) (show Numbers72 na7e.sheet.law from ⟨costPair0,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair0⟩) <|
 nextNumber (i:=b1_11) (show Numbers72 na7m.sheet.law from ⟨costPair0,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair0⟩) <|
 nextNumber (i:=b1_12) (show Numbers72 na7v.sheet.law from ⟨costPair0,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair0⟩) <|
 (by simp)
theorem numbersBand2:∀i∈Settlement.lane 2,Numbers72 (venue 2 i).sheet.law:=
 nextNumber (i:=b2_0) (show Numbers72 na6m.sheet.law from ⟨costPair0,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair0⟩) <|
 nextNumber (i:=b2_1) (show Numbers72 panel19.sheet.law from ⟨costPair0,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair0⟩) <|
 nextNumber (i:=b2_2) (show Numbers72 na7n.sheet.law from ⟨costPair0,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair0⟩) <|
 nextNumber (i:=b2_3) (show Numbers72 na7w.sheet.law from ⟨costPair0,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair0⟩) <|
 nextNumber (i:=b2_4) (show Numbers72 na7E.sheet.law from ⟨costPair0,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair0⟩) <|
 nextNumber (i:=b2_5) (show Numbers72 na7f.sheet.law from ⟨costPair0,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair0⟩) <|
 nextNumber (i:=b2_6) (show Numbers72 na7o.sheet.law from ⟨costPair0,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair0⟩) <|
 nextNumber (i:=b2_7) (show Numbers72 na7x.sheet.law from ⟨costPair0,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair0⟩) <|
 nextNumber (i:=b2_8) (show Numbers72 na7F.sheet.law from ⟨costPair0,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair0⟩) <|
 nextNumber (i:=b2_9) (show Numbers72 na7g.sheet.law from ⟨costPair0,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair0⟩) <|
 nextNumber (i:=b2_10) (show Numbers72 na7p.sheet.law from ⟨costPair0,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair0⟩) <|
 (by simp)
theorem numbersBand3:∀i∈Settlement.lane 3,Numbers72 (venue 3 i).sheet.law:=
 nextNumber (i:=b3_0) (show Numbers72 na6l.sheet.law from ⟨costPair1,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair1⟩) <|
 nextNumber (i:=b3_1) (show Numbers72 na7G.sheet.law from ⟨costPair1,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair1⟩) <|
 nextNumber (i:=b3_2) (show Numbers72 na7h.sheet.law from ⟨costPair1,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair1⟩) <|
 nextNumber (i:=b3_3) (show Numbers72 na7q.sheet.law from ⟨costPair1,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair1⟩) <|
 nextNumber (i:=b3_4) (show Numbers72 na7y.sheet.law from ⟨costPair1,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair1⟩) <|
 nextNumber (i:=b3_5) (show Numbers72 na69.sheet.law from ⟨costPair1,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair1⟩) <|
 nextNumber (i:=b3_6) (show Numbers72 na7i.sheet.law from ⟨costPair1,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair1⟩) <|
 nextNumber (i:=b3_7) (show Numbers72 na7r.sheet.law from ⟨costPair1,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair1⟩) <|
 nextNumber (i:=b3_8) (show Numbers72 na7z.sheet.law from ⟨costPair1,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair1⟩) <|
 nextNumber (i:=b3_9) (show Numbers72 na7a.sheet.law from ⟨costPair1,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair1⟩) <|
 nextNumber (i:=b3_10) (show Numbers72 na7j.sheet.law from ⟨costPair1,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair1⟩) <|
 nextNumber (i:=b3_11) (show Numbers72 na7s.sheet.law from ⟨costPair1,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair1⟩) <|
 nextNumber (i:=b3_12) (show Numbers72 na7A.sheet.law from ⟨costPair1,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair1⟩) <|
 (by simp)
theorem numbersBand4:∀i∈Settlement.lane 4,Numbers72 (venue 4 i).sheet.law:=
 nextNumber (i:=b4_0) (show Numbers72 na7b.sheet.law from ⟨costPair2,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,weightPair2⟩) <|
 (by simp[Iris71.Certificate.Corridor.lane4])
theorem numbersAt{k:ℕ}(hk:k≤4){i:Bin}(hi:i∈Settlement.lane k):
  Numbers72 (venue k i).sheet.law:=by
 interval_cases k
 · exact numbersBand0 i hi
 · exact numbersBand1 i hi
 · exact numbersBand2 i hi
 · exact numbersBand3 i hi
 · exact numbersBand4 i hi
end Iris71.Certificate.Corridor.Auction
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
/- IrisDrowsyClear -/
section
open scoped Classical
variable{Z₀ J J':Ideal R}{f:JetRing}{a b:ℕ}
variable{G:Decoders}{s x y:K}{Γ t:Finset K}{h:ℕ}{P:Phase}
variable{d:ℕ}{F:R}
theorem drowsy_full(q:PlaneLaw Z₀ F d)(hb:1≤planeA F):PairFull Z₀:=by
 apply bot_unique
 intro f hf
 rw[Ideal.mem_bot]
 by_contra hn
 have h₁:=(q.test (fromPair f) (pair_excludes f 2 le_rfl)).mp hf
 have h₂:=var_dvd 3 h₁ ((map_ne_zero_iff _ (rename_injective _ pair_inj)).mpr hn)
 rw[pair_excludes f 3 Dp] at h₂
 exact(not_le_of_gt hb) h₂
theorem jet_size_second(hf:JetLaw Z₀ f b a)(hi:0<degreeJ Z₀):
  (f.totalDegree:ℚ)≤degreeJ Z₀/Link.c θ:=by
 have hp:0<a:=by
  by_contra! hb
  rw[hf.degreeJ_eq,Nat.eq_zero_of_le_zero hb,Nat.cast_zero,zero_mul] at hi
  exact lt_irrefl _ hi
 apply(le_div_iff₀ (Link.c_pos Dual.slope)).mpr
 rw[mul_comm,hf.degreeJ_eq]
 exact(static_width_bound f).trans (le_mul_of_one_le_left (area_pos ..) (by exact_mod_cast hp))
theorem last_second(hf:JetLaw Z₀ f b a)(q:PlaneLaw Z₀ F d)(hb:1≤planeA F):
  0<degreeOf 2 f:=by
 by_contra! h₀
 have hw:degreeOf 2 (fromJet f)=0:=by
  change degreeOf (xSlot slots 2) (rename (xSlot slots) f)=0
  rw[degreeOf_rename_of_injective jet_inj]
  exact Nat.eq_zero_of_le_zero h₀
 have hh:=var_dvd 3 ((q.test _ hw).mp hf.mem) hf.prime.ne_zero
 rw[(fixed_jet f).1] at hh
 exact(not_le_of_gt hb) hh
theorem clear_second(hp:Parent Z₀ false)(hf:JetLaw Z₀ f b a)
  (hw:0<degreeOf 2 f)(hi:0<degreeJ Z₀)(hu:degreeJ Z₀≤247000)
  (pk:naf3 G s t h)(ht:Tuning72 P h)(hΓ:Γ⊆t):
  ∃Γ'⊆Γ,Clear Z₀ G s Γ' ∧
   (Γ.card:ℚ)≤(Γ':Finset K).card+(degreeJ Z₀/Link.c θ)^2:=by
 have hj:=jet_size_second hf hi
 have hd:f.totalDegree<p7000:=by
  have he:=hj.trans (div_le_div_of_nonneg_right hu (Link.c_pos Dual.slope).le)
  exact_mod_cast he.trans_lt (show(247000:ℚ)/Link.c θ<p7000 by norm_num[Link.c,θ,p7000])
 have hh:=(nd8P hp hf hw hd pk ht hΓ).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 2)
 refine⟨_,Finset.sdiff_subset,clear_rest Z₀ G s Γ,?_⟩
 have ha:ridgeSamples Z₀ G s Γ⊆Γ:=Finset.filter_subset _ _
 have he:=congrArg (Nat.cast (R:=ℚ)) (Finset.card_sdiff_add_card_eq_card ha)
 rw[Nat.cast_add] at he
 exact he.symm.le.trans (add_le_add (le_refl _) hh)
end
/- IrisDrowsyFare -/
section
variable{C Z₀ J:Ideal R}{P:Phase}{s:K}{F:R}
variable{G:Decoders}{Γ t:Finset K}{h d:ℕ}{k u l g η:ℚ}
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem drowsy_paid(q:PlaneLaw Z₀ F d)(hp:Parent Z₀ false)(hv:dim (planeIdeal Z₀)=3)
  (hx:1≤planeX F)(ha:planeA F<p7000)(hb:1≤planeA F)
  (hg:degreeG Z₀=g)(h₁:g≤3400)(hj:degreeJ Z₀≤300000)
  (h₂:(planeX F:ℚ)*degreeJ Z₀≤570000000)(hp':ParentProbe Z₀ F)
  (pk:naf3 G s t h)(ht:Tuning72 P h)(hc:2*max (59883+(P.L₀:ℚ)) ((513+P.L₀)/θ)≤P.L₂)(hΓ:Γ⊆t)
  (hz:On G s Z₀ Γ)(hr:Clear Z₀ G s Γ)
  (hf:Fare72 P (depthM Z₀) (depthN Z₀) g (planeX F) (planeY F) k u l):
  reciprocal k*Γ.card ≤
   row (planeX F) (planeY F) (planeHeight F) k u l (na0L (depthM Z₀)) (graphArea Z₀):=by
 obtain⟨L,hL⟩:=proper_cut hp.prime (graph_proper hp.seeds) (show dim Z₀=2+1 from hp.size)
 have hfee:=((graph_fee hp.size).trans hg).le
 have hd:=depth_order hp.size
 have h₀:=(Nat.cast_nonneg _).trans (depth_height q)
 have hpos:=hf.prices hd (h₀.trans ((Dual.slope.le_fee hd).trans hfee))
 have hpos':=(reciprocal_eighth k).trans hpos.2.2
 have hpos'':=(reciprocal_nn k).trans hpos'
 have hw:0≤na0L (depthM Z₀):=mul_nonneg (by norm_num) (h₀.trans hd)
 have hm:=(depth_global q hp.size (hg.le.trans h₁)).trans (show(3400:ℚ)/θ≤20000 by norm_num[θ])
 have hx':(1:ℚ)≤planeX F:=by exact_mod_cast hx
 have ha':0≤planeHeight F:=by unfold planeHeight;positivity
 apply graph_charge hL hp.prime hp.size hp.seeds hz hx' (Nat.cast_nonneg _) ha'
  hpos.2.1 hpos'' hw
 intro C hC Γ' hsub h'
 obtain⟨hc',hl,he,hs⟩:=hL.has C hC
 have hvac:=row_vacant (k:=k) (y:=planeY F) hs.le hx' (Nat.cast_nonneg _) ha'
  hpos.2.1 hpos'' hw
 by_cases hs':Nonconstant C 3
 · have hb':=graph_span hL hp.prime hp.size hp.seeds hC hs'
    (le_refl _) (show mixed Z₀ [B₂,S,T]≤2*depthM Z₀ by unfold depthM;linarith) hd
   have hr':=hr.weaken hl hsub
   by_cases hi:PairFull C
   · have hu:=regular_choice q hp hv hj h₂ hc' hs hs' hl hi he hp'
     obtain⟨H,Q,b,hX,hY,hA⟩:=law_choice q hp hl hb' (hg.le.trans h₁) ha hi hu
     exact b.nc4Q h' pk ht (hsub.trans hΓ) hr' hc hfee hX hY hf hA hw
   have hu:=nep8 hb' hp (drowsy_full q hb) hl hi h' hr' pk ht (hsub.trans hΓ) hm
   exact((mul_le_mul_of_nonneg_left hu (reciprocal_nn k)).trans
    (le_add_of_nonneg_left (mul_nonneg hpos'' (positive2 hs.le (frame_good ..) (frame_good ..))))).trans hvac
 have hu:=graph_vertical hp (drowsy_full q hb) hc' hs hl he hs' h'
 exact((mul_le_mul hpos' hu (Nat.cast_nonneg _) hpos'').trans
  (le_add_of_nonneg_right (mul_nonneg (reciprocal_nn k)
   (mul_nonneg hw (positive2 hs.le (frame_good ..) S_good))))).trans hvac
end
end Iris71.Geo.Flow
/- IrisDrowsyTrial -/
section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{Z₀ J:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F Q N D₀:R}{d:ℕ}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→ Sheet}{cv:κ→ Curve}
variable{family:Family}{top ρ:ℕ}
namespace Flow
variable{P:Phase}{k u l v:ℚ}
structure DrowsyTrial(P:Phase) (z:Entry) (Z₀:Ideal R) (F:R) (d:ℕ) (Γ:Finset K):Prop where
 parent:Parent Z₀ false
 view:dim (planeIdeal Z₀)=3
 law:PlaneLaw Z₀ F d
 total:1≤planeX F
 inactive:planeB F=0
 size:degreeG Z₀=z.G
 left:degreeI Z₀=0
 right:degreeJ Z₀=z.R
 cap:z.R≤300000
 usable:z.N=0∨z.N*Census.scale+na0K z.G≤Γ.card
 paid:∀k u l:ℚ,Fare72 P (depthM Z₀) (depthN Z₀) z.G (planeX F) (planeY F) k u l →
  reciprocal k*Γ.card ≤
   row (planeX F) (planeY F) (planeHeight F) k u l (na0L (depthM Z₀)) (graphArea Z₀)
theorem DrowsyTrial.factor(q:DrowsyTrial P z Z₀ F d Γ):
  Link.jet θ (indexS Z₀) (indexX Z₀)≤z.R:=by
 have hh:=graph_price q.parent.size
 rwa[q.left,q.right,mul_zero,zero_add] at hh
theorem DrowsyTrial.loss(q:DrowsyTrial P z Z₀ F d Γ):
  extra (planeX F) (planeY F) (depthM Z₀) (depthN Z₀)
   (na0L (depthM Z₀))≤na0K z.G:=by
 have hx:=depth_width q.parent.size q.law
 have hy:=depth_height q.law
 have ho:=depth_order q.parent.size
 have hm:=(show(1:ℚ)≤planeX F by exact_mod_cast q.total).trans hx
 have hm':=le_trans (by norm_num:(0:ℚ)≤1) hm
 apply(extra_bound ho hx (hy.trans ho) ((Nat.cast_nonneg _).trans hy)).trans
 have hh:=pow_le_pow_left₀ hm' (depth_global q.law q.parent.size q.size.le) 2
 unfold na0L na0K
 linarith only[hh,mul_le_mul_of_nonneg_left hm hm',hm']
theorem DrowsyTrial.bill(q:DrowsyTrial P z Z₀ F d Γ)
  (hf:Fare72 P (depthM Z₀) (depthN Z₀) z.G (planeX F) (planeY F) k u l)(hv:0≤v)
  (hr:u*((planeY F+1/2:ℚ)*indexX Z₀)+l*(indexS Z₀+planeX F*indexX Z₀) ≤
   v*Link.jet θ (indexS Z₀) (indexX Z₀)):
  reciprocal k*z.N*Census.scale≤z.R*v:=by
 have ho:=depth_order q.parent.size
 have hg:=(graph_fee q.parent.size).trans q.size
 have hn:=(Nat.cast_nonneg _).trans (depth_height q.law)
 have h₀:=hf.prices ho (hn.trans ((Dual.slope.le_fee ho).trans hg.le))
 have hh:=(q.paid k u l hf).trans (row_plane q.law q.parent.prime q.parent.size
  q.parent.seeds q.view q.total h₀.2.1 (by linarith only[h₀.2.2]))
 have hi:=(graph_index q.parent.size).jet_nn Dual.slope
 have ht:=mul_le_mul_of_nonneg_left q.factor hv
 rcases q.usable with he|he
 · rw[he,mul_zero,zero_mul]
   exact mul_nonneg (hi.trans q.factor) hv
 linarith only[hr,ht,hh,mul_le_mul_of_nonneg_left (add_le_add_right q.loss
  (z.N*Census.scale) |>.trans he) (reciprocal_nn k)]
end Flow
end Iris71.Geo
end
end
end
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable{g:Decoders}{s z:K}{Γ t:Finset K}{h:ℕ}{c:Phase}
/- IrisEchoCycle -/
section
def rotateB:BaseField ≃+* BaseField:=
 IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv (frobeniusEquiv L K1.p))
def rotate:Ω ≃+* Ω:=IsAlgClosure.equivOfEquiv Ω Ω rotateB
theorem rotate_poly(u:Polynomial L):
  rotate (algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField u)) =
   algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField (u.map (frobenius L K1.p))):=by
 rw[rotate,IsAlgClosure.equivOfEquiv_algebraMap,rotateB,
  IsFractionRing.ringEquivOfRingEquiv_algebraMap]
 rfl
theorem rotate_label(z:K):rotate (label z)=label (Soft.Twist.σ z):=by
 simp only[label,RingHom.comp_apply,rotate_poly,Polynomial.map_C]
 change algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField
  (Polynomial.C ((algebraMap K L z)^K1.p))) =
  algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField
  (Polynomial.C (algebraMap K L (z^K1.p))))
 rw[map_pow (algebraMap K L)]
def rev:Equiv.Perm (Fin 5):=Equiv.swap 3 4
theorem coordinates(p:naf3 g s t h)(q:Span72 h)(hz:z∈t)
  (i:Fin 5)(hi:i≠4):point g s z (rev i)=rotate (point g s z i):=by
 obtain⟨r,B,V,F,a,b,_⟩:=p.input q.low q.high
 have h₀:=b.fixedL hz
 have h₁:=congrArg Polynomial.derivative h₀
 have h₂:=congrArg (Polynomial.hasseDeriv 2) h₀
 rw[Polynomial.derivative_map] at h₁
 rw[Polynomial.hasseDeriv_map] at h₂
 let f:=(algebraMap BaseField Ω).comp (algebraMap (Polynomial L) BaseField)
 have hu (u:Polynomial L) (hu:u.map (frobenius L K1.p)=u):f u=rotate (f u):=by
  rw[show f u=algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField u) from rfl,
   rotate_poly,hu]
 fin_cases i
 · exact hu _ h₀
 · exact hu _ h₁
 · exact hu _ h₂
 · rw[show rev (Fin.mk 3 Dp)=4 by decide]
   change point g s z 4=rotate (point g s z 3)
   rw[third,fourth,map_sub,rotate_label,rotate_label]
 exact(hi rfl).elim
end
/- IrisEchoLaw -/
section
def twist:R ≃+* R:=
 (MvPolynomial.mapEquiv (Fin 5) rotate).trans (renameEquiv Ω rev).toRingEquiv
theorem twist_apply(F:R):twist F=rename rev (MvPolynomial.map rotate.toRingHom F):=rfl
theorem twist_const(a:Ω):twist (C a)=C (rotate a):=by
 rw[twist_apply,map_C,rename_C]
 rfl
theorem twist_var(i:Fin 5):twist (MvPolynomial.X i)=MvPolynomial.X (rev i):=by
 rw[twist_apply,map_X,rename_X]
theorem twist_deg(F:R)(i:Fin 5):degreeOf (rev i) (twist F)=degreeOf i F:=by
 rw[twist_apply,degreeOf_rename_of_injective rev.injective,degreeOf_eq_sup,
  support_map_of_injective _ rotate.toRingHom.injective,←degreeOf_eq_sup]
theorem twist_width(F:R):planeX (twist F)=planeX F:=by
 unfold planeX wt
 rw[twist_apply,support_rename_of_injective rev.injective,
  support_map_of_injective _ rotate.toRingHom.injective,Finset.sup_image]
 apply Finset.sup_congr rfl
 intro m _
 change Finsupp.mapDomain rev m (rev 0)+Finsupp.mapDomain rev m (rev 1) +
   Finsupp.mapDomain rev m (rev 2)=m 0+m 1+m 2
 simp only[Finsupp.mapDomain_apply_of_injective rev.injective]
theorem evaluated(p:naf3 g s t h)(q:Span72 h)(hz:z∈t)(F:R)
  (hb:planeB F=0):
  aeval (point g s z) (twist F)=rotate (aeval (point g s z) F):=by
 let a:=(aeval (R:=Ω) (point g s z)).toRingHom
 change ((a.comp twist.toRingHom) F=(rotate.toRingHom.comp a) F)
 apply hom_congr_vars _ _ rfl
 · ext u
   simp only[RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    twist_const,a,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C,
    Algebra.algebraMap_self_apply]
 intro i hi _
 have he:i≠4:=by rintro rfl;exact(mem_vars_iff_degreeOf_ne_zero.mp hi) hb
 change aeval (point g s z) (twist (MvPolynomial.X i))=rotate (aeval (point g s z) (MvPolynomial.X i))
 rw[twist_var,aeval_X,aeval_X]
 exact coordinates p q hz i he
end
end Iris71.Geo.Echo
end
end
end
noncomputable section
namespace Koala73.Geometry.Lough
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
  {w:σ→ℕ}{b:ℚ}{L:ℕ}
open Window Inlet7101
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {A : «Z» → Finset ι}
  {v r:ι→k}{B:MvPolynomial σ k}{G:ℕ→MvPolynomial σ k}
  {m n a d:ℕ}
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
theorem missing_tight{T:Finset ι}{x:σ→k}{e:ℕ}
  (hv:Function.Injective v)(hn:∀i∈T,v i≠0)
  (ht:e+4215+d≤T.card)(hb:eval x B≠0)
  (H:Finset ι)(he:∀i∈T,eval x (tests d v r B G i)=0↔i∈H):
  (mat d e (min e 4215) T v r B G).det∈thick x (e-(T \ H).card) ∧
  ((T \ H).card=e→eval x (mat d e (min e 4215) T v r B G).det≠0):=by
 have he':T.filter (fun i=>eval x (tests d v r B G i)≠0)=T \ H:=by
  ext i
  rw[mem_filter,Finset.mem_sdiff]
  exact and_congr_right fun hi=>not_congr (he i hi)
 constructor
 · by_cases heq:(T \ H).card≤e
   · apply local_order hv hn (min_le_left ..) (by omega) hb
     rw[he']
     omega
   · rw[Nat.sub_eq_zero_of_le (by omega)]
     exact in_thick.mpr fun _ h=>by omega
 · intro heq
   have hs:=congrArg (eval x)
    (Inlet7101.scale (e:=e) (k:=min e 4215) (d:=d) (c:=r) (B:=B) (G:=G) hv hn (min_le_left ..) (by omega))
   rw[map_mul,map_mul,map_pow (eval x) B (spanCost _)] at hs
   intro h
   rw[h,mul_zero] at hs
   refine mul_ne_zero (pow_ne_zero _ hb) (raw_exact hv hn ?_) hs.symm
   rw[←heq,←he']
   congr 1
   exact filter_congr fun i hi=>by simp[twist,pow_ne_zero _ (hn i hi)]
theorem test_tight(v r:ι→k)(hv:Function.Injective v)
  (hn:∀i∈S,v i≠0)(hb:∀z∈c,eval (j z) B≠0)
  (hon:∀g∈P, ∀z∈c,eval (j z) g=0)
  (he:∀z∈c, ∀i∈S,eval (j z) (tests d v r B G i)=0↔i∈A z)
  (hc:WeightCap w n B)(hg:∀l≤d,WeightCap w (m+l*n) (G l))
  {T:Finset ι}(ht:T⊆S)
  {e : ℕ} (hsize : e+4215+d ≤ T.card) {z : «Z»} (hz : z ∈ c) (hmiss : (T \ A z).card = e) :
  ∃g:R,g∉P∧WeightCap w (e*m+spanCost (e-min e 4215)*n) g ∧
   ∀y∈c,g∈thick (j y) (e-(T \ A y).card):=by
 have hi (y : «Z») (hy : y ∈ c) :=
  missing_tight hv (fun i h=>hn i (ht h)) hsize (hb y hy)
   (A y) (v:=v) (r:=r) (G:=G) (fun i h=>he y hy i (ht h))
 exact⟨_,fun hh=>(hi z hz).2 hmiss (hon _ hh z hz),Inlet7101.price (min_le_left ..) hc hg,fun y hy=>(hi y hy).1⟩
end Koala73.Geometry.Lough
end
noncomputable section
namespace Koala73.Geometry
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
  {w:σ→ℕ}{b:ℚ}{L:ℕ}
section
open Quoin72
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
namespace Weights
theorem fit_tight{a m n q:ℕ}{u M:ℚ}(ha:0<a)(hm:m≤10*a)(hn:n≤2*a)
  (hq:q≤83858)(ht:259989*(a:ℚ)≤M)(hu:0≤u)
  (he:u*M≤ ↑(q*m+Window.spanCost (q-min q 4215)*n)+1):
  u/262144≤131072/264001*((q:ℚ)/262144-450/262144)^2+1/81000:=by
 have ha':(1:ℚ)≤a:=by exact_mod_cast ha
 have hh:4*(q*m+Window.spanCost (q-min q 4215)*n)≤4*(83858*(10*a))+ (q-min q 4215)*(q-min q 4215)*(2*a):=by
  rw[mul_add,←mul_assoc 4 (Window.spanCost (q-min q 4215)),mul_comm 4 (Window.spanCost (q-min q 4215))]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hq hm))
   (Nat.mul_le_mul (Window.span_le (q-min q 4215)) hn)
 have hh':4*((q:ℚ)*m+Window.spanCost (q-min q 4215)*(n:ℚ)) ≤
   4*(83858*(10*(a:ℚ)))+ ((q-min q 4215:ℕ):ℚ)*↑(q-min q 4215:ℕ)*(2*a):=by exact_mod_cast hh
 have lower:((q-min q 4215:ℕ):ℚ)*↑(q-min q 4215:ℕ)≤(96/100:ℚ)^2*((q:ℚ)-450)^2:=by
  rcases le_total q 4215 with h|h
  · rw[min_eq_left h,Nat.sub_self,Nat.cast_zero,mul_zero]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · rw[min_eq_right h,Nat.cast_sub h,←mul_pow]
    have h₁:(4215:ℚ)≤q:=by exact_mod_cast h
    have h₂:(q:ℚ)≤83858:=by exact_mod_cast hq
    rw[←pow_two]
    push_cast
    apply pow_le_pow_left₀ _ _ 2<;>linarith only[h₁,h₂]
 have lm:=mul_le_mul_of_nonneg_right lower (by positivity:(0:ℚ)≤2*a)
 push_cast at he
 apply(mul_le_mul_iff_right₀ (show 0<(a:ℚ) by positivity)).mp
 linarith only[ha',hh',lm,he,mul_le_mul_of_nonneg_left ht hu,
  mul_nonneg (Nat.cast_nonneg (α:=ℚ) a) (sq_nonneg ((q:ℚ)-450))]
end Weights
end
section
open Quoin72 Window
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {A : «Z» → Finset ι}
  {v r:ι→k}{B:MvPolynomial σ k}{G:ℕ→MvPolynomial σ k}
  {m n a d:ℕ}
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
theorem Weights.contradiction_tight(W:Weights c j w P 262144)(h:Codes c S A)
  (ha:0<a)(hm:m≤10*a)(hn:n≤2*a)
  (htot:259989*(a:ℚ)≤W.total)(ha':∀z∈c,20000*W.m z≤W.total)
  (v r:ι→k)(hv:Function.Injective v)(hv':∀i∈S,v i≠0)
  (hb:∀z∈c,eval (j z) B≠0)
  (hon:∀g∈P, ∀z∈c,eval (j z) g=0)
  (he:∀z∈c, ∀i∈S,eval (j z) (tests 132872 v r B G i)=0↔i∈A z)
  (hc:WeightCap w n B)(hg:∀l≤132872,WeightCap w (m+l*n) (G l)):False:=by
 have hp:0<W.total:=lt_of_lt_of_le (by positivity) htot
 let D:=W.ncH0 hp ha'
 apply Quoin72.force h D
 intro z hz T ht e hs he'
 obtain⟨g,hg',hc',ho⟩:=Lough.test_tight v r hv hv' hb hon he hc hg ht (by omega) hz he'
  -- A test can only miss coordinates outside the anchor's own agreement set.
 have hq:e≤83858:=by
  have hsmall:T \ A z⊆S \ A z:=by
   intro x hx
   exact mem_sdiff.mpr ⟨ht (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have hbound:=card_le_card hsmall
  rw[he',card_sdiff_of_subset (h.contained z hz),h.size] at hbound
  have hmany:=h.many z hz
  omega
 let t (y : «Z») := e - (T \ A y).card
 have hd:0≤D.expect (fun y=>(t y:ℚ)):=
  sum_nonneg fun i hi=>mul_nonneg (D.nonneg i hi) (Nat.cast_nonneg _)
 exact fit_tight ha hm hn hq htot hd (W.nc6r hp ha' hg' hc' t
  (fun y _=>(Nat.sub_le _ _).trans (hq.trans Dp)) ho)
end
end Koala73.Geometry
end
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
open Koala73.Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Polynomial Classical
open QuoinScreen72
variable{r:I→K}{g:Decoders}{t u:Finset K}{a d h:ℕ}{s z:K}
variable{σ:Type}{x:K→σ→Ω}
variable{B:MvPolynomial σ Ω}{G:ℕ→MvPolynomial σ Ω}
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{P:Ideal (MvPolynomial σ Ω)}{v:σ→ℕ}
theorem Reads.screenTight(hg:Agreement g s t h)(hd:h≤1801)(hs:u⊆t)
  (hc:Reads x g u B G 136637)(hb:∀z∈u,eval (x z) B≠0)
  (hB:WeightCap v 2 B)(hG:∀l≤136637,WeightCap v (10+l*2) (G l))
  (hon:∀q∈P, ∀z∈u,eval (x z) q=0)
  (i:σ)(hi:v i≤10)(hv:∀y:K,MvPolynomial.X i-C (x y i)∉P)
  (W:Weights u x v P 262144):W.total<260000:=by
 by_contra! hw
 obtain⟨r,U,V,F,a,H,hfull,hdeg⟩:=hg
 have hcap:131071+U.natDegree-a≤136637:=by omega
 have hcap₂:131071+U.natDegree-a≤132872:=by omega
 obtain⟨y,hy⟩:=except_one71 H.toPacket hcap
 let c:=u.filter fun z=>z≠y
 have hu:c⊆u:=filter_subset _ _
 have h:Koala73.Quoin72.Codes c univ (fun z=>marks r (g z)):=by
  refine⟨by rw[card_univ,IRSProfile.card_index],fun _ _=>subset_univ _,
   fun z hz=>hfull _ (hs (hu hz)),fun z hz=>hy z (hs (hu hz)) (mem_filter.mp hz).2,
   fun z hz z' hz' hne=>pair_bound71 H.toPacket hcap (hs (hu hz)) (hs (hu hz')) hne⟩
 have hL (z:K):WeightCap v 10 (MvPolynomial.X i-C (x z i)):=
  ((WeightCap.var (w:=v) _).mono hi).sub ((WeightCap.const _).mono (Nat.zero_le _))
 let D:=W.trim hu
 have ht:259989*(↑(1:ℕ):ℚ)≤D.total:=by
  have hq:=W.retain hu Dp (hv y) (hL y) (by
   intro z hz hu'
   have hzy:z=y:=by
    by_contra hne
    exact hu' (mem_filter.mpr ⟨hz,hne⟩)
   rw[map_sub,eval_X,eval_C,hzy,sub_self])
  change W.total-((↑(10:ℕ):ℚ)+1)≤D.total at hq
  norm_num at hq ⊢
  linarith only[hw,hq]
 have ha (z:K) (hz:z∈c):20000*D.m z≤D.total:=by
  have he:=D.atom Dp (hv z) (hL z) hz (by rw[map_sub,eval_X,eval_C,sub_self])
  norm_num at he ht
  linarith only[he,ht]
 refine D.contradiction_tight h Dp Dp Dp ht ha
  offset (embedK ∘ r) offset_inj (fun i _=>offset_ne i)
  (fun z hz=>hb _ (hu hz)) (fun q hq z hz=>hon _ hq _ (hu hz)) ?_ hB (fun l hl=>hG l (by omega))
 intro z hz i _
 have hd₂:Reads x g u B G 132872:=fun z hz l hl=>hc z hz l (by omega)
 rw[hd₂.test (hu hz) ((H.degree _ (hs (hu hz))).trans hcap₂),mul_eq_zero,
  map_eq_zero_iff _ embedK.injective,sub_eq_zero,marks,mem_filter]
 simp only[mem_univ,true_and,pow_ne_zero _ (hb _ (hu hz)),false_or]
end
/- IrisRulingTariff -/
section
open Koala73.Geometry MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
open QuoinScreen72
variable{g:Decoders}{t u:Finset K}{h:ℕ}{s z:K}
variable{σ:Type}{x:K→σ→Ω}
variable{B U:MvPolynomial σ Ω}{G:ℕ→MvPolynomial σ Ω}
variable{P:Ideal (MvPolynomial σ Ω)}{v:σ→ℕ}{μ:K→ℚ}{b:ℚ}
theorem Reads.tariffTight(hg:Agreement g s t h)(hd:h≤1801)(hs:u⊆t)
  (hc:Reads x g u B G 136637)(hb:∀z∈u,eval (x z) B≠0)
  (hB:WeightCap v 2 B)(hG:∀l≤136637,WeightCap v (10+l*2) (G l))
  (hon:∀q∈P, ∀z∈u,eval (x z) q=0)
  (i:σ)(hi:v i≤10)(hv:∀y:K,MvPolynomial.X i-C (x y i)∉P)
  (hm:∀z∈u,0≤μ z)(hn:0≤b)(ha:Allowance u x v P μ b):
  ∑z∈u,μ z≤65000*b:=by
 by_contra! hl
 let M:= ∑z∈u,μ z
 have hM:0<M:=(mul_nonneg (by norm_num) hn).trans_lt hl
 let W:Weights u x v P 262144:={
  m:=fun z=>260000/M*μ z
  pos:=fun z hz=>mul_nonneg (by positivity) (hm z hz)
  cut:=by
   intro f n hf hc t ht ho
   simp only[mul_assoc,←Finset.mul_sum]
   rw[div_mul_eq_mul_div,div_le_iff₀ hM]
   have h₀:65000*b≤M:=hl.le
   linarith only[mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℚ) n),ha hf hc t ht ho,hM]
  }
 have hl':=hc.screenTight hg hd hs hb hB hG hon i hi hv W
 apply(lt_irrefl (260000:ℚ))
 apply lt_of_eq_of_lt _ hl'
 change 260000= ∑z∈u,260000/M*μ z
 rw[←Finset.mul_sum]
 exact(div_mul_cancel₀ _ hM.ne').symm
theorem Reads.recoverTight(hg:Agreement g s t h)(hd:h≤1801)(hs:u⊆t)
  (hc:Reads x g u B G 136637)(hb:∀z∈u,eval (x z) B≠0)
  (hon:∀z∈u,x z∈zeroLocus Ω P)(hv:∀y:Ω,U-C y∉P)
  (hm:∀z∈u,0≤μ z)(hn:0≤b)
  (ha:Allowance u (fun z i=>eval (x z) (inputs U B G i)) ticket
   (P.comap (aeval (R:=Ω) (inputs U B G))) μ b):
  ∑z∈u,μ z≤65000*b:=by
 refine Reads.tariffTight (B:=MvPolynomial.X (some none)) (G:=fun l=>MvPolynomial.X (some (slot71 l)))
  hg hd hs ?_ ?_ (WeightCap.var (w:=ticket) (some none))
  (fun l _=>(WeightCap.var (w:=ticket) _).mono (price_slot71 10 2 l)) ?_
  none Dp ?_ hm hn ha
 · intro z hz l hl
   simp only[eval_X,input_slot hl]
   exact hc z hz _ hl
 · intro z hz
   rw[eval_X]
   exact hb z hz
 · intro f hf z hz
   rw[←mapped_eval (F:=inputs U B G) (x:=x z) (fun _=>rfl),←aeval_eq_eval]
   exact hon z hz _ hf
 · intro z he
   rw[Ideal.mem_comap,map_sub,aeval_X,aeval_C] at he
   exact hv _ he
end
/- IrisRulingLadder -/
section
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{σ:Type} [Finite σ]
local notation "A" => MvPolynomial σ Ω
variable{x:K→σ→Ω}{P J:Ideal (MvPolynomial σ Ω)}
variable{n h:ℕ}{B:MvPolynomial σ Ω}{G:ℕ→MvPolynomial σ Ω}{t u:Finset K}
variable{D:Submodule Ω (MvPolynomial σ Ω)}{s:K}{g:Decoders}
theorem Ladder.mass_boundTight(q:Ladder P D B G)
  (hg:Agreement g s t h)(hd:h≤1801)(hs:u⊆t)
  (hc:Reads x g u B G 136637)(hb:∀z∈u,eval (x z) B≠0)
  (hi:Set.InjOn x ↑u)(hp:J.IsPrime)(hle:P≤J)(hdim:dim J=n):
  mass x u n J≤65000^n*mixed J (List.replicate n D):=by
 induction n generalizing J u with
 | zero=>
  rw[pow_zero,one_mul,List.replicate_zero]
  exact mass_zero hp hdim hi
 | succ n ih=>
  obtain⟨U,hv,hfit⟩:=q.moves J hp hle (by omega)
  let m z:=(probe (x z)).mass (n+1) J
  let v:=u.filter (fun z=>x z∈zeroLocus Ω J)
  have hu:v⊆u:=filter_subset _ _
  have hon:∀z∈v,x z∈zeroLocus Ω J:=fun _ hz=>(mem_filter.mp hz).2
  have he:mass x u (n+1) J= ∑z∈v,m z:=by
   symm
   refine Finset.sum_subset hu ?_
   intro z hz hn
   exact probe_away (fun h=>hn (mem_filter.mpr ⟨hz,h⟩))
  have hm:∀z∈v,0≤ m z:=fun _ _=>JetTest.nonneg _ hdim.le
  have hl:ProperList (List.replicate n D):=ProperList.replicate q.good n
  have hpos:0≤65000^n*mixed J (D :: List.replicate n D):=
   mul_nonneg (by positivity) (mixed_nonneg (hl.cons q.good) (by simp[hdim]))
  have hc':Reads x g v B G 136637:=fun z hz=>hc z (hu hz)
  rw[he,List.replicate_succ,pow_succ',mul_assoc]
  refine hc'.recoverTight hg hd (hu.trans hs) (fun z hz=>hb z (hu hz)) hon hv hm hpos ?_
  intro f k hf hf' τ _ hτ
  let a:=aeval (R:=Ω) (inputs U B G) f
  have ha:a∉J:=hf
  have ha':a^4∉J:=fun h=>ha (hp.mem_of_pow_mem 4 h)
  have hτ':∀z∈v,a^4∈thick (x z) (4*τ z):=
   fun z hz=>thick_four (mapped_thick (F:=inputs U B G) (fun _=>rfl) (hτ z hz))
  have H:=mass_charge hp hdim hl (List.length_replicate ..) q.good ha' (hfit hf')
   (fun J' hp' hj' hd'=>ih (u:=v) (J:=J') (hu.trans hs) hc'
    (fun z hz=>hb z (hu hz)) (hi.mono hu) hp' (hle.trans hj') hd')
   (by positivity) (fun z=>4*τ z) hτ'
  refine le_trans (le_of_eq ?_) H
  rw[Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _=>by dsimp[m];push_cast;ring
end
end Iris71.Geo.Ruling.Tuned
end
noncomputable section
namespace Iris71.Geo.Ruling
set_option backward.isDefEq.respectTransparency false
variable{κ₀:ℕ}
section
open Koala73.Geometry MvPolynomial Finset Flow Atlas71
open Atlas71.Multi (mixed)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable{H f:Raw}{d w n h:ℕ}{a:Fin 2→ℕ}{M:Motor}
variable{P J:Ideal R}{g:Decoders}{s:K}{t Γ Λ:Finset K}{x:K→Fin 5→Ω}
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
theorem Agrees.inj72(e:Agrees x g s Γ)(hg:Tuned.Agreement g s t h)(hs:Γ⊆t):
  Set.InjOn x ↑Γ:=by
 intro z hz y hy he
 apply Tuned.jets_inj hg hs hz hy
 rw[←e z hz,←e y hy,he]
theorem Shifted.nd8z(q:Shifted f P x g s Γ)(r:BaseReading f P d w):
  Tuned.Reads x g Γ (includeRaw (implicitMotor f).B)
   (fun i=>includeRaw ((implicitMotor f).num i)) 136637:=by
 have he:=nbs1 q.static (fun z hz=>(implicit_sep _).mpr (q.sep z hz))
 intro z hz i hi
 rw[q.agrees.static (r.speed.tile_G i) z hz,q.agrees.static r.speed.tile_B z hz]
 exact he z hz i hi
theorem Shifted.ne8l(q:Shifted f P x g s Γ)(r:BaseReading f P d w)(p:Graph P H):
  Tuned.Reads x g Γ (includeRaw (activeMotor H).B)
   (fun i=>includeRaw ((activeMotor H).num i)) 136637:=
 fun z hz i hi=>p.recover r.main r.live (q.on z hz) (q.live r z hz) i _
  (q.nd8z r z hz i hi)
theorem Speed.mass72(q:Speed M d w a)
  (ha:∀i,0<a i∨ ∃c:Ω,v (seedSlot slots i)-C c∈J)
  (hp:J.IsPrime)(hn:dim J=n)
  (hg:Tuned.Agreement g s t h)(hh:h≤5566)(hf:κ₀=66003∨κ₀=65000∧h≤1801)(hs:Γ⊆t)(hi:Set.InjOn x ↑Γ)
  (hc:Tuned.Reads x g Γ (includeRaw M.B) (fun i=>includeRaw (M.num i)) 136637)
  (hb:∀z∈Γ,eval (x z) (includeRaw M.B)≠0):
  Ruling.mass x Γ n J≤(κ₀:ℚ)^n*mixed J (List.replicate n (tile slots d w a 2)):=by
 have u:=(Tuned.Coverage.of_coordinates q.positive (q.positive.trans q.range) ha).ladder
  q.range q.tile_B (fun i _=>q.tile_G i)
 rcases hf with rfl|⟨rfl,ht⟩
 · exact u.mass_bound hg hh hs hc hb hi hp le_rfl hn
 exact u.mass_boundTight hg ht hs hc hb hi hp le_rfl hn
end
section
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
local notation "v" => MvPolynomial.X
variable{P J:Ideal R}{L:List (Ideal R)}{u:Finset K}{x:K→Fin 5→Ω}
variable{g:R}{D E:System}{c:Ω}
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
theorem nep2(hp:Parent P false)(hD:Good D)(hs:∀z∈u,x z 3=c)
  (hz:∀z∈u,x z∈zeroLocus Ω P)
  (h:∀J:Ideal R,J.IsPrime→dim J=2→mass x u 2 J≤(κ₀:ℚ)^2*mixed J [D,D]):
  (u.card:ℚ)≤(κ₀:ℚ)^2*mixed P [S,D,D]:=by
 obtain⟨L,H⟩:=proper_cut (n:=2) hp.prime (seed_first hp.seeds c) hp.size
 have hl:ProperList [D,D]:=by simpa[ProperList] using hD
 have hh:=mass_cut H hl rfl S_good (slicing_mem c)
  (fun J hj=>h J (H.has J hj).1 (H.has J hj).2.2.2) (by positivity) (slice_thick hs)
 rw[Nat.cast_one,one_mul] at hh
 exact(mass_card hp.prime hp.size hz).trans hh
theorem nBC9(hp:Parent P false)(hD:Good D)(hE:Good E)
  (hs:∀z∈u,x z 3=c)(hz:∀z∈u,x z∈zeroLocus Ω P)
  (H:Divisor P (g^2) 2 L)(hq:g^2∈D)(hg:∀z∈u,eval (x z) g=0)
  (he:∀J∈L,J.IsPrime→v 3-C c∉J)
  (h:∀J:Ideal R,J.IsPrime→dim J=1→mass x u 1 J≤(κ₀:ℚ)*mixed J [E]):
  2*(u.card:ℚ)≤(κ₀:ℚ)*mixed P [D,S,E]:=by
 have hl:ProperList [E]:=by simpa[ProperList] using hE
 have hh:∀J∈L,mass x u 2 J≤(κ₀:ℚ)*mixed J [S,E]:=by
  intro J hj
  obtain⟨hj',_,_,hd⟩:=H.has J hj
  obtain⟨L',H'⟩:=proper_cut (n:=1) hj' (he J hj hj') hd
  have ht:=mass_cut H' hl rfl S_good (slicing_mem c)
   (fun J' hj=>h J' (H'.has J' hj).1 (H'.has J' hj).2.2.2) (by positivity) (slice_thick hs)
  simpa only[Nat.cast_one,one_mul] using ht
 have hτ (z:K) (hz:z∈u):g^2∈thick (x z) 2:=by
  rw[thick_eq_pow]
  exact Ideal.pow_mem_pow (thick_one.mpr (by rw[aeval_eq_eval];exact hg z hz)) _
 have hu:=mass_cut H (hl.cons S_good) rfl hD hq hh (by positivity) hτ
 rw[Nat.cast_ofNat] at hu
 exact(mul_le_mul_of_nonneg_left (mass_card hp.prime hp.size hz) (by norm_num)).trans hu
end
section
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
local notation "v" => MvPolynomial.X
variable{P J:Ideal R}{L:List (Ideal R)}{Γ t:Finset K}{x:K→Fin 5→Ω}
variable{g:Koala73.Slices.Decoders}{s:K}{d w a b h k l:ℕ}
variable{H f:Raw}{M:Motor}{c:Ω}{e:Fin 2→ℕ}
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
theorem Shifted.main72(q:Shifted f P x g s Γ)(hp:Parent P false)
  (r:BaseReading f P d w)(p:Graph P H)
  (b₀:Speed (activeMotor H) k l e)(ha:∀i,0<e i)
  (hg:Tuned.Agreement g s t h)(hh:h≤5566)(hf:κ₀=66003∨κ₀=65000∧h≤1801)(hs:Γ⊆t)(hx:∀z∈Γ,x z 3=c)
  (hn:∀z∈Γ,eval (x z) (includeRaw (Flow.slope H))≠0):
  (Γ.card:ℚ)≤(κ₀:ℚ)^2*mixed P [S,tile slots k l e 2,tile slots k l e 2]:=by
 apply nep2 (κ₀:=κ₀) hp (box_good ..) hx q.on
 intro J hj hd
 exact b₀.mass72 (fun i=> .inl (ha i)) hj hd hg hh hf hs (q.agrees.inj72 hg hs) (q.ne8l r p) hn
theorem Shifted.nl1E(q:Shifted f P x g s Γ)(hp:Parent P false)
  (r:BaseReading f P d w)(b₀:Speed (activeMotor H) k l e)
  (hg:Tuned.Agreement g s t h)(hh:h≤5566)(hf:κ₀=66003∨κ₀=65000∧h≤1801)(hs:Γ⊆t)(hx:∀z∈Γ,x z 3=c)
  (hL:Divisor P (includeRaw (Flow.slope H)^2) 2 L)
  (he:∀J∈L,J.IsPrime→v 3-C c∉J)
  (hn:∀z∈Γ,eval (x z) (includeRaw (Flow.slope H))=0):
  2*(Γ.card:ℚ)≤(κ₀:ℚ)*mixed P [tile slots k l e 2,S,tile slots d w ![1,1] 2]:=by
 apply nBC9 (κ₀:=κ₀) hp (box_good ..) (box_good ..) hx q.on hL b₀.square hn he
 intro J hj hd
 have ha:∀i,0<(![1,1]: Fin 2→ℕ) i:=by intro i;fin_cases i<;>decide
 have hc:=r.speed.weaken.mass72 (fun i=> .inl (ha i)) hj hd hg hh hf hs (q.agrees.inj72 hg hs)
  (q.nd8z r) (q.live r)
 rw[pow_one] at hc;exact hc
def Core72(κ₀:ℕ)(P:Ideal R)(d w k l:ℕ)(e:Fin 2→ℕ):=
 (κ₀:ℚ)^2*mixed P [S,tile slots k l e 2,tile slots k l e 2] +
  (κ₀:ℚ)/2*mixed P [tile slots k l e 2,S,tile slots d w ![1,1] 2]
theorem Shifted.core72(q:Shifted f P x g s Γ)(hp:Parent P false)
  (r:BaseReading f P d w)(p:Graph P H)
  (b₀:Speed (activeMotor H) k l e)(ha:∀i,0<e i)
  (hg:Tuned.Agreement g s t h)(hh:h≤5566)(hf:κ₀=66003∨κ₀=65000∧h≤1801)(hs:Γ⊆t)(hx:∀z∈Γ,x z 3=c)
  (hL:Divisor P (includeRaw (Flow.slope H)^2) 2 L)
  (he:∀J∈L,J.IsPrime→v 3-C c∉J):
  (Γ.card:ℚ)≤Core72 κ₀ P d w k l e:=by
 let u z:=eval (x z) (includeRaw (Flow.slope H))=0
 let Λ:=Γ.filter u
 let Λ':=Γ.filter fun z=> ¬u z
 have hl:Λ⊆Γ:=filter_subset _ _
 have hl':Λ'⊆Γ:=filter_subset _ _
 have h₁:=(q.weaken hl').main72 hp r p b₀ ha hg hh hf (hl'.trans hs)
  (fun z hz=>hx z (hl' hz)) (fun _ hz=>(mem_filter.mp hz).2)
 have h₂:=(q.weaken hl).nl1E hp r b₀ hg hh hf (hl.trans hs)
  (fun z hz=>hx z (hl hz)) hL he (fun _ hz=>(mem_filter.mp hz).2)
 have hc:(Λ.card:ℚ)+Λ'.card=Γ.card:=by exact_mod_cast card_filter_add_card_filter_not u
 unfold Core72
 linarith only[hc,h₁,h₂]
end
end Iris71.Geo.Ruling
end
noncomputable section
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{g:Decoders}{w₀:K}{Γ Γ':Finset K}{h:ℕ}{P:Ideal R}{F:R}{d:ℕ}
set_option maxHeartbeats 2900000
set_option maxRecDepth 24000
theorem nl2V(hp:Parent P false)(_hd:dim (planeIdeal P)=3)
  (q:PlaneLaw P F d)(hb:1≤planeB F)(pk:naf3 g w₀ Γ h)(ht:Span72 h)
  (hd:planeX F<p7000)(hs:Γ'⊆Γ)(hz:On g w₀ P Γ')(bad:Finset Ω):
  ∃a:Ω,a∉bad∧ ∃Λ:Finset K,Λ⊆Γ'∧Γ'.card≤Λ.card+550225*(planeX F)^2 ∧
   ∀z∈Λ, ∃b:Ω, ![point g w₀ z 0,point g w₀ z 1,point g w₀ z 2,a,b] ∈
    MvPolynomial.zeroLocus Ω P:=by
 let H:=fromJet (topS F)
 let ok:=fun z=>aeval (point g w₀ z) H≠0
 let Λ:=Γ'.filter ok
 let holes:Finset Ω:=Λ.biUnion fun z=>(topPoly F (point g w₀ z)).roots.toFinset
 obtain⟨a,ha⟩:=Infinite.exists_notMem_finset (bad ∪ holes)
 refine⟨a,fun h=>ha (mem_union_left _ h),Λ,filter_subset ..,?_,?_⟩
 · obtain⟨hn,hw,hx⟩:=topS_clean q
   have hc:=nbe5 pk ht
    (show Γ'.filter (fun z=> ¬ok z)⊆Γ from (filter_subset ..).trans hs)
    hn hw (fixed_jet _) (hx.trans_lt hd) (fun z h=>not_ne_iff.mp (mem_filter.mp h).2)
   have hl:(Γ'.filter fun z=> ¬ok z).card≤550225*(planeX F)^2:=by
    exact_mod_cast hc.trans (mul_le_mul_of_nonneg_left
     (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hx) _) (by norm_num))
   exact(card_filter_add_card_filter_not ok).symm.trans_le (Nat.add_le_add_left hl _)
 intro z h
 obtain⟨hu,hm⟩:=mem_filter.mp h
 refine q.free_choice hp hb (hz z hu) ?_
 intro he
 have ht':=(Polynomial.mem_roots (topPoly_ne (F:=F) (ξ:=point g w₀ z) hm)).mpr he
 exact ha (mem_union_right _ (mem_biUnion.mpr ⟨z,h,Multiset.mem_toFinset.mpr ht'⟩))
end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo.Ruling
set_option backward.isDefEq.respectTransparency false
section
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
local notation "v" => MvPolynomial.X
variable{P:Ideal R}{F:R}{Γ t:Finset K}{g:Decoders}{s:K}
variable{d w j h:ℕ}{H f:Raw}{c:Dual.Phase}
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
theorem nw5G{κ₀:ℕ}(hf:κ₀=66003∨κ₀=65000∧h≤1801)(hx₀:planeX F<p7000)(hp:Parent P false)(hd:dim (planeIdeal P)=3)
  (q:PlaneLaw P F j)(hy:1≤planeY F)(hb:1≤planeB F)
  (p:Graph P H)(l:Lift F H)(r:BaseReading f P d w)
  (hg:Geo.naf3 g s t h)(ht:Span72 h)
  (hs:Γ⊆t)(hz:On g s P Γ)
  (he:∀z∈Γ,aeval (point g s z) (pderiv 2 (includeRaw f))≠0):
  (Γ.card:ℚ)≤Core72 κ₀ P d w (planeX F) (planeY F) (pins F)+550225*(planeX F:ℚ)^2:=by
 have hn:includeRaw (Flow.slope H)^2∉P:=fun h=>p.live (hp.prime.mem_of_pow_mem 2 h)
 obtain⟨L,hL⟩:=proper_cut (n:=2) hp.prime hn hp.size
 obtain⟨bad,hbad⟩:=choose_slice L
 obtain⟨a,ha,Λ,hl,hc,hx⟩:=nl2V hp hd q hb hg ht hx₀ hs hz bad
 choose! b hb' using hx
 let x (z:K):= ![point g s z 0,point g s z 1,point g s z 2,a,b z]
 have hq:Shifted f P x g s Λ:=by
  refine⟨?_,hb',fun z hm=>hz z (hl hm) _ r.main,fun z hm=>he z (hl hm)⟩
  intro z hm
  ext i
  fin_cases i<;>rfl
 have hu:∀i,0<pins F i:=by
  intro i
  fin_cases i
  · exact Nat.succ_pos _
  exact hb
 have hl':=hq.core72 hp r p (graph_speed q l hy) hu hg ht.high hf (hl.trans hs)
  (c:=a) (fun _ _=>rfl) hL (hbad a ha)
 refine le_trans ?_ (add_le_add hl' (le_refl _))
 exact_mod_cast hc
end
section
open Koala73.Geometry Atlas71 Atlas71.Multi Flow Iris71.Dual
open Iris71.Height Iris71.Plane Iris71.Link
open scoped Classical
variable{P:Ideal R}{i j d:ℕ}{F:R}{f:JetRing}{axis:Bool}
variable{g u:ℚ}
open Iris71.Certificate.Corridor.Auction
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
def na90(k:ℕ)(g u:ℚ):=
 let z:=u/(4*Lines.B)
 10000000*z*(k*g^2+4368*z^2+358*(g*z))
def nbA8(κ₀ k:ℕ):=(κ₀=66003∧k=218356)∨(κ₀=65000∧k=215494)
variable{κ₀ k:ℕ}
theorem nh0j(t:nbA8 κ₀ k)(hg:0≤g)(hu:1/2≤u):
  (κ₀:ℚ)^2*(4*(3/4*u*(g/a θ)^2)) +
  (κ₀:ℚ)/2*(8*g*u^2*(1/(θ*c θ)+1/(2*a θ*c θ))+4*g^2/θ) +
  66004/4*(16*u^3/V^2)≤na90 k g u:=by
 have hi:=(show(0:ℚ)≤1/2 by norm_num).trans hu
 have h₁:=mul_le_mul_of_nonneg_right hu (sq_nonneg g)
 have h₂:=mul_nonneg hi (sq_nonneg (u-g))
 have h₃:=mul_nonneg hi (sq_nonneg g)
 have h₄:=pow_nonneg hi 3
 rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
  norm_num[na90,Lines.B,a,c,V,θ] <;>
  linarith only[h₁,h₂,h₃,h₄,sq_nonneg g]
theorem nna9(t:nbA8 κ₀ k)(hp:Parent P axis)(hv:dim (planeIdeal P)=3)
  (p:PlaneLaw P F d)(q:JetLaw P f i j)(hb:1≤planeB F)(hw:1≤depth f):
  Core72 κ₀ P (2*extent f) (2*depth f) (planeX F) (planeY F) (pins F) +
   66004/4*mixed (jetIdeal P) [stage (extent f) (depth f),stage (extent f) (depth f)] ≤
   na90 k (degreeG P) (degreeI P):=by
 have h₀:=plane_base hp hv p
 have hu:1/2≤degreeI P:=by
  have hl:(1:ℚ)≤planeB F:=by exact_mod_cast hb
  norm_num[a,θ] at h₀
  linarith only[hl,h₀]
 have hi:0<degreeI P:=lt_of_lt_of_le (by norm_num) hu
 have hg:0≤degreeG P:=((Nat.cast_nonneg _).trans
  (Dual.slope.le_fee (Nat.cast_le.mpr p.xy))).trans (p.fee_le hp.size)
 have hD:=diagonal hp hv p
 have hC:=ruling_cross hp hv p q hi
 have hS:=depth_stage q hi hw
 unfold Core72 extent
 unfold extent at hC
 exact(add_le_add (add_le_add (mul_le_mul_of_nonneg_left
  ((div_le_iff₀' (show(0:ℚ)<4 by norm_num)).mp hD) (by positivity))
  (mul_le_mul_of_nonneg_left hC (by positivity)))
  (mul_le_mul_of_nonneg_left hS (by positivity))).trans (nh0j t hg hu)
end
section
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable{P:Ideal R}{F:R}{Γ t:Finset K}{g:Decoders}{s:K}
variable{d w j h:ℕ}{H:Raw}{c:Phase}
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
theorem nna0{κ₀ k:ℕ}(t₀:nbA8 κ₀ k)(hf:κ₀=66003∨κ₀=65000∧h≤1801)(hx₀:planeX F<p7000)(hp:Parent P false)(hd:dim (planeIdeal P)=3)
  (q:PlaneLaw P F j)(hy:1≤planeY F)(hb:1≤planeB F)
  (p:Graph P H)(l:Lift F H)(hi:0<degreeI P)(hl:degreeI P≤19000)
  (hg:Geo.naf3 g s t h)(ht:Span72 h)
  (hs:Γ⊆t)(hz:On g s P Γ):
  (Γ.card:ℚ)≤na90 k (degreeG P) (degreeI P) +
   (Flow.na0K (degreeG P)+(degreeI P/Link.c θ)^2):=by
 obtain⟨f,i,k,A,r,he⟩:=graph_jet_exists hp p
 have hx:=last_positive r q hb
 have hw:=depth_live hx
 have hc:=static_live r hi hl
 have hu:=(static_partial r hx hc).1
 have ha:=static_reads r he hw hu
 let test z:=aeval (point g s z) (pderiv 2 (includeRaw A))=0
 let U:=Γ.filter test
 let V:=Γ.filter (fun z=> ¬test z)
 have hU:U⊆Γ:=filter_subset _ _
 have hV:V⊆Γ:=filter_subset _ _
 have hn:∀z∈U,jets g s z∈zeroLocus Ω (jetIdeal P):=by
  intro z h m hm
  rw[←partials_eval]
  exact hz z (hU h) _ hm
 have h₁:=Tuned.singular_price (J:=jetIdeal P) hw (show depth f≤extent f from le_max_right ..) he (static_bound he)
  (hp.prime.comap fromJet) (show dim (jetIdeal P)=2 from hp.jets)
  r.equation hu hc hg ht.high (hU.trans hs) hn (fun _ h=>(mem_filter.mp h).2)
 have h₂:=nw5G hf hx₀ hp hd q hy hb p l ha hg ht (hV.trans hs)
  (fun _ h=>hz _ (hV h)) (fun _ h=>(mem_filter.mp h).2)
 have h₃:=nna9 t₀ hp hd q r hb hw
 have h₄:=pow_le_pow_left₀ (Nat.cast_nonneg _) (jet_size r hi) 2
 have h₅:=pow_le_pow_left₀ (Nat.cast_nonneg _) (plane_caps hp.size q).1 2
 have h₆:(Γ.card:ℚ)=U.card+(V.card:ℚ):=by
  exact_mod_cast (card_filter_add_card_filter_not test).symm
 rw[Flow.na0K]
 linarith only[h₁,h₂,h₃,h₄,h₅,h₆,sq_nonneg (planeX F:ℚ)]
end
end Iris71.Geo.Ruling
end
noncomputable section
namespace Iris71.Geo.Pin
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
section
open Koala73.Geometry MvPolynomial Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical
variable{x:Fin 5→Ω}{a:Fin 5→BaseField}{H:Raw}{M:Motor}
variable{y:Polynomial L}{i:ℕ}{g:Decoders}{s z:K}
local notation "ι" => algebraMap (Polynomial L) BaseField
local notation "j" => algebraMap BaseField Ω
section
theorem sample72(hx:x 0=j (ι y))(hr:M.Regular)
  (hs:∀f,read x f=0→ read x (M.turn f)=0)(hi:i≤136637):
  read x (M.num i)=read x M.B^i*j (ι (Polynomial.hasseDeriv i y)):=by
 induction i with
 | zero=>rw[Motor.num,read_X,hx,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
 | succ i ih=>
  have hv:=ih (by omega)
  have he:=hs (M.num i-M.B^i*C (ι (Polynomial.hasseDeriv i y)))
   (by rw[map_sub,map_mul,map_pow,read_C,hv,sub_self])
  rw[M.turn_sub,M.turn_mul,M.turn_pow,show M.turn M.B=_ from hr,
   turn_C,Motor.hasse_step,map_sub,sub_eq_zero] at he
  rw[Motor.num,map_mul,read_C,map_sub,he]
  simp only[map_mul,map_add,map_pow,read_C,hv]
  have hv':j (↑(i+1:ℕ):BaseField)≠0:=fun h=>Motor.nbe7 hi ((j).injective (h.trans (map_zero _).symm))
  apply mul_left_cancel₀ hv'
  rw[←mul_assoc,←map_mul,mul_inv_cancel₀ (Motor.nbe7 hi),map_one,one_mul]
  cases i with
  | zero=>simp
  | succ i=>
   simp only[Nat.add_sub_cancel,Nat.cast_succ,pow_succ,map_add,map_one,map_natCast]
   ring
end
section
theorem no0d{u:BaseField}{b:Ω}{P:Ideal R}
  (p:Graph P H)(hu:dX u=0)
  (hz:lifted g s z u b∈zeroLocus Ω P)
  (ht:read (lifted g s z u b) (pderiv 4 H)≠0)(hi:i≤136637):
  eval (lifted g s z u b) (includeRaw ((activeMotor H).num i)) =
   eval (lifted g s z u b) (includeRaw (activeMotor H).B)^i *
   Tuned.embed (Polynomial.hasseDeriv i (g z)):=by
 have hh (A:Raw) (h:includeRaw A∈P):read (lifted g s z u b) A=0:=
  by rw[read,RingHom.comp_apply,←aeval_eq_eval];exact hz _ h
 have hs:=(lift_input hu g s z b).stable p.free (hh _ p.main) (hh _ p.law) ht
 have hr:=sample72 (x:=lifted g s z u b) (y:=liftPoly (g z)) rfl (active_regular p.free) hs hi
 rw[liftPoly,Polynomial.hasseDeriv_map] at hr
 exact hr
end
end
section
open Koala73.Geometry MvPolynomial Flow Ruling Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical
variable{P:Ideal R}{Γ t:Finset K}{F:R}{i h:ℕ}{g:Decoders}{s:K}{c:Dual.Phase}
local notation "ι" => algebraMap (Polynomial L) BaseField
local notation "j" => algebraMap BaseField Ω
theorem nu4P(hp:Parent P false)(q:PlaneLaw P F i)
  (hx:planeX F<p7000)(hb:1≤planeB F)(hg:Geo.naf3 g s t h)
  (ht:Span72 h)(hs:Γ⊆t)(hz:On g s P Γ)(bad:Finset Ω):
  ∃u:BaseField,dX u=0∧j u∉bad∧ ∃Λ:Finset K,Λ⊆Γ ∧
   Γ.card≤Λ.card+550225*(planeX F)^2 ∧
   ∀z∈Λ, ∃b:Ω,lifted g s z u b∈zeroLocus Ω P:=by
 let ok:K→ Prop:=fun z=>aeval (point g s z) (fromJet (topS F))≠0
 let Λ:=Γ.filter ok
 let holes:=Λ.biUnion fun z=>(topPoly F (point g s z)).roots.toFinset
 obtain⟨u,hu,ha⟩:=constants (bad ∪ holes)
 refine⟨u,hu,fun h=>ha (mem_union_left _ h),Λ,filter_subset ..,?_,?_⟩
 · obtain⟨hn,hw,hx'⟩:=topS_clean q
   have hc:=nbe5 hg ht
    (show Γ.filter (fun z=> ¬ok z)⊆t from (filter_subset ..).trans hs)
    hn hw (fixed_jet _) (hx'.trans_lt hx) (fun z h=>not_ne_iff.mp (mem_filter.mp h).2)
   have hl:(Γ.filter fun z=> ¬ok z).card≤550225*(planeX F)^2:=by
    exact_mod_cast hc.trans (mul_le_mul_of_nonneg_left
     (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hx') _) (by norm_num))
   exact(card_filter_add_card_filter_not ok).symm.trans_le (Nat.add_le_add_left hl _)
 intro z h
 obtain⟨h',hm⟩:=mem_filter.mp h
 simp only[lifted_point]
 refine q.free_choice hp hb (hz z h') ?_
 intro he
 have ht':=(Polynomial.mem_roots (topPoly_ne (F:=F) (ξ:=point g s z) hm)).mpr he
 exact ha (mem_union_right _ (mem_biUnion.mpr ⟨z,h,Multiset.mem_toFinset.mpr ht'⟩))
end
section
open Koala73.Geometry MvPolynomial Flow Ruling Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{P:Ideal R}{Γ t:Finset K}{F:R}{i h:ℕ}{x:K→Fin 5→Ω}
variable{g:Decoders}{s:K}{c:Dual.Phase}{D:System}{M:ℚ}
local notation "B₁" => frame 1 1
section
theorem ni3j(hp:P.IsPrime)(hd:dim P=1)(hD:Good D)(ha:Ample D)
  (hg:Geo.naf3 g s t h)(ht:Span72 h)(hs:Γ⊆t)
  (hx:Agrees x g s Γ)(hz:∀z∈Γ,x z∈zeroLocus Ω P)
  (hm:mixed P [B₁]≤M)(hM:M<p7000):
  (Γ.card:ℚ)≤(550225*M)*mixed P [B₁]+mixed P [D]:=by
 have h₀:=one_price hp hd hD ha
 have h₁:=mixed_nonneg (proper1 (frame_good 1 1)) hd.le
 by_cases hu:Nonconstant P 0
 · obtain⟨f,hf,he,hl⟩:=pair_equation hp hd (Or.inl hu)
   have h₂:planeX (fromPair f)<p7000:=Nat.cast_lt (α:=ℚ) |>.mp (hl.trans_lt (hm.trans_lt hM))
   have hh:=nbe5 hg ht hs hf (pair_excludes f 2 le_rfl)
    ⟨pair_excludes f 3 Dp,pair_excludes f 4 Dp⟩ h₂ (fun z h=>by
     rw[pair_match hx h];exact hz z h _ he)
   apply hh.trans
   rw[mul_assoc 550225 M,sq]
   exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
    (mul_le_mul (hl.trans hm) hl (Nat.cast_nonneg _) (h₁.trans hm)) (by norm_num))
    ((by norm_num:(0:ℚ)≤1).trans h₀)
 obtain⟨a,hv⟩:=not_forall_not.mp hu
 have he (z) (h:z∈Γ):point g s z 0=a:=by
  have hh:=hz z h _ hv
  rw[map_sub,aeval_X,aeval_C,sub_eq_zero,Algebra.algebraMap_self_apply] at hh
  exact(show x z 0=point g s z 0 from congrFun (hx z h) 0).symm.trans hh
 obtain⟨r,B,V,Y₀,b,q,_⟩:=hg
 have hc:Γ.card≤1:=Finset.card_le_one.mpr fun z h y hy=>
  q.inj (hs h) (hs hy) (Tuned.embed_injective ((he z h).trans (he y hy).symm))
 exact(show(Γ.card:ℚ)≤1 by exact_mod_cast hc).trans
  (le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg (by norm_num) (h₁.trans hm)) h₁) h₀)
end
section
variable{L:List (Ideal R)}{A:System}{u:Ω}
section
theorem nl1W(hp:Parent P false)(hF:F∉P)(hL:Divisor P F 2 L)
  (hA:Good A)(hf:F∈A)(hD:Good D)(ha:Ample D)(hM:M<p7000)
  (hm:mixed P [A,S,B₁]≤M)
  (hk:∀J∈L,J.IsPrime→MvPolynomial.X 3-C u∉J)
  (hg:Geo.naf3 g s t h)(ht:Span72 h)(hs:Γ⊆t)
  (hx:Agrees x g s Γ)(hz:∀z∈Γ,x z∈zeroLocus Ω P)
  (hu:∀z∈Γ,x z 3=u)(he:∀z∈Γ,aeval (x z) F=0):
  (Γ.card:ℚ)≤550225*M^2+mixed P [A,S,D]:=by
 have hl:=(proper1 (frame_good 1 1)).cons S_good
 have hr:=(proper1 hD).cons S_good
 have hn:=(mixed_nonneg (hl.cons hA) hp.size.le).trans hm
 have hb:0≤550225*M:=mul_nonneg (by norm_num) hn
 refine le_trans ?_ (add_le_add (show 550225*M*mixed P [A,S,B₁]≤550225*M^2 by
  rw[sq,←mul_assoc];exact mul_le_mul_of_nonneg_left hm hb) (le_refl _))
 apply slice_list hp.prime hp.size hF hL hA hf hl rfl hr rfl hb hm hz he
 intro J hj hJ hd hm' Λ hs' hz'
 obtain⟨K',hk'⟩:=proper_cut (n:=1) hJ (hk J hj hJ) hd
 have hv (z) (h:z∈Λ):aeval (x z) (MvPolynomial.X 3-C u)=0:=by
  rw[map_sub,aeval_X,aeval_C,Algebra.algebraMap_self_apply,hu z (hs' h),sub_self]
 apply slice_list hJ hd (hk J hj hJ) hk' S_good (slicing_mem u)
  (proper1 (frame_good 1 1)) rfl (proper1 hD) rfl hb hm' hz' hv
 intro W _ hw hd' hh Λ' hΛ' he'
 exact ni3j hw hd' hD ha hg ht (hΛ'.trans (hs'.trans hs))
  (fun _ h=>hx _ (hs' (hΛ' h))) he' hh hM
end
section
variable{d:ℕ}{H:Raw}
variable{r:BaseField}{b:K→Ω}{Q:R}
local notation "j" => algebraMap BaseField Ω
section
theorem no4W(hp:Parent P false)(q:PlaneLaw P F d)(v:InGraph P F H)
  (hy:0<planeY F)(hb:0<planeB F)(hr:dX r=0)
  (hg:Geo.naf3 g s t h)(ht:Span72 h)(hs:Γ⊆t)
  (hz:∀z∈Γ,lifted g s z r (b z)∈zeroLocus Ω P)
  (h₀:∀z∈Γ,read (lifted g s z r (b z)) (pderiv 4 H)≠0)
  (h₁:∀z∈Γ,read (lifted g s z r (b z)) (Flow.slope H)≠0):
  (Γ.card:ℚ)≤66003^2*mixed P [S,screen F,screen F]:=by
 have ha (i:Fin 2):0<pins F i:=by
  fin_cases i
  · exact Nat.succ_pos _
  exact hb
 apply nep2 (κ₀:=66003) hp (screen_good F) (c:=j r) (fun _ _=>rfl) hz
 intro J hJ hd
 exact(graph_speed q v.lift hy).mass72 (κ₀:=66003) (fun i=> .inl (ha i)) hJ hd hg ht.high (Or.inl rfl) hs
  ((agrees g s r b Γ).inj72 hg hs) (fun z h i hi=>no0d v.graph hr (hz z h) (h₀ z h) hi) h₁
theorem nc55(hp:Parent P false)(hv:dim (planeIdeal P)=3)
  (q:PlaneLaw P F d)(v:InGraph P F H)(hy:0<planeY F)(hb:0<planeB F)
  (hM:2*planeX F*(planeB F:ℚ)<p7000)
  (hQ:Q∉P)(hL:Divisor P Q 2 L)(hf:Q∈testBox F)
  (hk:∀J∈L,J.IsPrime→MvPolynomial.X 3-C (j r)∉J)
  (hg:Geo.naf3 g s t h)(ht:Span72 h)(hs:Γ⊆t)
  (hz:∀z∈Γ,lifted g s z r (b z)∈zeroLocus Ω P)
  (he:∀z∈Γ,aeval (lifted g s z r (b z)) Q=0):
  (Γ.card:ℚ)≤550225*(2*planeX F*(planeB F:ℚ))^2+mixed P [S,screen F,screen F]:=by
 have hD:=screen_good F
 apply(nl1W hp hQ hL (test_good F) hf hD (screen_ample q hy hb) hM
  (test_weight hp hv q (graph_one hp q v hy)).le hk hg ht hs (agrees g s r b Γ) hz
  (fun _ _=>rfl) he).trans
 rw[three_swap hp.size S_good hD hD]
 exact add_le_add le_rfl (mixed_mono ((proper1 hD).cons S_good) hp.size.le (test_good F) hD (test_le q))
end
section
def nbO4(F:R)(P:Ideal R):=
 (66003^2+2)*mixed P [S,screen F,screen F]+2*550225*(2*planeX F*(planeB F:ℚ))^2
theorem nBD0(hp:Parent P false)(hv:dim (planeIdeal P)=3)
  (q:PlaneLaw P F d)(v:InGraph P F H)(hy:0<planeY F)(hb:0<planeB F)
  (hM:2*planeX F*(planeB F:ℚ)<p7000)
  (hg:Geo.naf3 g s t h)(ht:Span72 h)(hs:Γ⊆t)(hz:On g s P Γ):
  (Γ.card:ℚ)≤nbO4 F P+550225*(planeX F:ℚ)^2:=by
 have hx:=hy.trans_le q.xy
 have h':2*planeX F*planeB F<p7000:=by exact_mod_cast hM
 have hl:=(Nat.le_mul_of_pos_left (planeB F) (show 0<2*planeX F by omega)).trans_lt h'
 have hl':=(Nat.le_mul_of_pos_right _ hb).trans_lt h'
 have hQ:=pure_last q v hb hl
 obtain⟨L₁,hL₁⟩:=proper_cut (n:=2) hp.prime hQ hp.size
 obtain⟨L₂,hL₂⟩:=proper_cut (n:=2) hp.prime v.graph.live hp.size
 obtain⟨bad,hbad⟩:=choose_slice (L₁++L₂)
 obtain⟨u,hu,hu',Λ,hl₀,hc,hζ⟩:=nu4P hp q (by omega) hb hg ht hs hz bad
 choose! b hb' using hζ
 let p z:=read (lifted g s z u (b z)) (pderiv 4 H)=0
 let e z:=read (lifted g s z u (b z)) (Flow.slope H)=0
 let Λ':=Λ.filter fun z=> ¬p z
 let E₁:=Λ.filter p
 let E₂:=Λ'.filter e
 let U:=Λ'.filter fun z=> ¬e z
 have ha:E₁⊆Λ:=filter_subset _ _
 have hk:Λ'⊆Λ:=filter_subset _ _
 have ha':E₂⊆Λ':=filter_subset _ _
 have he:U⊆Λ':=filter_subset _ _
 have hs':=hl₀.trans hs
 have hh₁:=nc55 hp hv q v hy hb hM hQ hL₁ (test_partial q v.lift 4)
  (fun J hj=>hbad (j u) hu' J (List.mem_append_left L₂ hj))
  hg ht (ha.trans hs') (b:=b) (fun z h=>hb' z (ha h)) (by
   intro z h;rw[aeval_eq_eval];exact(mem_filter.mp h).2)
 have hh₂:=nc55 hp hv q v hy hb hM v.graph.live hL₂ (test_slope q v.lift)
  (fun J hj=>hbad (j u) hu' J (List.mem_append_right L₁ hj))
  hg ht (ha'.trans (hk.trans hs')) (b:=b) (fun z h=>hb' z (hk (ha' h))) (by
   intro z h;rw[aeval_eq_eval];exact(mem_filter.mp h).2)
 have hm:=no4W hp q v hy hb hu hg ht (he.trans (hk.trans hs')) (b:=b)
  (fun z h=>hb' z (hk (he h))) (fun _ h=>(mem_filter.mp (he h)).2) (fun _ h=>(mem_filter.mp h).2)
 have h₁:(Λ.card:ℚ)=E₁.card+(Λ'.card:ℚ):=by
  exact_mod_cast (card_filter_add_card_filter_not p).symm
 have h₂:(Λ'.card:ℚ)=E₂.card+(U.card:ℚ):=by
  exact_mod_cast (card_filter_add_card_filter_not e).symm
 have h₃:(Γ.card:ℚ)≤Λ.card+550225*(planeX F:ℚ)^2:=by exact_mod_cast hc
 unfold nbO4
 linarith only[h₁,h₂,h₃,hh₁,hh₂,hm]
end
end
end
end
end Iris71.Geo.Pin
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
/- IrisPinClear -/
section
namespace Iris71.Geo.Pin
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→ Sheet}{cv:κ→ Curve}
variable{axis:Bool}
theorem nu4Q(hp:Parent P false)(hv:dim (planeIdeal P)=3)
  (q:PlaneLaw P F d)(v:InGraph P F H)
  (hy:planeY F=1)(hx:planeX F≤5)(hb:(planeB F:ℚ)≤15907):
  nbO4 F P≤4400000000000*degreeI P:=by
 have hG:=G_cap_tight hp q v hy hx
 have h₁:=plane_base hp hv q
  -- Here the graph has degree one. Keep the exact second depth in
  -- the diagonal identity to preserve its linear dependence on depthM.
 have hn:depthN P=1:=by rw[depth_value q,graph_one hp q v hy.ge,hy];norm_num
 have hm:depthM P≤71/10:=by
  have he:=graph_fee hp.size
  rw[hn] at he
  norm_num[Plane.fee,θ] at he
  linarith only[he,hG]
 have ht:(planeX F:ℚ)≤5:=by exact_mod_cast hx
 have h₂:=pair_diagonal hp q.xy (pins F)
 rw[hy,hn,show pins F 1=planeB F from rfl] at h₂
 have hi:=changeI hp
 have hX:=changeX_nn hp.size
 have hY:=changeY_nn hp.size
 have hbX:=changeX_bound hp hv q
 have hw:=mul_le_mul_of_nonneg_right ht hX
 have hmB:=mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℚ) (planeB F))
 have hxB:=mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℚ) (planeB F))
 have h₃:(2*planeX F*(planeB F:ℚ))^2≤100*(15907*planeB F):=by
  have hu:2*planeX F*(planeB F:ℚ)≤10*planeB F:=by
   apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
   exact_mod_cast (show 2*planeX F≤10 by omega)
  linarith only[pow_le_pow_left₀ (by positivity) hu 2,
   mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (planeB F))]
 unfold nbO4 screen
 rw[hy]
 norm_num[Plane.a,Link.c,θ] at h₁ h₂ hi
 linarith only[h₁,h₂,h₃,hi,hX,hY,hbX,hw,hmB,hxB]
end Iris71.Geo.Pin
end
namespace Iris71.Geo.Ruling.Tuned
section
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
section
variable{σ:Type} [Finite σ]
local notation "A" => MvPolynomial σ Ω
variable{x:K→σ→Ω}{P J:Ideal (MvPolynomial σ Ω)}
variable{n h:ℕ}{B:MvPolynomial σ Ω}{G:ℕ→MvPolynomial σ Ω}{t u:Finset K}
variable{D:Submodule Ω (MvPolynomial σ Ω)}{s:K}{g:Decoders}
theorem Ladder.totalTight(q:Ladder P D B G)
  (hg:Agreement g s t h)(hd:h≤1801)(hs:u⊆t)
  (hc:Reads x g u B G 136637)(hb:∀z∈u,eval (x z) B≠0)
  (hi:Set.InjOn x ↑u)(hp:J.IsPrime)(hle:P≤J)(hdim:dim J=n)
  (hon:∀z∈u,x z∈zeroLocus Ω J):
  (u.card:ℚ)≤65000^n*mixed J (List.replicate n D):=by
 refine le_trans ?_ (q.mass_boundTight hg hd hs hc hb hi hp hle hdim)
 calc
  (u.card:ℚ)= ∑_z∈u,(1:ℚ):=by simp
  _≤ mass x u n J:=Finset.sum_le_sum (fun z hz=>probe_lower hp hdim (hon z hz))
end
section
variable{σ ι:Type} [Fintype σ][Fintype ι]
local notation "A" => MvPolynomial σ Ω
variable{P J:Ideal (MvPolynomial σ Ω)}{B U:MvPolynomial σ Ω}
variable{G:ℕ→MvPolynomial σ Ω}{d w n h:ℕ}
variable{a:ι→ℕ}{E:(Fin 3 ⊕ ι) ≃ σ}
variable{x:K→σ→Ω}{t u:Finset K}{s:K}{g:Decoders}
theorem Coverage.priceTight(q:Coverage P E d w a)(hw:w≤d)
  (hB:B∈tile E d w a 1)(hG:∀l≤136637,G l∈tile E d w a (5+l))
  (hg:Agreement g s t h)(hd:h≤1801)(hs:u⊆t)
  (hc:Reads x g u B G 136637)(hb:∀z∈u,eval (x z) B≠0)
  (hi:Set.InjOn x ↑u)(hp:J.IsPrime)(hle:P≤J)(hdim:dim J=n)
  (hon:∀z∈u,x z∈zeroLocus Ω J):
  (u.card:ℚ)≤65000^n*mixed J (List.replicate n (tile E d w a 2)):=
 (q.ladder hw hB hG).totalTight hg hd hs hc hb hi hp hle hdim hon
end
end
section
open Koala73.Geometry MvPolynomial Finset Flow Atlas71
open Atlas71.Multi (mixed)
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable{H:Raw}{d w n h:ℕ}{M:Motor}
variable{J:Ideal JetRing}{g:Decoders}{s:K}{t Γ:Finset K}{F:R}
theorem jet_priceTight(q:Speed M d w ![0,0])(hp:J.IsPrime)(hn:dim J=n)
  (hg:Agreement g s t h)(hh:h≤1801)(hs:Γ⊆t)
  (hon:∀z∈Γ,jets g s z∈zeroLocus Ω J)
  (hc:Reads (point g s) g Γ (includeRaw M.B) (fun i=>includeRaw (M.num i)) 136637)
  (hb:∀z∈Γ,eval (point g s z) (includeRaw M.B)≠0):
  (Γ.card:ℚ)≤65000^n*mixed J (List.replicate n (tile threeSlots d w (fun _=>0) 2)):=by
 obtain⟨A,hA,ha⟩:=pull_jet q.tile_B
 choose G hG hg' using fun i=>pull_jet (q.tile_G i)
 have he:Coverage J threeSlots d w (fun _=>0):=
  Coverage.of_coordinates q.positive (q.positive.trans q.range) (fun i=>Fin.elim0 i)
 refine he.priceTight q.range hA (fun i _=>hG i) hg hh hs ?_ ?_
  (jets_inj hg hs) hp le_rfl hn hon
 · intro z hz i hi
   rw[jets_eval,jets_eval,hg',ha];exact hc z hz i hi
 intro z hz
 rw[jets_eval,ha];exact hb z hz
theorem static_priceTight(hw:1≤w)(hd:w≤d)
  (hF:includeRaw H∈boxSpace slots Ω d w ![0,0])(hp:J.IsPrime)(hn:dim J=n)
  (hg:Agreement g s t h)(hh:h≤1801)(hs:Γ⊆t)
  (hon:∀z∈Γ,jets g s z∈zeroLocus Ω J)
  (hz:∀z∈Γ,aeval (point g s z) (includeRaw H)=0)
  (hb:∀z∈Γ,aeval (point g s z) (pderiv 2 (includeRaw H))≠0):
  (Γ.card:ℚ)≤65000^n *
   mixed J (List.replicate n (tile threeSlots (2*d) (2*w) (fun _=>0) 2)):=by
 have he:∀z∈Γ,eval (point g s z) (includeRaw (implicitMotor H).B)≠0:=
  fun z hz=>(implicit_sep _).mpr (hb z hz)
 have hq:=implicit_speed (bound_raw.mpr hF) hw hd
 have h₂:(fun i=>2*(![0,0]:Fin 2→ℕ) i)= ![0,0]:=by
  ext i;fin_cases i<;>simp
 rw[h₂] at hq
 exact jet_priceTight hq hp hn hg hh hs hon (nbs1 hz he) he
end
end Iris71.Geo.Ruling.Tuned
section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable{H:Raw}{f:JetRing}{g:Decoders}{s:K}{t Γ:Finset K}
variable{J:Ideal JetRing}{d w h:ℕ}
variable{c:Phase}{P:Ideal R}{i j:ℕ}
namespace Tuned
variable{κ₀:ℕ}
def na1H(κ₀:ℕ):ℚ:=(4*(2*(κ₀:ℚ))^2+400520)/Dual.V^2
theorem not6(hκ:κ₀=66003∨κ₀=65000){b x y u v:ℚ}
  (hb:1≤b)(he:Link.c θ*b≤x)
  (hk:y≤16*x^3/Dual.V^2)
  (hi:u≤66004/4*y+b^2)(hj:v≤(κ₀:ℚ)^2*y):
  u+v≤na1H κ₀*x^3:=by
 have hh:=pow_le_pow_left₀ (mul_nonneg (Link.c_pos Dual.slope).le
  (zero_le_one.trans hb)) he 3
 have hx:b^2≤b^3:=by nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg b)]
 rcases hκ with rfl|rfl<;>norm_num[na1H,Link.c,θ,Dual.V] at hh hk hi hj ⊢ <;>
  linarith only[hi,hj,hk,hh,hx,sq_nonneg b]
theorem nuB7(hκ:κ₀=66003∨κ₀=65000∧h≤1801)(he:includeRaw H=fromJet f)
  (hp:J.IsPrime)(hd:dim J=2)(hq:J=Ideal.span {f})
  (hw:0<degreeOf 2 f)(hl:staticFee slots (fromJet f)≤247000)
  (pk:Agreement g s t h)(hh:h≤5566)(hs:Γ⊆t)
  (hz:∀z∈Γ,aeval (point g s z) (fromJet f)=0):
  (Γ.card:ℚ)≤na1H κ₀*staticFee slots (fromJet f)^3:=by
 let test z:=aeval (point g s z) (pderiv 2 (includeRaw H))=0
 let U:=Γ.filter test
 let W:=Γ.filter fun z=> ¬test z
 have hU:U⊆Γ:=filter_subset _ _
 have hW:W⊆Γ:=filter_subset _ _
 have hon (z:K) (hm:z∈Γ):jets g s z∈zeroLocus Ω J:=by
  intro p h
  rw[hq,Ideal.mem_span_singleton] at h
  obtain⟨r,rfl⟩:=h
  rw[map_mul,←partials_eval,hz z hm,zero_mul]
 have hw':=depth_live hw
 have he':depth f≤extent f:=le_max_right ..
 have hc:=static_limit hl
 have hn:=partial_free hw hc
 have hl₀:=singular_price hw' he' he (static_bound he) hp hd hq (hq.symm ▸ hn) hc
  pk hh (hU.trans hs) (fun z h=>hon z (hU h)) (fun z h=>(mem_filter.mp h).2)
 have hl₁:(W.card:ℚ)≤(κ₀:ℚ)^2*mixed J [stage (extent f) (depth f),stage (extent f) (depth f)]:=by
  rcases hκ with rfl|⟨rfl,hr⟩
  · exact static_price hw' he' (bound_raw.mp (static_bound he)) hp hd pk hh (hW.trans hs)
     (fun z h=>hon z (hW h)) (fun z h=>by rw[he,hz z (hW h)])
     (fun z h=>(mem_filter.mp h).2)
  exact static_priceTight hw' he' (bound_raw.mp (static_bound he)) hp hd pk hr (hW.trans hs)
    (fun z h=>hon z (hW h)) (fun z h=>by rw[he,hz z (hW h)])
    (fun z h=>(mem_filter.mp h).2)
 have hk:=large_stage hw
 rw[←hq] at hk
 have hb:(1:ℚ)≤f.totalDegree:=by
  exact_mod_cast (show 1≤f.totalDegree from hw.trans_le (degreeOf_le_totalDegree ..))
 refine le_trans (le_of_eq ?_) (not6 (hκ.imp_right And.left) hb (static_width_bound f) hk hl₀ hl₁)
 exact_mod_cast (card_filter_add_card_filter_not test).symm
theorem not7(hκ:κ₀=66003∨κ₀=65000∧h≤1801)(hp:Parent P false)(q:JetLaw P f i j)(he:includeRaw H=fromJet f)
  (hw:0<degreeOf 2 f)(hl:staticFee slots (fromJet f)≤247000)
  (pk:Agreement g s t h)(hh:h≤5566)(hs:Γ⊆t)
  (hz:On g s P Γ):
  (Γ.card:ℚ)≤na1H κ₀*staticFee slots (fromJet f)^3:=
 nuB7 hκ he (hp.prime.comap fromJet) (show dim (jetIdeal P)=2 from hp.jets)
  q.equation hw hl pk hh hs (fun z h=>hz z h _ q.mem)
end Tuned
end Iris71.Geo.Ruling
end
end
end
/- IrisLinkSleep -/
section
namespace Iris71.Dual
open Link Plane Census
open Iris71.Geo.Ruling.Tuned
open Iris71.Certificate.Corridor.Auction
def Entry.na5y(z:Entry):=4*Lines.A*(z.J-z.G/2)
structure Loose72(z:Entry):Prop where
 degree:0≤z.G
 samples:0≤z.N
 reverseHalf:z.G/2≤z.J
theorem Loose72.R_nn{z:Entry}(h:Loose72 z):0≤z.na5y:=
 mul_nonneg (by norm_num[Lines.A]) (sub_nonneg.mpr h.reverseHalf)
variable{κ₀ t:ℕ}
def nb6r(κ₀ t:ℕ):Prop:=κ₀=66003∧t=150241∨κ₀=65000∧t=149729
def nb6m(κ₀:ℕ)(P:Phase)(z:Entry):Prop:=
 ∃M:ℚ,0≤M∧z.N*scale≤(p+1)*z.na5y*z.G/c θ+M ∧
  M^4*reciprocal (P.L₂*z.G)^3 ≤
   na1H κ₀*((p+1)*z.G^2*z.na5y/a θ)^3
variable{P:Phase}{z:Entry}{g h x y:ℚ}
theorem nk1i(hg:0≤g)(hh:0≤h):
  (p+1)*(4*Lines.A*h)*g/c θ≤val 560653*g*h*scale:=by
 have h₀:(p+1)*(4*Lines.A)/c θ≤val 560653*scale:=by
  norm_num[p,Lines.A,c,θ,val,unit,Certificate.rat,scale]
 simp only[div_eq_mul_inv] at h₀ ⊢
 linarith only[mul_le_mul_of_nonneg_right h₀ (mul_nonneg hg hh)]
theorem nk1j(cost:nb6r κ₀ t)(g:ℚ)(hh:0≤h):
  na1H κ₀*((p+1)*g^2*(4*Lines.A*h)/a θ)^3 ≤
   (val t*scale)^4*(g^2*h)^3:=by
 have h₀:na1H κ₀*((p+1)*(4*Lines.A)/a θ)^3≤(val t*scale)^4:=by
  rcases cost with ⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>norm_num[na1H,V,p,Lines.A,a,θ,val,unit,Certificate.rat,scale]
 simp only[div_eq_mul_inv] at h₀ ⊢
 linarith only[mul_le_mul_of_nonneg_right h₀ (pow_nonneg (mul_nonneg (sq_nonneg g) hh) 3)]
theorem nb6m.price{b:Tariff}(h:nb6m κ₀ b.phase z)
  (hc:Loose72 z)(cost:nb6r κ₀ b.tax.d₂)(he:b.tax.d₁=560653):
  b.Sleeping z:=by
 obtain⟨M,hm,hN,hM⟩:=h
 intro x hx y hy hu v hv hv'
 rw[he]
 have h₀:=sub_nonneg.mpr hc.reverseHalf
 have hx':=hc.degree.trans hx
 have hy':=h₀.trans hy
 have h₁:=mul_le_mul hx hy h₀ hx'
 have h₂:=mul_le_mul (pow_le_pow_left₀ hc.degree hx 2) hy h₀ (sq_nonneg x)
 have h₃:=hM.trans (nk1j cost z.G h₀)
 have h₄:=reciprocal_anti (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg b.tax.L₂))
 have h₅:=(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le h₄ 3) (pow_nonneg hm 4)).trans h₃
 have h₆:=h₅.trans (mul_le_mul_of_nonneg_left
  (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) h₀) h₂ 3) (by positivity))
 rw[div_pow] at hv'
 have h₇:=(div_le_iff₀ (pow_pos hu 3)).mp hv'
 have hv₀:=val_nn b.tax.d₂
 have hs:=scale_pos
 have h₈:M≤val b.tax.d₂*v*scale:=by
  by_contra! hlt
  have h₉:=pow_lt_pow_left₀ hlt (by positivity) (show 4≠(0:ℕ) by decide)
  linarith only[h₆,mul_le_mul_of_nonneg_left h₇ (show 0≤(val b.tax.d₂*scale)^4 by positivity),
   mul_lt_mul_of_pos_right h₉ (pow_pos hu 3)]
 apply le_of_mul_le_mul_right _ hs
 unfold Entry.na5y at hN
 linarith only[hN,nk1i hc.degree h₀,h₈,
  mul_le_mul_of_nonneg_left h₁ (mul_nonneg (val_nn 560653) hs.le)]
end Iris71.Dual
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
section
open K1_14 (L liftPoly)
open MvPolynomial
variable{P:Ideal R}{F:R}{H:Raw}{x y a d:ℕ}
/- IrisEchoDues -/
section
open Module Submodule
variable{κ₀:ℕ}
structure Dues(κ₀:ℕ) (c:Phase) (z:Entry) (u v r:ℚ):Prop where
 rate:r≤z.G
 static:0≤v
 order:0≤u
 product:z.na5y=u*v
 cubic:z.N*Census.scale≤Tuned.na1H κ₀*v^3
 trimmed:v<11→z.N≤16/10000*v^3
 incidence:reciprocal (c.L₂*z.G) *
  (z.N*Census.scale-(Census.p+1)*z.G*z.na5y/Link.c θ)≤(Census.p+1)*z.G*r*u/Plane.a θ
theorem Dues.bill{r:ℚ}{c:Phase}{z:Entry}{u v:ℚ}(q:Dues κ₀ c z u v r)
  (hc:Loose72 z):nb6m κ₀ c z:=by
 let L:=(Census.p+1)*z.G*z.na5y/Link.c θ
 let M:=max 0 (z.N*Census.scale-L)
 have hm:0≤M:=le_max_left _ _
 have hr:=hc.R_nn
 have hg:=hc.degree
 have hh:=Census.p_pos
 have ha:=Link.c_pos Dual.slope
 have h₀:0≤L:=by unfold L;positivity
 have hv:=q.static
 have hu:=q.order
 have hc':0≤Tuned.na1H κ₀:=by unfold Tuned.na1H V;positivity
 have h₁:M≤Tuned.na1H κ₀*v^3:=max_le (by positivity)
  ((sub_le_self _ h₀).trans q.cubic)
 have h₂:M*reciprocal (c.L₂*z.G)≤(Census.p+1)*z.G^2*u/Plane.a θ:=by
  have hp:=Dual.slope.ap
  rw[mul_comm]
  rcases le_total (z.N*Census.scale-L) 0 with he|he
  · rw[show M=0 from max_eq_left he,mul_zero]
    positivity
  rw[show M=_ from max_eq_right he]
  apply q.incidence.trans
  rw[sq,←mul_assoc (Census.p+1)]
  exact div_le_div_of_nonneg_right
   (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q.rate (by positivity)) hu) hp.le
 refine⟨M,hm,?_,?_⟩
 · rw[show(Census.p+1)*z.na5y*z.G/Link.c θ=L from by unfold L;ring]
   exact(sub_le_iff_le_add'.mp (le_max_right _ _))
 have h₃:=mul_le_mul h₁
  (pow_le_pow_left₀ (mul_nonneg hm (reciprocal_nn _)) h₂ 3)
  (pow_nonneg (mul_nonneg hm (reciprocal_nn _)) 3) (by positivity)
 rw[q.product]
 convert h₃ using 1<;>ring
end
/- IrisEchoPolynomial -/
section
def cap(t v:ℚ):=(65/10000)*t*v+(264/10000)*t
theorem cap_pos{t:ℚ}(ht:0<t)(v:ℚ)(hv:0≤v):0<cap t v:=by
 unfold cap
 positivity
theorem cap_mono{t t' v:ℚ}(hv:0≤v)(ht:0≤t)(h:t≤t'):
  cap t v≤cap t' v:=by
 exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) hv)
  (mul_le_mul_of_nonneg_left h (by norm_num))
def Balance(l t:ℚ):= ∀v:ℚ,0≤v →
 16/10000*v^3*(cap t v-303/10000*v)≤303/10000*l/2*cap t v
theorem balance_small:Balance (1) (5/2):=by
 intro v hv
 unfold cap
 apply sub_nonneg.mp
 rw[show 303/10000*(1:ℚ)/2*(65/10000*(5/2)*v+264/10000*(5/2)) -
   16/10000*v^3*(65/10000*(5/2)*v+264/10000*(5/2)-303/10000*v) =
   (v-327/100)^2*(281/12500000*v^2+25887/625000000*v+3813147/125000000000)+
   17499921/6250000000000*v+842139004437/1250000000000000 by ring]
 positivity
theorem balance_big:Balance (5/2) (3):=by
 intro v hv
 unfold cap
 apply sub_nonneg.mp
 rw[show 303/10000*(5/2:ℚ)/2*(65/10000*(3)*v+264/10000*(3)) -
   16/10000*v^3*(65/10000*(3)*v+264/10000*(3)-303/10000*v) =
   (v-509/100)^2*(27/1562500*v^2+3843/78125000*v+829161/15625000000)+
   27172953/6250000000000*v+253883263959/156250000000000 by ring]
 positivity
theorem Balance.tally{l t v N h G:ℚ}(b:Balance l t)
  (hl:0<l)(hl':l≤G)(ht:G≤t)
  (hv:0≤v)(hn:0≤N)(hh:0≤h)
  (hc:N≤16/10000*v^3)(hu:N*v≤cap G v*h):
  N≤303/10000*(h+G/2):=by
 have h₁:=hu.trans (mul_le_mul_of_nonneg_right (cap_mono hv (hl.le.trans hl') ht) hh)
 have h₂:=cap_pos (hl.trans_le (hl'.trans ht)) v hv
 by_contra! h₃
 have h₄:303/10000*l/2*cap t v<N*(cap t v-303/10000*v):=by
  linarith only[h₁,mul_lt_mul_of_pos_right h₃ h₂,mul_le_mul_of_nonneg_right hl' h₂.le]
 have h₅:0≤cap t v-303/10000*v:=by
  by_contra! h₆
  exact(not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hn h₆.le))
   ((show 0<303/10000*l/2*cap t v by positivity).trans h₄)
 exact(not_lt_of_ge ((mul_le_mul_of_nonneg_right hc h₅).trans (b v hv))) h₄
end
end
/- IrisEchoSmall -/
section
variable{κ₀:ℕ}{c:Phase}{z:Entry}{u v:ℚ}
variable{r:ℚ}
theorem Dues.compressed(b:Dues κ₀ c z u v r)(hc:Loose72 z)(hl:c.L₂≤276686)
  (hg:z.G≤3)(hr:r≤232/100):z.N*v≤cap z.G v*(z.J-z.G/2):=by
 have h₁:reciprocal (c.L₂*z.G)=10/89:=by
  apply le_antisymm (min_le_left _ _)
  apply le_trans _ (reciprocal_anti (mul_le_mul
   (show(c.L₂:ℚ)≤276686 by exact_mod_cast hl) hg hc.degree (by norm_num)))
  norm_num[reciprocal,min_def,max_def]
 have h₂:=mul_le_mul_of_nonneg_right b.incidence b.static
 rw[div_mul_eq_mul_div,mul_assoc _ u v,←b.product,h₁] at h₂
 let h:=z.J-z.G/2
 have h₃:0≤h:=sub_nonneg.mpr hc.reverseHalf
 have h₄:z.na5y=4*Certificate.Corridor.Auction.Lines.A*h:=rfl
 rw[h₄] at h₂
 change z.N*v≤cap z.G v*h
 norm_num[Census.scale,Census.p,Certificate.Corridor.Auction.Lines.A,θ,Link.c,Plane.a,cap] at h₂ ⊢
 linarith only[h₂,mul_nonneg hc.degree h₃,
  mul_le_mul_of_nonneg_right hr (mul_nonneg hc.degree h₃),
  mul_nonneg (mul_nonneg hc.degree b.static) h₃]
theorem Dues.low(b:Dues κ₀ c z u v r)(hc:Loose72 z)(hl:c.L₂≤276686)
  (h₁:1≤z.G)(hg:z.G≤3)(hr:r≤232/100):z.N≤val 3030000*z.J:=by
 have hn:=b.compressed hc hl hg hr
 have h₂:=sub_nonneg.mpr hc.reverseHalf
 by_cases hv:11≤v
 · have hcap:cap 3 v≤303/10000*v:=by
    unfold cap
    linarith only[hv]
   have ht:=(cap_mono b.static hc.degree hg).trans hcap
   have hu:=hn.trans (mul_le_mul_of_nonneg_right ht h₂)
   have hv':0<v:=by linarith only[hv]
   apply le_of_mul_le_mul_right _ hv'
   norm_num[val,unit,Certificate.rat]
   linarith only[hu,mul_nonneg hc.degree b.static]
 have h₃:=b.trimmed (lt_of_not_ge hv)
 rw[show val 3030000=303/10000 by norm_num[val,unit,Certificate.rat],
  show z.J=z.J-z.G/2+z.G/2 by ring]
 rcases le_total z.G (5/2) with h|h
 · exact balance_small.tally (by norm_num) h₁ h b.static hc.samples h₂ h₃ hn
 exact balance_big.tally (by norm_num) h hg b.static hc.samples h₂ h₃ hn
end
end Iris71.Geo.Echo
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable{K ι τ σ κ:Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable{A D:Submodule K (MvPolynomial ι K)}{B E:Submodule K (MvPolynomial τ K)}
variable{P:Ideal (MvPolynomial ι K)}{Q:Ideal (MvPolynomial τ K)}
variable{l:List (Submodule K (MvPolynomial ι K))}{r:List (Submodule K (MvPolynomial τ K))}
variable{n m k j:ℕ}
open Iris71.Geo.Ruling
variable{f:MvPolynomial ι K}{x:ι→K}
variable{S:List (Ideal (MvPolynomial ι K))}{l₀:List (MvPolynomial ι K)}
variable[Finite ι][Infinite K]
/- AtlasSlicesCut71 -/
section
theorem map_sum_bound{T:Type}{f g:T→ℚ}{t:List T}
  (h:∀i∈t,f i≤g i):(t.map f).sum≤(t.map g).sum:=by
 induction t with
 | nil=>exact le_rfl
 | cons a l ih=>
  rw[List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
  exact add_le_add (h a (.head _)) (ih fun i hi=>h i (.tail _ hi))
theorem sliced(hp:P.IsPrime)(hd:dim P=n+l₀.length):∃S,Sliced P n l₀ S:=by
 induction l₀ generalizing n P with
 | nil=>
  refine⟨[P],?_,?_,?_⟩
  · intro J h
    obtain rfl:=List.mem_singleton.mp h
    exact⟨hp,le_rfl,hd,by simp⟩
  · intro x hx _
    exact .inl ⟨P,.head _,hx⟩
  · intro r _ _
    simp
 | cons f l ih=>
  have he:dim P=n+l.length+1:=by simpa[Nat.add_assoc] using hd
  by_cases hh:f∈P
  · obtain⟨C,hC⟩:=ih (n:=n+1) hp (by omega)
    refine⟨[],by simp,?_,?_⟩
    · intro x hx hz
      right
      rcases hC.covers x hx (fun g hg=>hz g (.tail _ hg)) with ⟨J,hj,hxj⟩|⟨J,hj,hl,hdj,hm,hxj⟩
      · obtain⟨hj',hl,hdj,hm⟩:=hC.has J hj
        exact⟨J,hj',hl,by omega,by simpa only[List.forall_mem_cons] using And.intro (hl hh) hm,hxj⟩
      · exact⟨J,hj,hl,by omega,by simpa only[List.forall_mem_cons] using And.intro (hl hh) hm,hxj⟩
    · intro r hr h
      exact mixed_nonneg (proper_append (proper_varied _) hr) (by simp only[hd,List.length_append,List.length_map,h];omega)
  obtain⟨C,hC⟩:=proper_cut hp hh he
  have hex:∀J, ∃S,J∈C→ Sliced J n l S:=by
   intro J
   by_cases hj:J∈C
   · obtain⟨h0,_,_,h1⟩:=hC.has J hj
     obtain⟨S,hS⟩:=ih h0 h1
     exact⟨S,fun _=>hS⟩
   · exact⟨[],fun h=>(hj h).elim⟩
  choose F hF using hex
  refine⟨C.flatMap F,?_,?_,?_⟩
  · intro J hJ
    obtain⟨M,hm,h⟩:=List.mem_flatMap.mp hJ
    obtain⟨_,hl,hf,_⟩:=hC.has M hm
    obtain⟨hj,hl',hdj,hg⟩:=(hF M hm).has J h
    exact⟨hj,hl.trans hl',hdj,by simpa only[List.forall_mem_cons] using And.intro (hl' hf) hg⟩
  · intro x hx hz
    obtain⟨M,hm,hx'⟩:=through hp he hC hx (hz f (.head _))
    obtain⟨_,hl,hf,_⟩:=hC.has M hm
    rcases (hF M hm).covers x hx' (fun g hg=>hz g (.tail _ hg)) with ⟨J,hj,hxj⟩|⟨J,hj,hl',hdj,hg,hxj⟩
    · exact .inl ⟨J,List.mem_flatMap.mpr ⟨M,hm,hj⟩,hxj⟩
    · exact .inr ⟨J,hj,hl.trans hl',hdj,by
       simpa only[List.forall_mem_cons] using And.intro (hl' hf) hg,hxj⟩
  · intro r hr h
    rw[flat_sum]
    refine le_trans ?_ (hC.globals (l.map (varied K) ++ r) (varied K f)
     (proper_append (proper_varied _) hr) (by simp[h,Nat.add_comm]) (varied_good _)
      (Submodule.subset_span (by simp)))
    exact map_sum_bound fun J hj=>(hF J hj).bound r hr h
end
section
local notation "Z₁" => MvPolynomial (ι ⊕ ι) K
variable{J:Ideal (MvPolynomial (ι ⊕ ι) K)}{Q₁:Ideal (MvPolynomial ι K)}
variable{C:List (Ideal (MvPolynomial (ι ⊕ ι) K))}
variable{v:List ι} [IsAlgClosed K]
/- AtlasIdentify71 -/
section
def eqn(K:Type)[Field K](i:ι):MvPolynomial (ι ⊕ ι) K:=
 lmap K ι ι («X» i) - rmap K ι ι («X» i)
def base(J:Ideal Z₁):=J.comap (lmap K ι ι)
def collapse(K ι:Type)[Field K]:
  MvPolynomial (ι ⊕ ι) K →ₐ[K] MvPolynomial ι K:=rename (Sum.elim id id)
theorem values_eq(h:∀i,eqn K i∈J)(y:pts J):
  y.val=Sum.elim (y.val ∘ Sum.inl) (y.val ∘ Sum.inl):=by
 funext i
 cases i with
 | inl i=>rfl
 | inr i=>
  have e:=y.property _ (h i)
  simpa[eqn,lmap,rmap,sub_eq_zero] using (sub_eq_zero.mp
   (show y.val (Sum.inl i)-y.val (Sum.inr i)=0 by simpa[eqn,lmap,rmap] using e)).symm
theorem base_dim(hj:J.IsPrime)(h:∀i,eqn K i∈J):dim (base J)=dim J:=by
 have he:(base J).comap (collapse K ι)=J:=by
  ext f
  change lmap K ι ι (collapse K ι f)∈J↔f∈J
  rw[←vanish hj,←vanish hj]
  apply forall_congr'
  intro y
  rw[lmap,collapse,aeval_rename,aeval_rename]
  have hh:y.val ∘ Sum.inl ∘ (Sum.elim id id:ι ⊕ ι→ι)=y.val:=by
   conv=>rhs;rw[values_eq h y]
   ext i
   cases i<;>rfl
  rw[Function.comp_assoc,hh]
 exact le_antisymm (dim_pullback _ hj) (by
  conv=>lhs;rw[←he]
  exact dim_pullback _ (hj.comap _))
theorem base_contains(hj:J.IsPrime)(hl:outer P Q₁≤J)(h:∀i,eqn K i∈J):
  P≤base J∧Q₁≤base J:=by
 constructor
 · intro f hf
   apply hl
   exact outer_mem.mpr fun x y=>by rw[lmap,aeval_rename];exact x.property f hf
 intro f hf
 have hr:rmap K ι ι f∈J:=hl (outer_mem.mpr fun x y=>by
  rw[rmap,aeval_rename];exact y.property f hf)
 apply(vanish hj).mp
 intro y
 have he:=y.property _ hr
 rw[lmap,aeval_rename]
 rw[values_eq h y,rmap,aeval_rename] at he
 exact he
theorem base_point(hx:Sum.elim x x∈zeroLocus K J):x∈zeroLocus K (base J):=by
 intro f hf
 have he:=hx (lmap K ι ι f) hf
 rw[lmap,aeval_rename] at he
 exact he
end
/- AtlasShared71 -/
section
theorem base_price(hj:J.IsPrime)(h:∀i,eqn K i∈J)
  (ha:Good A)(hd:dim J=1):
  mixed (base J) [A]≤ mixed J [west ι A]:=by
 letI:=Fintype.ofFinite ι
 have he:=base_dim hj h
 obtain⟨d,hd',hm⟩:=projection_degree hj (lmap K ι ι) he.symm
 have hn:ProperList [A]:=by simpa[ProperList] using ha
 have hle:dim (base J)≤[A].length:=by rw[he,hd];exact le_rfl
 refine le_trans ?_ (hm [A] hn hle).ge
 exact le_mul_of_one_le_left (mixed_nonneg hn hle) (by exact_mod_cast hd')
theorem eliminate_dup{I:Type}{a:List I}{b:I→ℚ}
  (h:∀i∈a,0≤b i): ∑i∈a.toFinset,b i≤(a.map b).sum:=by
 induction a with
 | nil=>simp
 | cons i t ih=>
  rw[List.toFinset_cons,List.map_cons,List.sum_cons]
  have ht:=ih fun j hj=>h j (.tail _ hj)
  by_cases e:i∈t.toFinset
  · rw[Finset.insert_eq_of_mem e]
    exact ht.trans (le_add_of_nonneg_left (h i (.head _)))
  rw[Finset.sum_insert e]
  exact add_le_add le_rfl ht
structure Shared(P Q:Ideal L) (v:List ι) (S:Finset (Ideal L)):Prop where
 has:∀J∈S,J.IsPrime∧P≤J∧Q≤J∧dim J=1
 covers:∀x∈zeroLocus K P,x∈zeroLocus K Q →
  (∃J∈S,x∈zeroLocus K J) ∨
  ∃J:Ideal L,J.IsPrime∧P≤J∧Q≤J∧2≤dim J∧x∈zeroLocus K J
 bound:∀A,Good A→ ∑J∈S,mixed J [A] ≤
  mixed (outer P Q) (((v.map (eqn K)).map (varied K)) ++ [west ι A])
theorem shared(hp:P.IsPrime)(hq:Q₁.IsPrime)
  (hv:∀i,i∈v)(hd:dim P+dim Q₁=1+v.length):∃S,Shared P Q₁ v S:=by
 obtain⟨C,hC⟩:=sliced (n:=1) (l₀:=v.map (eqn K)) (outer_prime hp hq)
  (by rw[outer_dim hp hq,List.length_map,hd])
 have he:∀J∈C, ∀i,eqn K i∈J:=fun J hJ i=>
  (hC.has J hJ).2.2.2 _ (List.mem_map.mpr ⟨i,hv i,rfl⟩)
 have hs:∀J∈C.map base,J.IsPrime∧P≤J∧Q₁≤J∧dim J=1:=by
  intro J hj
  obtain⟨M,hm,rfl⟩:=List.mem_map.mp hj
  obtain⟨hm',hl,h1,_⟩:=hC.has M hm
  obtain⟨h₂,h₃⟩:=base_contains hm' hl (he M hm)
  exact⟨hm'.comap _,h₂,h₃,(base_dim hm' (he M hm)).trans h1⟩
 refine⟨(C.map base).toFinset,fun J hj=>hs J (List.mem_toFinset.mp hj),?_,?_⟩
 · intro x hx hy
   have hx':Sum.elim x x∈zeroLocus K (outer P Q₁):=
    fun f hf=>outer_mem.mp hf ⟨x,hx⟩ ⟨x,hy⟩
   have hz:∀f∈v.map (eqn K),aeval (Sum.elim x x) f=0:=by
    intro f hf
    obtain⟨i,_,rfl⟩:=List.mem_map.mp hf
    simp[eqn,lmap,rmap]
   rcases hC.covers _ hx' hz with ⟨J,hj,hj'⟩|⟨J,hj,hl,hdj,hg,hxj⟩
   · exact .inl ⟨base J,List.mem_toFinset.mpr (List.mem_map.mpr ⟨J,hj,rfl⟩),base_point hj'⟩
   have he':∀i,eqn K i∈J:=fun i=>hg _ (List.mem_map.mpr ⟨i,hv i,rfl⟩)
   obtain⟨h₁,h₂⟩:=base_contains hj hl he'
   exact .inr ⟨base J,hj.comap _,h₁,h₂,(base_dim hj he').symm ▸ hdj,base_point hxj⟩
 · intro A ha
   have hn:ProperList [A]:=by simpa[ProperList] using ha
   refine(eliminate_dup (fun J hj=>mixed_nonneg hn (I:=J) (by
    rw[(hs _ hj).2.2.2];exact le_rfl))).trans ?_
   rw[List.map_map]
   refine le_trans (map_sum_bound (g:=fun J=>mixed J [west ι A]) fun J hj=>
    base_price (hC.has J hj).1 (he J hj) ha (hC.has J hj).2.2.1) ?_
   exact hC.bound _ (by simpa[ProperList] using west_good (τ:=ι) ha) rfl
end
/- AtlasStepCost71 -/
section
structure Price (J : Ideal L) («X» «Y» : Submodule K L) (n : ℕ) : Prop where
 first : Good «X»
 last : Good «Y»
 valid : ∀ l, ProperList l → dim J ≤ l.length+1 → n*mixed J («X»::l) ≤ mixed J («Y»::l)
theorem Price.next(h:Price P A D n)(hl:ProperList l)(hd:dim P≤l.length+1):
  n*mixed P (A::l)≤ mixed P (l ++ [D]):=by
 refine(h.valid l hl hd).trans_eq (mixed_perm (hl.cons h.last) hd ?_)
 simpa using (show(D::(l++[])).Perm (l++[D]) from List.perm_middle.symm)
theorem xprice (J : Ideal Z₁) (i : ι) (hA : Good A) (hx : «X» i ∈ A) (hD : Good D)
  (hle:A^n≤D):Price J (varied K (eqn K i)) (both D D) n:=by
 refine⟨varied_good _,both_good hD hD,?_⟩
 intro l hl hd
 have h₁:(west ι A)^n≤west ι D:=by
  rw[west,west,carry,carry,←Submodule.map_pow]
  exact Submodule.map_mono hle
 have h₂:(east ι A)^n≤east ι D:=by
  rw[east,east,carry,carry,←Submodule.map_pow]
  exact Submodule.map_mono hle
 exact diff_price hl hd (west_good ι hA) (east_good ι hA) (both_good hD hD)
  ⟨_,hx,rfl⟩ ⟨_,hx,rfl⟩ (h₁.trans le_sup_left) (h₂.trans le_sup_right)
theorem seed_price (J : Ideal Z₁) (i : ι) (hA : Good A) (hx : «X» i ∈ A) :
  Price J (varied K (eqn K i)) (dual A A) 1:=by
 refine⟨varied_good _,dual_good hA hA,?_⟩
 intro l hl hd
 rw[Nat.cast_one,one_mul]
 apply mixed_mono hl hd (varied_good _) (dual_good hA hA)
 apply Submodule.span_le.mpr
 rintro _ (rfl|hr)
 · exact(dual_good hA hA).1
 rw[Set.mem_singleton_iff] at hr
 rw[hr,eqn]
 have hl : lmap K ι ι («X» i) ∈ west ι A := ⟨_,hx,rfl⟩
 have hr : rmap K ι ι («X» i) ∈ east ι A := ⟨_,hx,rfl⟩
 exact Submodule.sub_mem _
  (by simpa only[dual,mul_one] using Submodule.mul_mem_mul hl (east_good ι hA).1)
  (by simpa only[dual,one_mul] using Submodule.mul_mem_mul (west_good ι hA).1 hr)
end
/- AtlasStepFees71 -/
section
variable{U V W H G F:Submodule K (MvPolynomial ι K)}
theorem ok3(ha:Good A)(hD:Good D)(hu:Good U):ProperList [A,D,U]:=
 (((show ProperList [] by simp[ProperList]).cons hu).cons hD).cons ha
theorem three_price(h₁:Price P U D n)(h₂:Price P V D m)(h₃:Price P W D k)
  (hh:Good H)(hg:Good G)(ha:Good A)(hd:dim P≤6):
  (k:ℚ)*m*n*mixed P [U,V,W,H,G,A]≤ mixed P [H,G,A,D,D,D]:=by
 have he:=h₁.last
 have h₄:=h₁.next (((ok3 hh hg ha).cons h₃.first).cons h₂.first) hd
 have h₅:=h₂.next (((ok3 hg ha he).cons hh).cons h₃.first) hd
 have h₆:=h₃.next (((ok3 ha he he).cons hg).cons hh) hd
 rw[mul_assoc,mul_assoc]
 exact(mul_le_mul_of_nonneg_left
  ((mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg m)).trans h₅)
  (Nat.cast_nonneg k)).trans h₆
theorem pair_price(h₁:Price P U A 1)(h₂:Price P V D 1)
  (hl:ProperList l)(hd:dim P≤l.length+2):
  mixed P (U::V::l)≤ mixed P (A::D::l):=by
 have h₃:=h₁.valid _ (hl.cons h₂.first) hd
 have h₄:=h₂.valid _ (hl.cons h₁.last) hd
 rw[Nat.cast_one,one_mul,mixed_perm (I:=P) ((hl.cons h₂.first).cons h₁.last)
  hd (List.Perm.swap V A l)] at h₃
 rw[Nat.cast_one,one_mul,mixed_perm (I:=P) ((hl.cons h₁.last).cons h₂.last)
  hd (List.Perm.swap A D l)] at h₄
 exact h₃.trans h₄
theorem second_mul(hu:Good U)(ha:Good A)(hd':Good D)
  (hl:ProperList l)(hd:dim P≤l.length+2):
  mixed P (U::A*D::l)=mixed P (U::A::l)+mixed P (U::D::l):=by
 rw[mixed_perm ((hl.cons (ha.mul hd')).cons hu) hd (List.Perm.swap (A*D) U l),
  mixed_mul (hl.cons hu) hd ha hd',
  mixed_perm ((hl.cons hu).cons ha) hd (List.Perm.swap U A l),
  mixed_perm ((hl.cons hu).cons hd') hd (List.Perm.swap U D l)]
theorem split_both(hu:Good U)(hv:Good V)(ha:Good A)(hd':Good D)
  (hl:ProperList l)(hd:dim P≤l.length+2):
  mixed P (U*V::A*D::l)=(mixed P (U::A::l)+mixed P (U::D::l)) +
   (mixed P (V::A::l)+mixed P (V::D::l)):=by
 rw[mixed_mul (hl.cons (ha.mul hd')) hd hu hv,second_mul hu ha hd' hl hd,second_mul hv ha hd' hl hd]
end
end
end Atlas71.Multi.External
end
end
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pairing
open Atlas71 Atlas71.Multi Atlas71.Multi.External Koala73.Geometry Finset
open scoped Classical Pointwise
open MvPolynomial (zeroLocus)
open Iris71.Dual (θ)
local notation "ι" => Fin 5
local notation "B₀" => MvPolynomial (Fin 5 ⊕ Fin 5) Ω
variable{P Q:Ideal R}{A H:System}{U V:Submodule Ω (MvPolynomial (Fin 5 ⊕ Fin 5) Ω)}
variable{d n:ℕ}{i:Fin 5}{C:Finset (Ideal R)}
/- AtlasPairSlot71 -/
section
abbrev jetBoth := both «Y» «Y»
abbrev facet(i:ι):=varied Ω (eqn Ω i)
abbrev row:List ι:=[0,1,2,3,4]
theorem proper_jet:Good jetBoth:=both_good jet_good jet_good
theorem dims(hp:Parent P false)(hq:Parent Q false):dim (outer P Q)=6:=by
 rw[outer_dim hp.prime hq.prime,hp.size,hq.size]
theorem atom(J:Ideal B₀)(i:Fin 3)
  (hn:n≤88024)(hd:n*i.val≤28896):
  Price J (facet (xSlot slots i)) jetBoth n:=by
 let A:=boxSpace slots Ω 1 i.val ![0,0]
 have ha:Good A:=box_good ..
 have hx:(MvPolynomial.X (xSlot slots i):R)∈A:=by
  apply(MvPolynomial.monomial_mem_restrictSupport Ω).mpr
  left
  fin_cases i<;>simp[box,xSlot,seedSlot]
 apply xprice _ _ ha hx jet_good
 intro f hf
 exact box_incl slots (show n*1≤88024 by omega) hd
  (show ∀k,n*(![0,0]:Fin 2→ℕ) k≤(![0,0]:Fin 2→ℕ) k by
   intro k;fin_cases k<;>simp) (box_pow slots hf)
theorem price0'(J:Ideal B₀):Price J (facet 0) jetBoth 88024:=
 atom J 0 le_rfl Dp
theorem price1'(J:Ideal B₀):Price J (facet 1) jetBoth 28896:=
 atom J 1 Dp Dp
theorem price2'(J:Ideal B₀):Price J (facet 2) jetBoth 14448:=
 atom J 2 Dp Dp
theorem price3'(J:Ideal B₀):Price J (facet 3) (dual S S) 1:=
 Atlas71.Multi.External.seed_price J 3 S_good (by rw[S_varied];exact Submodule.subset_span (by simp))
theorem price4'(J:Ideal B₀):Price J (facet 4) (dual T T) 1:=
 Atlas71.Multi.External.seed_price J 4 T_good (by rw[T_varied];exact Submodule.subset_span (by simp))
theorem jet_null (hp : Parent P false) : mixed P [«Y»,«Y»,«Y»] = 0 := by
 have hm:=Flow.projection_drop hp.prime fromJet _
  (ok3 jet_box_good jet_box_good jet_box_good) hp.size.le
  (show dim (jetIdeal P)<3 from Nat.lt_succ_of_le (show dim (jetIdeal P)=2 from hp.jets).le)
 change mixed P [jetCarry jetBox,jetCarry jetBox,jetCarry jetBox]=0 at hm
 rwa[jet_box_eq] at hm
end
/- AtlasPairPrice71 -/
section
def scale:ℚ:=14448*28896*88024
def bill(P Q:Ideal R)(U:Submodule Ω B₀):=
 mixed (outer P Q) [dual S S,dual T T,U,jetBoth,jetBoth,jetBoth]
theorem shared_bound(hp:Parent P false)(hq:Parent Q false)
  (hc:Shared P Q row C)(ha:Good A):
  scale * ∑J∈C,mixed J [A]≤bill P Q (west ι A):=by
 have hd:=(dims hp hq).le
 let M:=outer P Q
 have h₁:=price3' M
 have h₂:=price4' M
 have hw:=west_good ι ha
 have hh:=three_price (price0' M) (price1' M) (price2' M) h₁.first h₂.first hw hd
 push_cast at hh
 have hg:=proper_jet
 refine(mul_le_mul_of_nonneg_left (hc.bound A ha) (show(0:ℚ)≤ scale by
  unfold scale;norm_num)).trans (hh.trans ?_)
 exact pair_price h₁ h₂ ((ok3 hg hg hg).cons hw) hd
theorem swap_bill(hp:Parent P false)(hq:Parent Q false)(hu:Good U):
  bill P Q U =
  mixed (outer P Q) [U,dual S S,dual T T,jetBoth,jetBoth,jetBoth]:=by
 have hg:=proper_jet
 exact mixed_perm ((((ok3 hg hg hg).cons hu).cons (dual_good T_good T_good)).cons
  (dual_good S_good S_good)) (dims hp hq).le
   (List.perm_middle (l₁:=[dual S S,dual T T]) (l₂:=[jetBoth,jetBoth,jetBoth]))
theorem jet_bound(hp:Parent P false)(hq:Parent Q false)
  (hc:Shared P Q row C):
  scale * ∑ J ∈ C, mixed J [«Y»] ≤ bill P Q jetBoth := by
 have hg:=proper_jet
 refine(shared_bound hp hq hc jet_good).trans ?_
 rw[swap_bill hp hq (west_good ι jet_good),swap_bill hp hq hg]
 exact mixed_mono (((ok3 hg hg hg).cons (dual_good T_good T_good)).cons
  (dual_good S_good S_good)) (dims hp hq).le (west_good ι jet_good) hg le_sup_left
def part(P Q:Ideal R)(U V W:Submodule Ω B₀):=
 mixed (outer P Q) [U,V,W,jetBoth,jetBoth,jetBoth]
theorem spread_bill(hp:Parent P false)(hq:Parent Q false)(hu:Good U):
  bill P Q U =
   (part P Q (west ι S) (west ι T) U+part P Q (west ι S) (east ι T) U) +
   (part P Q (east ι S) (west ι T) U+part P Q (east ι S) (east ι T) U):=by
 have hg:=proper_jet
 exact split_both (west_good ι S_good) (east_good ι S_good)
  (west_good ι T_good) (east_good ι T_good) ((ok3 hg hg hg).cons hu) (dims hp hq).le
end
/- AtlasPairCollect71 -/
section
variable{W:Submodule Ω (MvPolynomial (Fin 5 ⊕ Fin 5) Ω)}{l r:List System}{m:ℕ}
theorem collect(hp:Parent P false)(hq:Parent Q false)
  (hu:Good U)(hv:Good V)(hw:Good W)
  (n m:ℕ)(hl:ProperList l)(hr:ProperList r)
  (hn:3=n+l.length)(hm:3=m+r.length)
  (h:[jetBoth,jetBoth,jetBoth,U,V,W].Perm
    (List.replicate (n+m) jetBoth ++ separate l r)):
  part P Q U V W = mixed P (List.replicate n «Y» ++ l) *
   mixed Q (List.replicate m «Y» ++ r) := by
 have hg:=proper_jet
 have h₀:=(List.perm_append_comm (l₁:=[U,V,W]) (l₂:=[jetBoth,jetBoth,jetBoth])).trans h
 exact(mixed_perm ((((ok3 hg hg hg).cons hw).cons hv).cons hu)
  (dims hp hq).le h₀).trans (outer_price hp.prime hq.prime jet_good jet_good hl hr
   (hp.size.trans hn).le (hq.size.trans hm).le (by rw[dims hp hq];omega))
theorem roll3(U V W:Submodule Ω B₀):
  [jetBoth,jetBoth,jetBoth,U,V,W].Perm [jetBoth,jetBoth,jetBoth,W,U,V]:=
 List.Perm.append_left [jetBoth,jetBoth,jetBoth] (List.perm_middle (l₁:=[U,V]) (l₂:=[]))
theorem flip3(U V W:Submodule Ω B₀):
  [jetBoth,jetBoth,jetBoth,U,V,W].Perm [jetBoth,jetBoth,jetBoth,W,V,U]:=
 (List.Perm.append_left [jetBoth,jetBoth,jetBoth] (List.Perm.swap V U [W])).trans
  (roll3 V U W)
theorem ok1(ha:Good A):ProperList [A]:=
 (show ProperList [] by simp[ProperList]).cons ha
theorem nilok:ProperList ([]:List System):=by simp[ProperList]
theorem cost_seed(hp:Parent P false)(hq:Parent Q false)(ha:Good A)
  (hj:degreeJ Q=0):
  bill P Q (west ι A) = mixed P [«Y»,A,T]*mixed Q [«Y»,«Y»,S] +
   mixed P [«Y»,«Y»,A]*mixed Q [«Y»,S,T] := by
 have hs:=west_good ι S_good
 have ht:=west_good ι T_good
 have hs':=east_good ι S_good
 have ht':=east_good ι T_good
 have hw:=west_good ι ha
 have h₀:part P Q (west ι S) (west ι T) (west ι A) =
   mixed P [A,S,T] * mixed Q [«Y»,«Y»,«Y»] :=
  collect hp hq hs ht hw 0 3 (ok3 ha S_good T_good) nilok rfl rfl (roll3 _ _ _)
 have h₁:part P Q (west ι S) (east ι T) (west ι A) =
   mixed P [«Y»,A,S] * mixed Q [«Y»,«Y»,T] :=
  collect hp hq hs ht' hw 1 2 ((ok1 S_good).cons ha) (ok1 T_good) rfl rfl (roll3 _ _ _)
 have h₂:part P Q (east ι S) (west ι T) (west ι A) =
   mixed P [«Y»,A,T] * mixed Q [«Y»,«Y»,S] :=
  collect hp hq hs' ht hw 1 2 ((ok1 T_good).cons ha) (ok1 S_good) rfl rfl (flip3 _ _ _)
 have h₃:part P Q (east ι S) (east ι T) (west ι A) =
   mixed P [«Y»,«Y»,A] * mixed Q [«Y»,S,T] :=
  collect hp hq hs' ht' hw 2 1 (ok1 ha) seeds_proper rfl rfl (roll3 _ _ _)
 have h₄ : mixed Q [«Y»,«Y»,T] = 0 := by unfold degreeJ at hj;linarith only [hj]
 rw[spread_bill hp hq hw,h₀,h₁,h₂,h₃,jet_null hq,h₄,mul_zero,mul_zero,zero_add,zero_add]
end
/- AtlasPairRates71 -/
section
theorem cost_jet(hp:Parent P false)(hq:Parent Q false)(hj:degreeJ Q=0):
  bill P Q jetBoth = mixed P [«Y»,«Y»,T]*mixed Q [«Y»,«Y»,S] := by
 have hs:=west_good ι S_good
 have ht:=west_good ι T_good
 have hs':=east_good ι S_good
 have ht':=east_good ι T_good
 have hw:=proper_jet
 have h₀:part P Q (west ι S) (west ι T) jetBoth =
   mixed P [«Y»,S,T] * mixed Q [«Y»,«Y»,«Y»] :=
  collect hp hq hs ht hw 1 3 seeds_proper nilok rfl rfl (roll3 _ _ _)
 have h₁:part P Q (west ι S) (east ι T) jetBoth =
   mixed P [«Y»,«Y»,S] * mixed Q [«Y»,«Y»,T] :=
  collect hp hq hs ht' hw 2 2 (ok1 S_good) (ok1 T_good) rfl rfl (roll3 _ _ _)
 have h₂:part P Q (east ι S) (west ι T) jetBoth =
   mixed P [«Y»,«Y»,T] * mixed Q [«Y»,«Y»,S] :=
  collect hp hq hs' ht hw 2 2 (ok1 T_good) (ok1 S_good) rfl rfl (flip3 _ _ _)
 have h₃:part P Q (east ι S) (east ι T) jetBoth =
   mixed P [«Y»,«Y»,«Y»] * mixed Q [«Y»,S,T] :=
  collect hp hq hs' ht' hw 3 1 nilok seeds_proper rfl rfl (roll3 _ _ _)
 have h₄ : mixed Q [«Y»,«Y»,T] = 0 := by unfold degreeJ at hj;linarith only [hj]
 rw[spread_bill hp hq hw,h₀,h₁,h₂,h₃,jet_null hq,jet_null hp,h₄,
  mul_zero,mul_zero,zero_mul,zero_add,zero_add,add_zero]
theorem first_bound(hp:Parent P false)(hq:Parent Q false)(hi:degreeI P=0)
  (hj:degreeJ Q=0)(hc:Shared P Q row C):
  ∑J∈C,lineN J≤degreeG P*degreeI Q/Link.c θ:=by
 have hm:=shared_bound hp hq hc S_good
 have h₄ : mixed P [«Y»,«Y»,S] = 0 := by unfold degreeI at hi;linarith only [hi]
 rw[cost_seed hp hq S_good hj,h₄,zero_mul,add_zero] at hm
 unfold scale at hm
 unfold lineN degreeG degreeI Link.c θ
 refine((le_div_iff₀' (show(0:ℚ)<14448*28896*88024 by norm_num)).mpr hm).trans_eq ?_
 ring
theorem second_bound(hp:Parent P false)(hq:Parent Q false)
  (hj:degreeJ Q=0)(hc:Shared P Q row C):
  ∑J∈C,lineR J≤degreeG Q*degreeJ P/Link.c θ:=by
 have hm:=shared_bound hp hq hc T_good
 have h₄ : mixed P [«Y»,T,T] = 0 := (mixed_perm (ok3 jet_good T_good T_good)
  hp.size.le (List.Perm.swap T «Y» [T])).trans (Flow.reverse_zero hp jet_good)
 rw[cost_seed hp hq T_good hj,h₄,zero_mul,zero_add] at hm
 unfold scale at hm
 unfold lineR degreeG degreeJ Link.c θ
 refine((le_div_iff₀' (show(0:ℚ)<14448*28896*88024 by norm_num)).mpr hm).trans_eq ?_
 ring
theorem third_bound(hp:Parent P false)(hq:Parent Q false)
  (hj:degreeJ Q=0)(hc:Shared P Q row C):
  ∑ J ∈ C, mixed J [«Y»] ≤ 88024*degreeJ P*degreeI Q / Link.c θ := by
 have hm:=jet_bound hp hq hc
 rw[cost_jet hp hq hj] at hm
 unfold scale at hm
 unfold degreeJ degreeI Link.c θ
 refine((le_div_iff₀' (show(0:ℚ)<14448*28896*88024 by norm_num)).mpr hm).trans_eq ?_
 ring
end
/- AtlasDormant71 -/
section
theorem incidence(hp:Parent P false)(hq:Parent Q false)
  (hi:degreeI P=0)(hj:degreeJ Q=0):
  ∃C:Finset (Ideal R),
   (∀J∈C,J.IsPrime∧P≤J∧Q≤J∧dim J=1) ∧
   (∀x∈zeroLocus Ω P,x∈zeroLocus Ω Q →
    (∃J∈C,x∈zeroLocus Ω J) ∨
    ∃J:Ideal R,J.IsPrime∧P≤J∧Q≤J∧2≤dim J∧x∈zeroLocus Ω J) ∧
   (∑J∈C,lineN J)≤degreeG P*degreeI Q/Link.c θ ∧
   (∑J∈C,lineR J)≤degreeG Q*degreeJ P/Link.c θ ∧
   (∑ J ∈ C, mixed J [«Y»]) ≤ 88024*degreeJ P*degreeI Q / Link.c θ := by
 obtain⟨C,hc⟩:=shared (v:=row) hp.prime hq.prime
  (by intro i;fin_cases i<;>simp[row]) (by rw[hp.size,hq.size];rfl)
 exact⟨C,hc.has,hc.covers,first_bound hp hq hi hj hc,second_bound hp hq hj hc,
  third_bound hp hq hj hc⟩
end
end Iris71.Geo.Pairing
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
/- IrisEchoRank -/
section
variable{A B:Type} [CommRing A][CommRing B][Algebra Ω A][Algebra Ω B]
variable{e:A ≃+* B}{D:Submodule Ω A}{E:Submodule Ω B}
def Linear(e:A ≃+* B):Prop:=
 ∀a:Ω,e (algebraMap Ω A a)=algebraMap Ω B (rotate a)
def Carries(e:A ≃+* B)(D:Submodule Ω A)(E:Submodule Ω B):Prop:=
 ∀f,e f∈E↔f∈D
theorem Linear.rank(h:Linear e)(t:Carries e D E):
  Module.finrank Ω D=Module.finrank Ω E:=by
 let g:D ≃+ E:=
  { toFun:=fun x=>⟨e x,(t _).mpr x.property⟩
    invFun:=fun y=>⟨e.symm y,(t _).mp (by rw[e.apply_symm_apply];exact y.property)⟩
    left_inv:=fun x=>Subtype.ext (e.symm_apply_apply _)
    right_inv:=fun y=>Subtype.ext (e.apply_symm_apply _)
    map_add':=fun x y=>Subtype.ext (map_add e _ _) }
 unfold Module.finrank
 congr 1
 refine rank_eq_of_equiv_equiv rotate g rotate.bijective ?_
 intro r m
 apply Subtype.ext
 change e (r•(m:A))=rotate r•e (m:A)
 rw[Algebra.smul_def,Algebra.smul_def,map_mul,h]
def image(e:A ≃+* B)(I:Ideal A):=I.comap e.symm
theorem mem_image(e:A ≃+* B)(I:Ideal A)(x:A):
  e x∈image e I↔x∈I:=by rw[image,Ideal.mem_comap,e.symm_apply_apply]
theorem Linear.col(h:Linear e)(t:Carries e D E)(I:Ideal A):
  Multi.col I D=Multi.col (image e I) E:=by
 let J:=image e I
 have he:J=Ideal.map e I:=Ideal.comap_symm e
 let u:=Ideal.quotientEquiv I J e he
 have hu (f:A):u (Ideal.Quotient.mk I f)=Ideal.Quotient.mk J (e f):=
  Ideal.quotientEquiv_mk I J e he f
 have hl:Linear u:=by
  intro a
  change u (Ideal.Quotient.mk I (algebraMap Ω A a))=Ideal.Quotient.mk J (algebraMap Ω B (rotate a))
  rw[hu,h]
 unfold Multi.col
 congr 1
 apply hl.rank
 intro z
 constructor
 · rintro ⟨x,hx,hz⟩
   refine⟨e.symm x,(t _).mp (by rw[e.apply_symm_apply];exact hx),u.injective ?_⟩
   change u (Ideal.Quotient.mk I (e.symm x))=u z
   rw[hu,e.apply_symm_apply]
   exact hz
 rintro ⟨x,hx,rfl⟩
 exact⟨e x,(t _).mpr hx,(hu x).symm⟩
end
/- IrisEchoDimension -/
section
open Filter
variable{σ:Type} [Finite σ]
local notation "W" => MvPolynomial σ Ω
theorem dimension{e:W ≃+* W}(h:Linear e)
  (ht:∀f,(e f).totalDegree=f.totalDegree)(P:Ideal W):
  dim P=dim (image e P):=by
 have hd:∀ᶠ m:ℕ in atTop,(affineHilbertPolynomial P).eval (m:ℚ) =
   (affineHilbertPolynomial (image e P)).eval (m:ℚ):=by
  filter_upwards [eventually_eval_affineHilbertPolynomial P,
   eventually_eval_affineHilbertPolynomial (image e P)] with m hm hn
  rw[hm,hn]
  have hu:Carries e (restrictTotalDegree σ Ω m) (restrictTotalDegree σ Ω m):=by
   intro f
   rw[mem_restrictTotalDegree,ht,mem_restrictTotalDegree]
  have hh:=congrArg (Int.cast (R:=ℚ)) (h.col hu P)
  unfold Multi.col at hh
  rw[Int.cast_natCast,Int.cast_natCast] at hh
  exact hh
 exact le_antisymm (Polynomial.natDegree_le_of_eventually_eval_natCast_le
  (eventually_eval_affineHilbertPolynomial_nonneg P) (hd.mono (fun _ h=>h.le))).1
  (Polynomial.natDegree_le_of_eventually_eval_natCast_le
   (eventually_eval_affineHilbertPolynomial_nonneg _) (hd.mono (fun _ h=>h.ge))).1
theorem linear_twist:Linear twist:=twist_const
theorem total_map(f:W):(MvPolynomial.map rotate.toRingHom f).totalDegree=f.totalDegree:=by
 rw[totalDegree,support_map_of_injective _ rotate.toRingHom.injective,←totalDegree]
theorem total_twist(F:R):(twist F).totalDegree=F.totalDegree:=
 (totalDegree_renameEquiv rev (MvPolynomial.map rotate.toRingHom F)).trans (total_map F)
theorem dimension_twist(P:Ideal R):dim P=dim (image twist P):=
 dimension linear_twist total_twist P
abbrev part(σ:Type):=MvPolynomial.mapEquiv σ rotate
theorem dimension_part(P:Ideal W):dim P=dim (image (part σ) P):=
 dimension (e:=part σ) (fun _=>map_C ..) total_map P
end
/- IrisEchoMultiply -/
section
variable{A B C D:System}{P:Ideal R}
theorem one:Carries twist 1 1:=by
 intro f
 rw[Submodule.mem_one,Submodule.mem_one]
 constructor
 · rintro ⟨a,ha⟩
   exact⟨rotate.symm a,twist.injective (by rw[linear_twist,rotate.apply_symm_apply,ha])⟩
 rintro ⟨a,rfl⟩
 exact⟨rotate a,(linear_twist a).symm⟩
theorem Carries.back(h:Carries twist A B)(f:R)(hf:f∈B):twist.symm f∈A:=
 (h _).mp (by rw[twist.apply_symm_apply];exact hf)
theorem Carries.mul(h:Carries twist A B)(g:Carries twist C D):Carries twist (A*C) (B*D):=by
 intro f
 constructor
 · intro hf
   rw[←twist.symm_apply_apply f]
   apply Submodule.mul_induction_on (M:=B) (N:=D) (C:=fun x=>twist.symm x∈A*C) hf
   · intro x hx y hy
     rw[map_mul]
     exact Submodule.mul_mem_mul (h.back x hx) (g.back y hy)
   intro x y hx hy
   rw[map_add]
   exact Submodule.add_mem _ hx hy
 intro hf
 apply Submodule.mul_induction_on (M:=A) (N:=C) (C:=fun x=>twist x∈B*D) hf
 · intro x hx y hy
   rw[map_mul]
   exact Submodule.mul_mem_mul ((h _).mpr hx) ((g _).mpr hy)
 intro x y hx hy
 rw[map_add]
 exact Submodule.add_mem _ hx hy
theorem Carries.pow(h:Carries twist A B)(n:ℕ):Carries twist (A^n) (B^n):=by
 induction n with
 | zero=>rw[pow_zero,pow_zero];exact one
 | succ n ih=>rw[pow_succ,pow_succ];exact ih.mul h
theorem power_product{ι:Type} [Fintype ι]{U V:ι→ System}
  (h:∀i,Carries twist (U i) (V i))(d:G ι):
  Carries twist (piece U d) (piece V d):=by
 classical
 unfold Multi.piece
 induction (Finset.univ:Finset ι) using Finset.induction_on with
 | empty=>rw[Finset.prod_empty,Finset.prod_empty];exact one
 | @insert i s hi ih=>
  rw[Finset.prod_insert hi,Finset.prod_insert hi]
  exact((h i).pow (d i)).mul ih
def Same(f g:System→ℤ):= ∀A B,Carries twist A B→f A=g B
theorem Same.shift{f g:System→ℤ}(h:Same f g)(t:Carries twist A B):
  Same (Multi.move A f) (Multi.move B g):=fun _ _ s=>
 congrArg₂ (· - ·) (h _ _ (s.mul t)) (h _ _ s)
theorem base(P:Ideal R):Same (Multi.col P) (Multi.col (image twist P)):=
 fun _ _ t=>linear_twist.col t P
end
/- IrisEchoMixed -/
section
variable{A B C D E H:System}{P:Ideal R}
theorem standard_turn:Carries twist (standard (Fin 5) Ω) (standard (Fin 5) Ω):=by
 intro f
 rw[standard,mem_restrictTotalDegree,total_twist,mem_restrictTotalDegree]
theorem mixed_three(hd:dim P=3)(h:Carries twist A D)(g:Carries twist B E)
  (t:Carries twist C H)(hl:ProperList [A,B,C])(hr:ProperList [D,E,H]):
  mixed P [A,B,C]=mixed (image twist P) [D,E,H]:=by
 have he:∀i,Carries twist (canon [A,B,C] i) (canon [D,E,H] i):=by
  rintro (_|i)
  · exact standard_turn
  change Fin 3 at i
  fin_cases i
  · exact h
  · exact g
  exact t
 obtain⟨u,hu⟩:=symbol_fixed (I:=P) (canon_valid hl)
  (fun _ hm=>canon_mem hm) hd.le
 obtain⟨v,hv⟩:=symbol_fixed (I:=image twist P) (canon_valid hr)
  (fun _ hm=>canon_mem hm) ((dimension_twist P).symm.trans hd).le
 have hw:=(((base P).shift h).shift g).shift t _ _ (power_product he (u⊔v))
 unfold mixed
 exact_mod_cast ((hu _ le_sup_left).symm.trans (hw.trans (hv _ le_sup_right)))
theorem twist_index(F:R):wt (idxF slots) (twist F)=wt (idxF slots) F:=by
 unfold wt
 rw[twist_apply,support_rename_of_injective rev.injective,
  support_map_of_injective _ rotate.toRingHom.injective,Finset.sup_image]
 apply Finset.sup_congr rfl
 intro m _
 change Finsupp.mapDomain rev m (rev 1)+2*Finsupp.mapDomain rev m (rev 2)=m 1+2*m 2
 simp only[Finsupp.mapDomain_apply_of_injective rev.injective]
theorem box_turn(d w a b:ℕ):
  Carries twist (boxSpace slots Ω d w ![a,b]) (boxSpace slots Ω d w ![b,a]):=by
 intro f
 simp only[box_mem,Fin.forall_fin_two,seed_wt,twist_index]
 change planeX (twist f)≤d∧_∧planeA (twist f)≤b∧planeB (twist f)≤a↔
  planeX f≤d∧_∧planeA f≤a∧planeB f≤b
 rw[twist_width,show planeA (twist f)=planeB f from twist_deg f 4,
  show planeB (twist f)=planeA f from twist_deg f 3]
 tauto
theorem jets : Carries twist «Y» «Y» := box_turn _ _ _ _
theorem first:Carries twist S T:=box_turn _ _ _ _
theorem second:Carries twist T S:=box_turn _ _ _ _
theorem degree_g(hd:dim P=3):degreeG (image twist P)=degreeG P:=by
 have h₁ : ProperList [«Y»,S,T] := ((proper1 T_good).cons S_good).cons jet_good
 have h₂ : ProperList [«Y»,T,S] := ((proper1 S_good).cons T_good).cons jet_good
 unfold degreeG
 rw[mixed_three hd jets first second h₁ h₂,
  mixed_perm h₁ ((dimension_twist P).symm.trans hd).le
   ((List.Perm.swap _ _ []).cons «Y»)]
theorem degree_i(hd:dim P=3):degreeI (image twist P)=degreeJ P:=by
 unfold degreeI degreeJ
 rw[mixed_three hd jets jets second (((proper1 T_good).cons jet_good).cons jet_good)
  (((proper1 S_good).cons jet_good).cons jet_good)]
theorem degree_j(hd:dim P=3):degreeJ (image twist P)=degreeI P:=by
 unfold degreeI degreeJ
 rw[mixed_three hd jets jets first (((proper1 S_good).cons jet_good).cons jet_good)
  (((proper1 T_good).cons jet_good).cons jet_good)]
end
/- IrisEchoParent -/
section
variable{P:Ideal R}
theorem jet_compat(f:JetRing):fromJet (part _ f)=twist (fromJet f):=by
 change rename _ (MvPolynomial.map rotate.toRingHom f) =
  twist (rename _ f)
 rw[twist_apply,map_rename,rename_rename]
 congr 2
 funext i
 fin_cases i<;>rfl
theorem jet_image(P:Ideal R):jetIdeal (image twist P)=image (part (Fin 3)) (jetIdeal P):=by
 ext f
 obtain⟨f,rfl⟩:=(part (Fin 3)).surjective f
 rw[mem_image]
 change fromJet (part _ f)∈image twist P↔fromJet f∈P
 rw[jet_compat,mem_image]
abbrev flip:Equiv.Perm (Fin 2):=Equiv.swap 0 1
theorem seed_compat(f:MvPolynomial (Fin 2) Ω):
  rename (seedSlot slots) (rename flip (part _ f)) =
   twist (rename (seedSlot slots) f):=by
 change rename _ (rename _ (MvPolynomial.map rotate.toRingHom f)) =
  twist (rename _ f)
 rw[twist_apply,map_rename,rename_rename,rename_rename]
 congr 2
 funext i
 fin_cases i<;>rfl
theorem seed_image(hp:seedIdeal P= ⊥):seedIdeal (image twist P)= ⊥ := by
 apply bot_unique
 intro f hf
 obtain⟨u,rfl⟩:=(renameEquiv Ω flip).surjective f
 obtain⟨f,rfl⟩:=(part (Fin 2)).surjective u
 change rename _ (rename flip (part _ f))∈image twist P at hf
 rw[seed_compat,mem_image] at hf
 have hz:f∈seedIdeal P:=hf
 rw[hp,Ideal.mem_bot] at hz
 rw[Ideal.mem_bot,hz,map_zero,map_zero]
theorem twist_derivative(i:Fin 5)(f:R):
  pderiv (rev i) (twist f)=twist (pderiv i f):=by
 rw[twist_apply,twist_apply,pderiv_rename rev.injective,pderiv_map]
theorem parent(hp:Parent P false):Parent (image twist P) false:=by
 refine⟨hp.prime.comap _,(dimension_twist P).symm.trans hp.size,seed_image hp.seeds,?_,?_,?_⟩
 · intro a ha
   obtain⟨b,rfl⟩:=rotate.surjective a
   apply hp.value b
   rw[←mem_image twist P,map_sub,twist_const,twist_var]
   exact ha
 · rw[jet_image,←dimension_part]
   exact hp.jets
 obtain⟨f,hf,hh⟩:OneLight P:=hp.light
 change OneLight _
 refine⟨twist f,(mem_image _ _ _).mpr hf,?_⟩
 rw[←mem_image twist P,←mem_image twist P,←twist_derivative,←twist_derivative] at hh
 exact hh.symm
end
section
variable{P:Ideal R}{F:R}{H:Raw}{x y a d:ℕ}
local notation "v" => MvPolynomial.X
/- IrisEchoCyl -/
section
theorem to_base(hf:planeB F=0):∃f,Last.incl Ω 4 f=F:=by
 apply exists_rename_eq_of_vars_subset_range F Fin.castSucc (Fin.castSucc_injective 4)
 intro i hi
 have h:i≠4:=by rintro rfl;exact(mem_vars_iff_degreeOf_ne_zero.mp hi) hf
 exact⟨i.castPred (by exact h),by simp⟩
theorem via_base{P:Ideal R}(hf:planeB F=0):
  F∈RingHom.ker (Last.atZero (Last.base P))↔F∈P:=by
 obtain⟨f,rfl⟩:=to_base hf
 change f∈Last.base (RingHom.ker (Last.atZero (Last.base P)))↔f∈Last.base P
 rw[Last.atZero_comap]
theorem raw_free(u:Fits H x y a 0):
  planeB (includeRaw H)=0∧planeB (includeRaw (Flow.slope H))=0 ∧
   planeB (includeRaw (Flow.move H))=0:=by
 have hv {G:Raw} {m n:ℕ} (w:Fits G m n a 0):degreeOf 4 G=0:=
  Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun i hi=>(w i hi).2.2.2.2)
 have hD:degreeOf 4 (Flow.slope H)=0:=by
  rw[Flow.slope,two_mul]
  exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans
   (max_le (hv u.vertical).le (hv u.vertical).le))
 simp only[planeB,raw_var]
 refine⟨hv u,hD,?_⟩
 rw[Flow.move]
 apply Nat.eq_zero_of_le_zero
 exact(degreeOf_add_le ..).trans (max_le (hv u.drift).le
  ((degreeOf_mul_le ..).trans (by rw[hD,degreeOf_X_of_ne (by decide:(4:Fin 5)≠2)])))
theorem vertical_head(p:PlaneLaw P F d)(b:InGraph P F H)(hb:planeB F=0):
  P≤RingHom.ker (Last.atZero (Last.base P)):=by
 let J:=RingHom.ker (Last.atZero (Last.base P))
 have hp:(Last.base P).IsPrime:=b.graph.prime.comap _
 have hj:J.IsPrime:=RingHom.ker_isPrime _
 obtain⟨hu,hd,hm⟩:=raw_free (show Fits H _ _ _ 0 by simpa only[hb] using b.lift.fits p.free)
 intro f hf
 obtain⟨n,A,B,he⟩:=b.graph.eliminate hf
 have hh:f*(includeRaw (Flow.slope H))^n∈J:=by
  rw[←map_pow,he]
  exact J.add_mem (J.mul_mem_left A ((via_base hm).mpr b.graph.law))
   (J.mul_mem_left B ((via_base hu).mpr b.graph.main))
 exact(hj.mem_or_mem hh).resolve_right
  (fun h=>b.graph.live ((via_base hd).mp (hj.mem_of_pow_mem n h)))
theorem base_dim(h:Parent P false)(p:PlaneLaw P F d)(b:InGraph P F H)
  (hb:planeB F=0):dim (Last.base P)=2:=by
 have hp:(Last.base P).IsPrime:=h.prime.comap _
 have hj:=RingHom.ker_isPrime (Last.atZero (Last.base P))
 have hd:=Last.base_step h.prime
 have he:=h.size
 by_contra hn
 have hu:=prime_eq_of_dim h.prime hj.ne_top (vertical_head p b hb)
  (by rw[Last.atZero_dim hp];omega)
 have ht:v 4∈P:=by
  rw[hu,RingHom.mem_ker,Last.atZero_eq]
  change Polynomial.eval 0 (Last.axes _ (v (Fin.last 4)))=0
  rw[Last.axes_t,Polynomial.eval_X]
 have h₀:v 1∈seedIdeal P:=by rw[seedIdeal,Ideal.mem_comap,rename_X];exact ht
 rw[h.seeds,Ideal.mem_bot] at h₀
 exact MvPolynomial.X_ne_zero _ h₀
end
/- IrisEchoSamples -/
section
abbrev Four:=MvPolynomial (Fin 4) Ω
abbrev jetsToFour:=Last.incl Ω 3
abbrev fourToFive:=Last.incl Ω 4
theorem compose:fourToFive.comp jetsToFour=fromJet:=by
 ext i
 simp only[AlgHom.comp_apply,fourToFive,jetsToFour,Last.incl,fromJet,rename_X]
 fin_cases i<;>rfl
theorem twice(P:Ideal R):Last.base (Last.base P)=jetIdeal P:=by
 ext f
 change fourToFive.comp jetsToFour f∈P↔fromJet f∈P
 rw[compose]
theorem expand(u:R):
  u= ∑i∈(Last.roll Ω 4 u).support,fourToFive ((Last.roll Ω 4 u).coeff i)*v 4^i:=by
 apply(Last.roll Ω 4).injective
 rw[map_sum]
 have ht:Last.roll Ω 4 (v 4)=Polynomial.X:=Last.roll_X
 simp only[map_mul,map_pow,ht,fourToFive,Last.incl,Last.roll_rename]
 exact Polynomial.as_sum_support_C_mul_X_pow _
theorem omits(u:Four):planeB (fourToFive u)=0:=by
 by_contra hn
 obtain⟨i,_,he⟩:=mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hn)
 fin_cases i<;>revert he<;>decide
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{c:Phase}
theorem samples(hp:Parent P false)(hd:dim (Last.base P)=2)
  (p:naf3 g s t h)(q:Tuning72 c h)(hs:Γ⊆t)(hΓ:On g s P Γ):
  On g s (image twist P) Γ:=by
 intro z hz u hu
 obtain⟨u,rfl⟩:=twist.surjective u
 rw[mem_image] at hu
 have hc:=Last.cylinder_of_dim hp.prime (by rw[hp.size,hd];decide)
 have hv:=(Last.cylinder_mem u).mp (show u∈Last.cyl (Last.base P) by rw[hc];exact hu)
 rw[expand u,map_sum,map_sum]
 apply Finset.sum_eq_zero
 intro i _
 rw[map_mul,map_mul,evaluated p ⟨q.low,q.high⟩ (hs hz) _ (omits _),hΓ z hz _ (hv i),map_zero,zero_mul]
end
/- IrisEchoFloor -/
section
theorem twice_carry(A:Submodule Ω JetRing):
  carry fourToFive (carry jetsToFour A)=jetCarry A:=by
 rw[carry,carry,←Submodule.map_comp,jetCarry,carry,←compose]
 rfl
theorem floor(hp:Parent P false)(hd:dim (Last.base P)=2)
  {f:JetRing}{b:ℕ}(j:JetLaw P f b a):
  ¬ PowersFree jetsToFour (Last.base P) (a+1) 3:=by
 intro h
 have hc:(Last.base P).IsPrime:=hp.prime.comap _
 have he:dim (Last.base P)=dim ((Last.base P).comap jetsToFour):=by
  change _=dim (Last.base (Last.base P))
  rw[twice,hd]
  exact(show dim (jetIdeal P)=2 from hp.jets).symm
 obtain⟨d,hu,hq⟩:=projection_floor hc jetsToFour he h
 let A:=standard (Fin 3) Ω
 let B:=carry jetsToFour A
 let D:=jetCarry A
 have ha:Good A:=standard_good ..
 have hb:Good B:=carry_good _ ha
 have hD:Good D:=carry_good _ ha
 have ht:=hq [A,A] (((show ProperList [] by simp[ProperList]).cons ha).cons ha) (by rw[←he,hd];exact le_rfl)
 change mixed (Last.base P) [B,B]=(d:ℚ)*mixed (Last.base (Last.base P)) [A,A] at ht
 rw[twice] at ht
 have hm:=Last.cylinder_bound hp.prime (by rw[hd,hp.size])
  (((show ProperList [] by simp[ProperList]).cons hb).cons hb) (show dim (Last.base P)≤2 from hd.le)
 change mixed (Last.base P) [B,B]≤ mixed P [Last.ray Ω 4,
  carry fourToFive (carry jetsToFour A),carry fourToFive (carry jetsToFour A)] at hm
 have hr:Last.ray Ω 4=T:=T_varied.symm
 rw[ht,hr,twice_carry,
  mixed_perm (I:=P) ((repeat_pair hD hD).cons T_good) hp.size.le
   ((List.Perm.swap _ _ [D]).trans ((List.Perm.swap _ _ []).cons D)),
  j.second _ _ ha ha] at hm
 have hh:=deg_positive (hp.prime.comap fromJet).ne_top ha (standard_ample _ _)
 change 0<deg (jetIdeal P) A at hh
 rw[deg,show dim (jetIdeal P)=2 from hp.jets] at hh
 have hl:a<d:=hu
 exact(mul_lt_mul_of_pos_right (Nat.cast_lt (α:=ℚ) |>.mpr hl) hh).not_ge hm
end
/- IrisEchoRelation -/
section
open Finset
variable{r:Fin (a+1)→JetRing}
def test(r:Fin (a+1)→JetRing)(j:Fin 5):=
 ∑i,fromJet (r i)*v j^i.val
theorem exists_test(hp:Parent P false)(hd:dim (Last.base P)=2)
  {f:JetRing}{b:ℕ}(j:JetLaw P f b a):
  ∃r:Fin (a+1)→JetRing,test r 3∈P∧ ∃i,r i∉jetIdeal P:=by
 have h:=floor hp hd j
 unfold PowersFree at h
 push Not at h
 obtain⟨r,hr,i,hi⟩:=h
 refine⟨r,?_,i,?_⟩
 · change fourToFive _∈P at hr
   rw[map_sum] at hr
   simpa only[test,map_mul,map_pow,←AlgHom.comp_apply,compose,
    show fourToFive (v 3)=v 3 from rename_X ..] using hr
 change r i∉Last.base (Last.base P) at hi
 rwa[twice] at hi
theorem lifted_coeff(r:Fin (a+1)→JetRing)(i:Fin (a+1)):
  (Last.roll Ω 4 (test r 4)).coeff i.val=jetsToFour (r i):=by
 have hx:Last.roll Ω 4 (v 4)=Polynomial.X:=Last.roll_X
 have hh (u:JetRing):Last.roll Ω 4 (fromJet u)=Polynomial.C (jetsToFour u):=by
  rw[←compose,AlgHom.comp_apply,fourToFive,Last.incl,Last.roll_rename]
 simp only[test,map_sum,map_mul,map_pow,hx,hh,Polynomial.finsetSum_coeff,
  Polynomial.coeff_C_mul_X_pow]
 rw[sum_eq_single i]
 · simp
 · intro j _ he
   simp[Fin.val_ne_of_ne he,Fin.val_ne_of_ne he.symm]
 simp
theorem independent(hp:Parent P false)(hd:dim (Last.base P)=2)
  (h:∃i,r i∉jetIdeal P):test r 4∉P:=by
 intro hu
 rw[←Last.cylinder_of_dim hp.prime (by rw[hp.size,hd];decide),Last.cylinder_mem] at hu
 obtain⟨i,hi⟩:=h
 rw[←twice] at hi
 exact hi (by change jetsToFour (r i)∈Last.base P;simpa only[lifted_coeff] using hu i.val)
theorem test_flip(r:Fin (a+1)→JetRing)(j:Fin 5):
  twist (test r j)=test (part _ ∘ r) (rev j):=by
 simp only[test,map_sum,map_mul,map_pow,twist_var,Function.comp_apply,jet_compat]
end
/- IrisEchoSeparate -/
section
variable{Q:Ideal R}
theorem separate(hp:Parent P false)(hq:Parent Q false)
  (he:jetIdeal P≠jetIdeal Q)(i:Fin 5)(a:ℕ):
  ∃r:Fin (a+1)→JetRing,test r i∈P∧test r i∉Q:=by
 have hn:¬ jetIdeal P≤jetIdeal Q:=fun h=>he (prime_eq_of_dim
  (hp.prime.comap fromJet) (hq.prime.comap fromJet).ne_top h
  ((show dim (jetIdeal P)=2 from hp.jets).trans
   (show dim (jetIdeal Q)=2 from hq.jets).symm).le)
 obtain⟨f,hf,hh⟩:=Set.not_subset.mp (show ¬ (jetIdeal P:Set JetRing)⊆jetIdeal Q from hn)
 refine⟨fun k=>if k=0 then f else 0,?_⟩
 have ht:test (a:=a) (fun k=>if k=0 then f else 0) i=fromJet f:=by
  unfold test
  rw[Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp[hj]
  simp
 rw[ht]
 exact⟨hf,hh⟩
theorem opposites(hp:Parent P false)(hd:dim (Last.base P)=2)
  {f:JetRing}{b:ℕ}(j:JetLaw P f b a):
  (∃r:Fin (a+1)→JetRing,test r 3∈P∧test r 3∉image twist P) ∧
  (∃r:Fin (a+1)→JetRing,test r 4∈image twist P∧test r 4∉P):=by
 by_cases he:jetIdeal P=jetIdeal (image twist P)
 · obtain⟨r,hr,i,hi⟩:=exists_test hp hd j
   constructor
   · let w:=(part (Fin 3)).symm ∘ r
     have hw:test r 3=twist (test w 4):=by
      rw[test_flip,show part _ ∘ w=r by funext k;exact(part _).apply_symm_apply _]
      rfl
     refine⟨r,hr,?_⟩
     rw[hw,mem_image]
     apply independent hp hd
     refine⟨i,fun h=>hi ?_⟩
     rw[he,jet_image]
     exact h
   refine⟨part _ ∘ r,?_,independent hp hd ⟨i,?_⟩⟩
   · rw[show(4:Fin 5)=rev 3 by decide,←test_flip,mem_image]
     exact hr
   rw[he,jet_image,Function.comp_apply,mem_image]
   exact hi
 exact⟨separate hp (parent hp) he _ _,separate (parent hp) hp (Ne.symm he) _ _⟩
end
/- IrisEchoCharge -/
section
variable{A:System}{i:Fin 5}
theorem jet_cap(f:JetRing){n:ℕ}
  (hn:wt (jetF slots) (fromJet f)+wt (idxF slots) (fromJet f)≤n):
  fromJet f ∈ «Y»^n := by
 rw [«Y»,show 28896=2*14448 from rfl,box_power_eq slots (by decide : 2*14448 ≤ 88024),
  box_mem slots]
 refine⟨by omega,by omega,fun i=> ?_⟩
 rw[seed_wt]
 fin_cases i
 · exact(fixed_jet f).1.le.trans (Nat.zero_le _)
 exact(fixed_jet f).2.le.trans (Nat.zero_le _)
theorem test_cost(r:Fin (a+1)→JetRing)(h:Good A)(hi:v i∈A):
  ∃ n : ℕ, test r i ∈ «Y»^n * A^a := by
 let u (j:Fin (a+1)):=wt (jetF slots) (fromJet (r j))+wt (idxF slots) (fromJet (r j))
 refine⟨Finset.univ.sup u,Submodule.sum_mem _ (fun j hj=> ?_)⟩
 exact Submodule.mul_mem_mul (jet_cap _ (Finset.le_sup (f:=u) hj))
  (power_inc h.1 (show j.val≤a from Nat.le_of_lt_succ j.isLt) (A.pow_mem_pow hi _))
theorem fee_left(hp:Parent P false)(hz:degreeI P=0)(n a:ℕ):
  mixed P [«Y»^n*T^a,«Y»,S] = a*(degreeG P*88024) := by
 have h:=repeat_pair jet_good S_good
 rw[mixed_mul h hp.size.le (jet_good.pow n) (T_good.pow a),
  mixed_pow h hp.size.le jet_good,mixed_pow h hp.size.le T_good,
  mixed_perm (h.cons T_good) hp.size.le
   ((List.Perm.swap _ _ [S]).trans ((List.Perm.swap _ _ []).cons «Y»))]
 unfold degreeG
 unfold degreeI at hz
 exact by rw[(div_eq_zero_iff.mp hz).resolve_right (by norm_num)];ring
theorem fee_right(hp:Parent P false)(hz:degreeJ P=0)(n a:ℕ):
  mixed P [«Y»^n*S^a,«Y»,T] = a*(degreeG P*88024) := by
 have h:=repeat_pair jet_good T_good
 rw[mixed_mul h hp.size.le (jet_good.pow n) (S_good.pow a),
  mixed_pow h hp.size.le jet_good,mixed_pow h hp.size.le S_good,
  mixed_perm (h.cons S_good) hp.size.le (List.Perm.swap _ _ [T])]
 unfold degreeG
 unfold degreeJ at hz
 exact by rw[(div_eq_zero_iff.mp hz).resolve_right (by norm_num)];ring
end
section
open Finset
open scoped Classical
/- IrisEchoList -/
section
variable{L:List (Ideal R)}{U:Finset (Ideal R)}{A B:System}{y:ℚ}
theorem subsum{ι:Type}{s:List ι}{t:Finset ι}{f:ι→ℚ}
  (h:∀i∈t,i∈s)(hn:∀i∈s,0≤f i):
  ∑i∈t,f i≤(s.map f).sum:=by
 induction s generalizing t with
 | nil=>
  have:t= ∅ := eq_empty_iff_forall_notMem.mpr (fun i hi=>by simpa using h i hi)
  simp[this]
 | cons i s ih=>
  have ht:∀j∈s,0≤f j:=fun j hj=>hn _ (List.mem_cons_of_mem i hj)
  rw[List.map_cons,List.sum_cons]
  by_cases hi:i∈t
  · rw[←add_sum_erase t _ hi]
    apply add_le_add (le_refl _) (ih _ ht)
    intro j hj
    have hh:=mem_erase.mp hj
    exact(List.mem_cons.mp (h _ hh.2)).resolve_left hh.1
  refine le_trans (ih ?_ ht) (le_add_of_nonneg_left (hn i (by simp)))
  intro j hj
  exact(List.mem_cons.mp (h _ hj)).resolve_left (by rintro rfl;exact hi hj)
theorem list_fee(q:Divisor P F 2 L)(ht:∀C∈U,C∈L)
  (ha:Good A)(hb:Good B)(hf:F∈B)
  (he : mixed P [B,«Y»,A] = y*(degreeG P*88024)) :
  (∑ C ∈ U, mixed C [«Y»,A]/88024) ≤ y*degreeG P := by
 have h := (subsum ht (f:=fun C => mixed C [«Y»,A]) (fun C h =>
  mixed_nonneg (repeat_pair jet_good ha) (q.has C h).2.2.2.le)).trans
   (q.globals _ _ (repeat_pair jet_good ha) rfl hb hf)
 rw[he] at h
 rw[←Finset.sum_div]
 linarith only[h]
def Joint(P Q M:Ideal R):Prop:=M.IsPrime∧P⊔Q≤M∧2≤dim M
theorem captured{Q M:Ideal R}(hp:Parent P false)(q:Divisor P F 2 L)
  (he:F∈Q)(hn:F∉P)(hh:Joint P Q M):
  M∈L:=by
 obtain⟨hm,hl,hd⟩:=hh
 obtain⟨h₁,h₂⟩:=sup_le_iff.mp hl
 apply q.full M hm h₁ (h₂ he)
 have hu:¬ 3≤dim M:=fun h=>
  hn ((prime_eq_of_dim hp.prime hm.ne_top h₁ (hp.size.le.trans h)) ▸ h₂ he)
 omega
end
/- IrisEchoLedger -/
section
structure Ledger(P Q:Ideal R) (u:ℕ) (U:Finset (Ideal R)):Prop where
 has:∀M∈U,M.IsPrime∧P⊔Q≤M∧dim M=2
 all:∀M,Joint P Q M→M∈U
 left: ∑M∈U,surfaceH M≤u*degreeG P
 right: ∑M∈U,surfaceJ M≤u*degreeG P
theorem ledger(hp:Parent P false)(hd:dim (Last.base P)=2)
  (hi:degreeI P=0){f:JetRing}{b:ℕ}(j:JetLaw P f b a):
  ∃U,Ledger P (image twist P) a U:=by
 obtain⟨⟨u,hu,hu'⟩,w,hw,hw'⟩:=opposites hp hd j
 have hq:=parent hp
 obtain⟨L,hL⟩:=proper_cut hp.prime hw' (show dim P=2+1 from hp.size)
 obtain⟨K,hK⟩:=proper_cut hq.prime hu' (show dim (image twist P)=2+1 from hq.size)
 let U:=L.toFinset ∩ K.toFinset
 have h₀ (M:Ideal R):M∈U↔M∈L∧M∈K:=by simp[U]
 refine⟨U,?_,?_,?_,?_⟩
 · intro M hm
   obtain⟨h,h'⟩:=(h₀ _).mp hm
   obtain⟨h₁,h₂,_,h₄⟩:=hL.has _ h
   exact⟨h₁,sup_le h₂ (hK.has _ h').2.1,h₄⟩
 · intro M hm
   have hn:Joint (image twist P) P M:=by rwa[Joint,sup_comm]
   exact(h₀ _).mpr ⟨captured hp hL hw hw' hm,captured hq hK hu hu' hn⟩
 · obtain⟨n,hn⟩:=test_cost w T_good
    (show v 4∈T by rw[T_varied];exact varied_var _)
   exact list_fee hL (fun M hm=>((h₀ M).mp hm).1) S_good
    ((jet_good.pow n).mul (T_good.pow a)) hn (fee_left hp hi n a)
 obtain⟨n,hn⟩:=test_cost u S_good
  (show v 3∈S by rw[S_varied];exact varied_var _)
 have ht:=list_fee hK (fun M (hm:M∈U)=>((h₀ M).mp hm).2) T_good
  ((jet_good.pow n).mul (S_good.pow a)) hn (fee_right hq ((degree_j hp.size).trans hi) n a)
 rw[degree_g hp.size] at ht
 exact ht
end
end
section
variable{M:Ideal R}
/- IrisEchoBranch -/
section
theorem cylinder_not_graph(J:Ideal Four)(h:J.IsPrime)(n:ℕ):
  v 3^n-v 4∉Last.cyl J:=by
 intro hn
 have hh:Last.axes J (v 3^n-v 4)=0:=hn
 have h₀:(v 3:R)=fourToFive (v 3):=by rw[fourToFive,Last.incl,rename_X];rfl
 have h₁:Last.axes J (v 4)=Polynomial.X:=Last.axes_t _
 rw[map_sub,map_pow,h₀,Last.axes_incl,h₁,sub_eq_zero,←map_pow] at hh
 exact Polynomial.X_ne_C _ hh.symm
theorem fixed_test(hp:Parent P false)(hd:dim (Last.base P)=2)(hm:M.IsPrime)
  (hl:P≤M)(hs:dim M=2)(hg:pEquation∈M)
  (f:R)(hf:planeB f=0):f∈M↔f∈P:=by
 have hh:(Last.base M).IsPrime:=hm.comap _
 have hu:dim M≤dim (Last.base M):=by
  by_contra! he
  exact cylinder_not_graph _ hh p7000 ((Last.cylinder_of_dim hm he).symm ▸ hg)
 obtain⟨g,rfl⟩:=to_base hf
 change g∈Last.base M↔g∈Last.base P
 rw[prime_eq_of_dim (I:=Last.base P) (hp.prime.comap _) hh.ne_top
  (show Last.base P≤Last.base M from fun _ h=>hl h) (by omega)]
theorem read_branch(hp:Parent P false)(hd:dim (Last.base P)=2)(hm:M.IsPrime)
  (hl:P≤M)(hs:dim M=2)(hg:pEquation∈M)
  (p:PlaneLaw P F d)(hb:planeB F=0):Branch M F∧Nonconstant M 3:=by
 have hw:=fixed_test hp hd hm hl hs hg
 refine⟨⟨p.prime,p.free,hb,fun f h h'=>(hw f h').trans (p.test f h)⟩,?_⟩
 intro c hc
 apply seed_first hp.seeds c
 exact(hw _ (by
  apply Nat.eq_zero_of_le_zero
  exact(degreeOf_sub_le ..).trans (max_le (degreeOf_X_of_ne Dp).le
   (degreeOf_C ..).le))).mp hc
end
/- IrisEchoNotGraph -/
section
theorem different(p:PlaneLaw P F d)(ha:1≤planeA F)(hb:planeB F=0):
  twist F∉P:=by
 intro hm
 have hw:MvPolynomial.degreeOf 2 (twist F)=0:=(twist_deg F 2).trans p.free
 have ht:planeA (twist F)=0:=(twist_deg F 4).trans hb
 have e:=(p.test _ hw).mp hm
 have hh:=var_dvd 3 e ((map_ne_zero_iff _ twist.injective).mpr p.prime.ne_zero)
 exact(not_le_of_gt ha) ((show planeA F≤planeA (twist F) from hh).trans_eq ht)
theorem echo_upper(hp:Parent P false)(p:PlaneLaw P F d)
  (ha:1≤planeA F)(hb:planeB F=0)
  (hm:M.IsPrime)(hl:P≤M)(hz:twist F∈M)(hs:dim M=2):
  mixed M [frame 1 1,T]≤planeX F*((d:ℚ)*planeA F):=by
 have hw:MvPolynomial.degreeOf 2 (twist F)=0:=(twist_deg F 2).trans p.free
 have ht:planeA (twist F)=0:=(twist_deg F 4).trans hb
 have hu:planeY (twist F)=planeY F:=twist_deg F 1
 have hh:=slab_mem (twist_width F).le (hu.le.trans p.xy) hw ht.le
  (show planeB (twist F)≤planeA F from (twist_deg F 3).le)
 have he:=repeat_pair (frame_good 1 1) T_good
 apply(component_cut hp.prime hp.size (different p ha hb) hm hs
  hl hz
  he rfl (slab_good ..) hh).trans
 rw[slab_mixed he hp.size.le le_rfl,reverse_zero hp (frame_good ..),p.second]
 simp
theorem avoids(hp:Parent P false)(hd:dim (Last.base P)=2)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (ha:1≤planeA F)(hb:planeB F=0)(hx:(planeX F:ℚ)*degreeJ P≤570000000)
  (hm:M.IsPrime)(hl:P≤M)(hz:twist F∈M)(hs:dim M=2):
  pEquation∉M:=by
 intro hg
 obtain⟨b,h₀⟩:=read_branch hp hd hm hl hs hg p hb
 have hu:=(b.lower hm hs h₀ (show v 3^p7000-v 4∈M from hg)
  Dp).trans (echo_upper hp p ha hb hm hl hz hs)
 have hh:=(mul_le_mul_of_nonneg_left (p.lowerJ hp.prime hp.size hv)
  (Nat.cast_nonneg (planeX F))).trans hx
 norm_num[p7000,θ] at hh hu
 linarith only[hu,hh]
end
end
/- IrisEchoSeed -/
section
variable{M J:Ideal R}{L:List (Ideal R)}
theorem graph_jet_bound(hp:Parent P false)(k:Divisor P pEquation 2 L)
  (hm:M∈L){A:System}(ha:Good A):mixed M [A,S]≤ mixed P [A,S,T]:=by
 rw[←graph_seed hp.prime hp.size (seed_first hp.seeds) ha]
 exact(Geo.list_bound (f:=fun J=>mixed J [A,S]) hm (fun J hj=>
  positive2 (k.has J hj).2.2.2.le ha S_good)).trans (graph_bound k hp.size ha S_good)
theorem graph_law(p:PlaneLaw P F 1):
  put Ω p7000 (twist F)∈slab (planeX F) (planeY F)
   (planeA (put Ω p7000 (twist F))) 0:=by
 apply slab_mem ((put_width _ _).trans (twist_width F).le)
  ((put_degree (by decide:(1:Fin 5)<3) _ _).trans (twist_deg F 1).le)
  _ le_rfl (put_free ..).le
 exact Nat.eq_zero_of_le_zero ((put_degree (by decide:(2:Fin 5)<3) _ _).trans
  ((twist_deg F 2).trans p.free).le)
theorem line_budget(hp:Parent P false)(p:PlaneLaw P F 1)(k:Divisor P pEquation 2 L)
  (hm:M∈L)(hj:J.IsPrime)(hd:dim J=1)(hl:M≤J)(hz:twist F∈J)
  (hs:Nonconstant M 3)(hu:twist F∉M):
  lineN J≤Plane.area (planeX F) (planeY F):=by
 obtain⟨hi,_,he,h₂⟩:=k.has M hm
 have he':v 3^p7000-v 4∈M:=he
 have hh:=component_cut hi h₂ (show put Ω p7000 (twist F)∉M from
  fun h=>hu ((put_mem he' _).mp h)) hj hd hl ((put_mem (hl he') _).mpr hz)
  (proper1 S_good) rfl (slab_good ..) (graph_law p)
 rw[slab_mixed (proper1 S_good) h₂.le p.xy,first_square hi h₂ hs,Nat.cast_zero] at hh
 have hx:=(graph_jet_bound hp k hm (frame_good 1 1)).trans_eq p.total
 have hy:=(graph_jet_bound hp k hm axisU_good).trans_eq p.value
 have h₀:(planeY F:ℚ)≤planeX F:=by exact_mod_cast p.xy
 unfold lineN Plane.area
 norm_num at hx hy
 linarith only[hh,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (planeY F)),
  mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr h₀)]
end
/- IrisEchoData -/
section
structure Data(P:Ideal R) (F:R):Prop where
 host:Parent P false
 base:dim (Last.base P)=2
 plane:dim (planeIdeal P)=3
 law:PlaneLaw P F 1
 first:1≤planeA F
 second:planeB F=0
 slope:1≤planeY F
 small:planeX F≤2100
 budget:(planeX F:ℚ)*degreeJ P≤570000000
variable{J M:Ideal R}
theorem Data.proper(e:Data P F)(hm:M.IsPrime)(hl:P⊔image twist P≤M)
  (hs:dim M=2):pEquation∉M:=
 avoids e.host e.base e.plane e.law e.first e.second e.budget hm (sup_le_iff.mp hl).1
  ((sup_le_iff.mp hl).2 ((mem_image _ _ _).mpr e.law.mem)) hs
theorem Data.horizontal(e:Data P F)(hj:J.IsPrime)(hd:dim J=1)
  (hl:P⊔image twist P≤J)(he:pEquation∈J):
  (∃M,M.IsPrime∧Nonconstant M 3∧Branch M F∧M≤J) ∧
   lineN J≤Plane.area (planeX F) (planeY F)∧lineN J<p7000:=by
 obtain⟨L,hL⟩:=proper_cut e.host.prime (graph_proper e.host.seeds)
  (show dim P=2+1 from e.host.size)
 obtain⟨M,hm,h₀⟩:=div_hit hL e.host.prime e.host.size (graph_proper e.host.seeds) hj
  (sup_le_iff.mp hl).1 he
 obtain⟨hp,hu,hg,hs⟩:=hL.has M hm
 obtain⟨b,h⟩:=read_branch e.host e.base hp hu hs hg e.law e.second
 have hn:twist F∉M:=fun hz=>
  avoids e.host e.base e.plane e.law e.first e.second e.budget hp hu hz hs hg
 have hh:=line_budget e.host e.law hL hm hj hd h₀
  ((sup_le_iff.mp hl).2 ((mem_image _ _ _).mpr e.law.mem)) h hn
 refine⟨⟨M,hp,h,b,h₀⟩,hh,hh.trans_lt ?_⟩
 have hx:(planeX F:ℚ)≤2100:=by exact_mod_cast e.small
 have hy:(planeY F:ℚ)≤2100:=by exact_mod_cast e.law.xy.trans e.small
 norm_num[p7000,Plane.area]
 linarith only[sq_nonneg (planeY F:ℚ),mul_le_mul hx hy (Nat.cast_nonneg _) (by norm_num)]
theorem Data.price(e:Data P F):Plane.fee θ (planeX F) (planeY F)≤degreeG P:=by
 simpa only[Plane.fee,Nat.cast_one,one_mul] using e.law.lowerG e.host.size
end
/- IrisEchoRoom -/
section
theorem Data.one(e:Data P F):1≤degreeG P:=e.law.one_le e.host.size e.slope
theorem Data.room(e:Data P F){n:ℚ}(hn:n≤Plane.area (planeX F) (planeY F)):
  Plane.Room θ (planeX F) (planeY F) n ((Plane.fee θ (planeX F) (planeY F))/Plane.a θ):=by
 have hx:=Nat.cast_nonneg (α:=ℚ) (planeX F)
 have hy:=Nat.cast_nonneg (α:=ℚ) (planeY F)
 have hv:(planeY F:ℚ)≤planeX F:=by exact_mod_cast e.law.xy
 have hf:=hy.trans (Dual.slope.le_fee hv)
 have hp:=Dual.slope.ap
 have hd:(Plane.fee θ (planeX F) (planeY F))≤(Plane.fee θ (planeX F) (planeY F))/Plane.a θ*Plane.a θ:=le_of_eq (div_mul_cancel₀ _ hp.ne').symm
 refine⟨Dual.slope.horizontal hx hy hd,Dual.slope.vertical hv hy hd,?_,?_⟩
 · apply le_of_mul_le_mul_right _ hp
   linarith only[Plane.area_square θ (planeX F) (planeY F),
    mul_le_mul_of_nonneg_right hd hf,mul_le_mul_of_nonneg_right hn hp.le,
    mul_nonneg hx hp.le,mul_nonneg hy hp.le]
 intro _
 apply le_of_mul_le_mul_right _ hp
 linarith only[Dual.slope.area_gap hx hy,mul_le_mul_of_nonneg_right hd hx,
  mul_le_mul_of_nonneg_right hn hp.le,mul_nonneg hx hp.le]
theorem Data.allowed(e:Data P F):1≤(Plane.fee θ (planeX F) (planeY F))/Plane.a θ:=by
 rw[le_div_iff₀ Dual.slope.ap,one_mul]
 have hh:(1:ℚ)≤planeY F:=by exact_mod_cast e.slope
 have hx:(planeY F:ℚ)≤planeX F:=by exact_mod_cast e.law.xy
 exact Dual.slope.a_le.trans (Dual.slope.lt.le.trans (hh.trans (Dual.slope.le_fee hx)))
theorem Data.rate(e:Data P F){c:Phase}(hl:(c.L:ℚ)≤c.L₂*Plane.a θ):
  reciprocal (c.L₂*degreeG P)≤reciprocal (c.L*((Plane.fee θ (planeX F) (planeY F))/Plane.a θ)):=by
 apply reciprocal_anti
 rw[←mul_div_assoc,div_le_iff₀ Dual.slope.ap]
 have ht:=mul_le_mul_of_nonneg_left e.price (Nat.cast_nonneg (α:=ℚ) c.L)
 linarith only[ht,mul_le_mul_of_nonneg_right hl ((by norm_num:(0:ℚ)≤1).trans e.one)]
end
/- IrisEchoPrice -/
section
open Module
variable{J:Ideal R}{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{c:Phase}
theorem Data.line(e:Data P F)(hj:J.IsPrime)(hd:dim J=1)
  (hl:P⊔image twist P≤J)(he:pEquation∈J)
  (hs:Nonconstant J 3)(hu:Nonconstant J 0)
  (hz:On g s J Γ)(pk:naf3 g s t h)(ht:Tuning72 c h)(hΓ:Γ⊆t)
  (hw:(c.L:ℚ)≤c.L₂*Plane.a θ):
  reciprocal (c.L₂*degreeG P)*Γ.card≤(Plane.fee θ (planeX F) (planeY F))/Plane.a θ*lineH J:=by
 obtain⟨⟨M,hm,h₀,b,h₁⟩,hn,hp⟩:=e.horizontal hj hd hl he
 obtain⟨A,hA,hy,hx,ha⟩:=b.over hm h₀
 apply via_line hj hd hs
 intro E _ _ _ _ _ f hf
 apply via_line (show(projected true J).IsPrime from hj.comap _)
  (projected_line hj hd hs true) (projected_varies hs true)
 intro E' _ _ _ _ _ f' hf'
 have hr:Plane.Room θ (Plane.total A) A.natDegree (finrank (Generic 1) E')
   ((Plane.fee θ (planeX F) (planeY F))/Plane.a θ):=by
  rw[hx,hy,←hf'.degree]
  exact e.room ((line_projection_le hj hd hs true).trans hn)
 obtain⟨l,w,hL,hW,hfit⟩:=hr.span hA (hf'.plane_zero (h₁ b.mem) b.free ha)
  (by rw[hy];exact e.slope) (hf'.adjoin_pair he)
 have htop:lifted f' (max 1 l) w= ⊤ :=
  top_unique (hfit.ge.trans ((lift_plane f').trans (lifted_order (le_max_right _ _) le_rfl)))
 refine(mul_le_mul_of_nonneg_right (e.rate hw) (Nat.cast_nonneg _)).trans
  (hf.nc6C hd.le hu hz pk ht hΓ hp (le_max_left _ _) ?_ ?_ hf' htop)
 · rw[Nat.cast_max,Nat.cast_one]
   exact max_le e.allowed hL
 norm_num[θ] at hW ⊢
 linarith only[hW]
end
/- IrisEchoSpot -/
section
theorem from_width(f:Four)(a:Fin 4 →₀ ℕ)(ha:a∈f.support):
  a 0+a 1+a 2≤planeX (fourToFive f):=by
 have he:Finsupp.mapDomain Fin.castSucc a∈(fourToFive f).support:=by
  rw[fourToFive,Last.incl,support_rename_of_injective (Fin.castSucc_injective 4)]
  exact Finset.mem_image.mpr ⟨a,ha,rfl⟩
 have hh:=Finset.le_sup (f:=jetF slots) he
 change Finsupp.mapDomain Fin.castSucc a (Fin.castSucc 0) +
  Finsupp.mapDomain Fin.castSucc a (Fin.castSucc 1) +
  Finsupp.mapDomain Fin.castSucc a (Fin.castSucc 2)≤_ at hh
 simp only[Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4)] at hh
 exact hh
theorem anchor_zero(f:Four)(i:ℕ)(hw:degreeOf 2 (fourToFive f)=0):
  degreeOf 2 (fromJet ((Last.roll Ω 3 f).coeff i))=0 ∧
  planeX (fromJet ((Last.roll Ω 3 f).coeff i))≤planeX (fourToFive f):=by
 have he:degreeOf (Fin.castSucc (2:Fin 4)) (fourToFive f)=degreeOf 2 f:=
  degreeOf_rename_of_injective (Fin.castSucc_injective 4) _
 have hn:degreeOf 2 f=0:=he.symm.trans hw
 let g:=(Last.roll Ω 3 f).coeff i
 constructor
 · change degreeOf (xSlot slots 2) (rename (xSlot slots) g)=0
   rw[degreeOf_rename_of_injective jet_inj]
   apply Nat.eq_zero_of_le_zero
   apply degreeOf_le_iff.mpr
   intro m hm
   obtain⟨u,hu,h₀⟩:=Last.roll_support hm
   rw[h₀]
   exact degreeOf_le_iff.mp hn.le _ hu
 rw[jet_width,totalDegree]
 apply Finset.sup_le
 intro m hm
 obtain⟨u,hu,h₀⟩:=Last.roll_support hm
 rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_three,h₀,h₀,h₀]
 exact from_width f _ hu
theorem anchor(e:Data P F):∃f:JetRing,fromJet f∉P ∧
  fromJet f∈slab (planeX F) (planeX F) 0 0 ∧
  ∀J:Ideal R,F∈J→ Last.cyl (jetIdeal J)=Last.base J→f∈jetIdeal J:=by
 obtain⟨w,rfl⟩:=to_base e.second
 have hn:w≠0:=fun h=>e.law.prime.ne_zero (by rw[h,map_zero])
 have hh:Last.roll Ω 3 w≠0:=
  (map_ne_zero_iff _ (Last.roll Ω 3).injective).mpr hn
 let i:=(Last.roll Ω 3 w).natDegree
 let f:=(Last.roll Ω 3 w).coeff i
 have hf:f≠0:=Polynomial.leadingCoeff_ne_zero.mpr hh
 have h₀:fromJet f≠0:=(map_ne_zero_iff _ (rename_injective _ jet_inj)).mpr hf
 obtain⟨hu,hx⟩:=anchor_zero w i e.law.free
 refine⟨f,?_,?_,?_⟩
 · intro h
   have ht:=var_dvd 3 ((e.law.test _ hu).mp h) h₀
   rw[(fixed_jet f).1] at ht
   exact(not_le_of_gt e.first) ht
 · have hv:planeY (fromJet f)≤planeX (fromJet f):=by
    apply degreeOf_le_iff.mpr
    intro m hm
    exact(show m 1≤ m 0+m 1+m 2 by omega).trans (Finset.le_sup (f:=jetF slots) hm)
   exact slab_mem hx (hv.trans hx) hu (fixed_jet f).1.le (fixed_jet f).2.le
 intro J hj hJ
 have he:w∈Last.base J:=hj
 rw[←hJ,Last.cylinder_mem] at he
 exact he i
end
/- IrisEchoAnchor -/
section
variable{J M:Ideal R}
def Stationary(J:Ideal R):= ∀i:Fin 5,i≤2→ ¬ Nonconstant J i
open Algebra in
theorem fixed_jets{J:Ideal JetRing}(hj:J.IsPrime)(hh:∀i, ¬ (∀t:Ω,MvPolynomial.X i-C t∉J)):dim J=0:=by
 by_contra! hn
 have hd:0<dim J:=Nat.pos_of_ne_zero hn
 choose c hc using fun i=>not_forall_not.mp (hh i)
 let e:=aeval (R:=Ω) c
 let q:=Ideal.Quotient.mkₐ Ω J
 have he:(ofId Ω (JetRing ⧸ J)).comp e=q:=by
  ext i:1
  rw[AlgHom.comp_apply,MvPolynomial.aeval_X]
  have hh:q (MvPolynomial.X i-MvPolynomial.C (c i))=0:=
   Ideal.Quotient.eq_zero_iff_mem.mpr (hc i)
  rw[map_sub,sub_eq_zero] at hh
  exact hh.symm
 have he' (x:JetRing):e x=0↔x∈J:=by
  rw[←Ideal.Quotient.eq_zero_iff_mem]
  change e x=0↔q x=0
  rw[←he,AlgHom.comp_apply]
  exact(map_eq_zero_iff _ (ofId Ω (JetRing ⧸ J)).injective).symm
 let g:=Ideal.Quotient.liftₐ J e (fun x hx=>(he' x).mpr hx)
 have hi:Function.Injective g:=by
  apply(injective_iff_map_eq_zero g).mpr
  intro y hy
  obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective y
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((he' _).mp hy)
 have ht:=trdeg_le_of_injective g hi
 rw[quotient_dimension hj,show trdeg Ω Ω=0 from trdeg_eq_zero] at ht
 exact(not_le.mpr hd) (by exact_mod_cast ht)
theorem fixed_cyl(hj:J.IsPrime)(hd:dim J=1)(hg:pEquation∈J)
  (hs:Stationary J):
  Last.cyl (jetIdeal J)=Last.base J∧dim (Last.base J)=1:=by
 have h₁:(Last.base J).IsPrime:=hj.comap _
 have ht:dim J≤dim (Last.base J):=by
  by_contra! he
  exact cylinder_not_graph _ h₁ p7000 ((Last.cylinder_of_dim hj he).symm ▸ hg)
 have h₂:=dim_pullback fourToFive hj
 have he:dim (Last.base J)=1:=(ht.antisymm h₂).symm.trans hd
 have hz:dim (jetIdeal J)=0:=by
  apply fixed_jets (hj.comap fromJet)
  intro i hi
  apply hs (xSlot slots i) (by fin_cases i<;>decide)
  intro t ht
  apply hi t
  rw[Ideal.mem_comap,fromJet,map_sub,rename_X,rename_C]
  exact ht
 exact⟨by rw[←twice];exact Last.cylinder_of_dim h₁ (by rw[twice,hz,he];decide),he⟩
theorem cyl_mono{K L:Ideal Four}(h:K≤L):Last.cyl K≤Last.cyl L:=by
 intro f hf
 rw[Last.cylinder_mem] at hf ⊢
 exact fun i=>h (hf i)
theorem to_anchor(hp:Parent P false)(he:dim (Last.base P)=2)
  (hj:J.IsPrime)(hl:P≤J)(hd:dim J=1)
  (hg:pEquation∈J)(hs:Stationary J)(hv:Nonconstant J 3):
  let M:=Last.cyl (Last.base J)
  M.IsPrime∧P≤M∧M≤J∧dim M=2∧ ¬ Nonconstant M 0 ∧
  1≤ mixed M [S,T]:=by
 let M:=Last.cyl (Last.base J)
 have h₁:(Last.base J).IsPrime:=hj.comap _
 have hm:M.IsPrime:=Last.cylinder_prime h₁
 have hM:dim M=2:=by rw[show M=_ from rfl,Last.cylinder_dim h₁,(fixed_cyl hj hd hg hs).2]
 have h₀:M≤J:=Last.cyl_le _
 refine⟨hm,?_,h₀,hM,?_,?_⟩
 · have hh:Last.base P≤Last.base J:=fun _ h=>hl h
   exact(Last.cylinder_of_dim hp.prime (by rw[he,hp.size];decide)).ge.trans (cyl_mono hh)
 · obtain⟨c,hc⟩:=not_forall_not.mp (hs 0 Dp)
   intro hn
   apply hn c
   have hw:planeB (v 0-MvPolynomial.C c)=0:=Nat.eq_zero_of_le_zero
    ((degreeOf_sub_le ..).trans (max_le (degreeOf_X_of_ne Dp).le (degreeOf_C ..).le))
   obtain⟨u,hu⟩:=to_base hw
   rw[←hu] at hc ⊢
   change u∈Last.base M
   rw[show M=_ from rfl,Last.cyl_comap]
   exact hc
 have hx:Nonconstant M 3:=fun t h=>hv t (h₀ h)
 obtain⟨L,hL⟩:=proper_cut hm (show pEquation∉M from cylinder_not_graph _ h₁ p7000)
  (show dim M=1+1 from hM)
 have hu:=graph_mixed hL hM S_good
 rw[first_square hm hM hx,mul_zero,zero_add] at hu
 exact(lineN_pos hj hd hv).trans ((Geo.list_bound (f:=lineN) (hL.full J hj h₀ hg hd)
  (fun _ h=>lineN_nn (hL.has _ h).2.2.2.le)).trans hu)
end
/- IrisEchoSpotCost -/
section
open Finset
open scoped Classical
variable{J M:Ideal R}{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{c:Phase}
def excluded(P:Ideal R)(g:Decoders)(s:K)(Γ:Finset K):=
 Γ.filter (fun z=> ∃J:Ideal R,J.IsPrime∧dim J=1∧P≤J∧pEquation∈J ∧
  Nonconstant J 3∧Stationary J∧atPrime g s J z)
def marked(g:Decoders)(s:K)(Γ:Finset K)(M:Ideal R):=
 if ¬ Nonconstant M 0∧1≤ mixed M [S,T] then taken g s Γ M else ∅
theorem single_payment(hm:dim M=2)(pk:naf3 g s t h)(ht:Tuning72 c h)(hΓ:Γ⊆t):
  (marked g s Γ M).card≤ mixed M [S,T]:=by
 rw[marked]
 split
 · rename_i h₀
   exact(nbE7 (taken_on g s Γ M) h₀.1 pk ht ((taken_sub g s Γ M).trans hΓ)).trans h₀.2
 rw[card_empty,Nat.cast_zero]
 exact positive2 hm.le S_good T_good
theorem Data.excluded(e:Data P F)(pk:naf3 g s t h)(ht:Tuning72 c h)(hΓ:Γ⊆t):
  ((Echo.excluded P g s Γ).card:ℚ)≤(planeX F:ℚ)^2:=by
 obtain⟨f,hf,hc,hu⟩:=anchor e
 obtain⟨L,hL⟩:=proper_cut e.host.prime hf (show dim P=2+1 from e.host.size)
 have hh:=hL.globals [S,T] _ (repeat_pair S_good T_good) rfl (slab_good ..) hc
 rw[slab_mixed (repeat_pair S_good T_good) e.host.size.le le_rfl,e.law.total] at hh
 have hm:((Echo.excluded P g s Γ).card:ℚ)≤(L.map (fun M=>mixed M [S,T])).sum:=by
  rw[←one_mul (((Echo.excluded P g s Γ).card:ℚ))]
  refine list_count (f:=marked g s Γ) ?_ zero_le_one ?_
  · intro z hz
    obtain⟨hz,J,hj,hd,hl,hg,hs,hv,ha⟩:=mem_filter.mp hz
    obtain⟨hp,hn,hr,he,h₀,h₁⟩:=to_anchor e.host e.base hj hl hd hg hv hs
    have hw:fromJet f∈Last.cyl (Last.base J):=by
     change f∈jetIdeal (Last.cyl (Last.base J))
     rw[←twice,Last.cyl_comap,twice]
     exact hu J (hl e.law.mem) (fixed_cyl hj hd hg hv).1
    refine⟨_,hL.full _ hp hn hw he,?_⟩
    rw[marked,ite_eq_left ⟨h₀,h₁⟩]
    exact mem_filter.mpr ⟨hz,fun _ h=>ha _ (hr h)⟩
  intro M hm
  rw[one_mul]
  exact single_payment (hL.has _ hm).2.2.2 pk ht hΓ
 norm_num at hh
 linarith only[hh,hm]
end
section
open Module Submodule
variable{J M:Ideal R}{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{c:Phase}
/- IrisEchoVertical -/
section
theorem vertical_jet(hj:J.IsPrime)(hd:dim J=1)(hz:On g s J Γ)
  (h₀:(Γ.card:ℚ)≤1)(hn:¬Stationary J):
  (Γ.card:ℚ)≤7*lineH J:=by
 rcases Γ.eq_empty_or_nonempty with h|⟨z,hz'⟩
 · rw[h,Finset.card_empty,Nat.cast_zero]
   exact mul_nonneg (by norm_num) (lineH_nn hd.le)
 unfold Stationary at hn
 push Not at hn
 obtain⟨i,hi',hi⟩:=hn
 have hm:MvPolynomial.X i∈frame 1 2:=by
  fin_cases i
  · simpa only[pow_one,pow_zero,mul_one] using!
     (frame_mem (d:=1) (w:=2) (a:=1) (b:=0) (c:=0) Dp Dp)
  · simpa only[pow_one,pow_zero,mul_one,one_mul] using!
     (frame_mem (d:=1) (w:=2) (a:=0) (b:=1) (c:=0) Dp Dp)
  · simpa only[pow_one,pow_zero,mul_one,one_mul] using!
     (frame_mem (d:=1) (w:=2) (a:=0) (b:=0) (c:=1) Dp Dp)
  · exact(by decide:¬ (3:Fin 5)≤2) hi' |>.elim
  · exact(by decide:¬ (4:Fin 5)≤2) hi' |>.elim
 apply le_trans _ (mixed_frame_line (d:=1) (w:=2) hd.le (D:=7) (by norm_num) (by norm_num))
 apply point_cut hj hd.le (frame_good ..) (hi (point g s z i)) _ (point_injective g s) hz
 · intro x hx'
   have he:x=z:=Finset.card_le_one.mp (by exact_mod_cast h₀) x hx' z hz'
   simp[he]
 apply sub_mem hm
 rw[show MvPolynomial.C _=algebraMap Ω R _ from rfl,Algebra.algebraMap_eq_smul_one]
 exact smul_mem _ _ (frame_good 1 2).1
theorem Data.curve(e:Data P F)(hj:J.IsPrime)(hd:dim J=1)
  (hl:P⊔image twist P≤J)(he:pEquation∈J)
  (hz:On g s J Γ)(pk:naf3 g s t h)(ht:Tuning72 c h)(hΓ:Γ⊆t)
  (hw:(c.L:ℚ)≤c.L₂*Plane.a θ)
  (h₀:∀z∈Γ, ∀J:Ideal R,J.IsPrime→dim J=1→ P≤J→pEquation∈J →
   Nonconstant J 3→atPrime g s J z→ ¬Stationary J):
  reciprocal (c.L₂*degreeG P)*Γ.card≤(Plane.fee θ (planeX F) (planeY F))/Plane.a θ*lineH J:=by
 have hh (hx:(Γ.card:ℚ)≤7*lineH J):
   reciprocal (c.L₂*degreeG P)*Γ.card≤(Plane.fee θ (planeX F) (planeY F))/Plane.a θ*lineH J:=by
  have hu:=lineH_nn hd.le
  linarith only[hx,hu,mul_le_mul_of_nonneg_right e.allowed hu,
   mul_le_mul_of_nonneg_right (reciprocal_eighth (c.L₂*degreeG P)) (Nat.cast_nonneg (α:=ℚ) Γ.card)]
 by_cases hs:Nonconstant J 3
 · by_cases hu:Nonconstant J 0
   · exact e.line hj hd hl he hs hu hz pk ht hΓ hw
   apply hh
   rcases Γ.eq_empty_or_nonempty with h|⟨z,hz'⟩
   · rw[h,Finset.card_empty,Nat.cast_zero]
     exact mul_nonneg (by norm_num) (lineH_nn hd.le)
   exact vertical_jet hj hd hz (nbE7 hz hu pk ht hΓ)
    (h₀ z hz' J hj hd (sup_le_iff.mp hl).1 he hs (hz z hz'))
 exact hh (vertical hj hd he hs hz)
end
/- IrisEchoSurface -/
section
theorem Data.surface(e:Data P F)(hm:M.IsPrime)(hd:dim M=2)
  (hl:P⊔image twist P≤M)
  (hz:On g s M Γ)(pk:naf3 g s t h)(ht:Tuning72 c h)(hΓ:Γ⊆t)
  (hw:(c.L:ℚ)≤c.L₂*Plane.a θ)
  (h₀:∀z∈Γ, ∀J:Ideal R,J.IsPrime→dim J=1→ P≤J→pEquation∈J →
   Nonconstant J 3→atPrime g s J z→ ¬Stationary J):
  reciprocal (c.L₂*degreeG P)*Γ.card ≤
   (Plane.fee θ (planeX F) (planeY F))/Plane.a θ*(Census.p*surfaceH M+surfaceJ M):=by
 have hp:=e.proper hm hl hd
 obtain⟨L,hL⟩:=proper_cut hm hp (show dim M=1+1 from hd)
 have he (l:List (Ideal R)):
   (l.map (fun J=>(Plane.fee θ (planeX F) (planeY F))/Plane.a θ*lineH J)).sum =
    (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * ((l.map (fun J => mixed J [«Y»])).sum/88024) := by
  induction l with
  | nil=>simp
  | cons a l ih=>
   simp only[List.map_cons,List.sum_cons,ih]
   unfold lineH
   ring
 apply le_trans (div_sum hL hm hd hp hz (fun z _=>pEquation_zero g s z)
  (reciprocal_nn _) (price:=fun J=>(Plane.fee θ (planeX F) (planeY F))/Plane.a θ*lineH J) ?_)
 · rw[he]
   apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one e.allowed)
   unfold surfaceH surfaceJ
   rw[←p_eq,←mul_div_assoc,←add_div]
   exact div_le_div_of_nonneg_right (graph_mixed hL hd jet_good) (by norm_num)
 intro J hj Γ' hsub h'
 obtain⟨hJ,hj₁,hj₂,hj₃⟩:=hL.has J hj
 exact e.curve hJ hj₃ (hl.trans hj₁) hj₂ h' pk ht (hsub.trans hΓ) hw
  (fun z hz=>h₀ z (hsub hz))
end
/- IrisEchoCross -/
section
theorem cross_aux(hj:J.IsPrime)(hd:dim J=1)
  (m:ℕ)(hu:v 3^m-v 4∉J)(hz:On g s J Γ)
  (he:∀z∈Γ,aeval (R:=Ω) (point g s z) (v 3^m-v 4)=0):
  (Γ.card:ℚ)≤ m*lineN J+lineR J:=by
 have hh:=point_cut hj hd.le ((S_good.pow m).mul T_good) hu (graph_member m)
  (point_injective g s) hz he
 have hl:ProperList (K:=Ω) (L:=R) []:=by simp[ProperList]
 rw[mixed_mul hl hd.le (S_good.pow m) T_good,mixed_pow hl hd.le S_good] at hh
 exact hh
theorem opposite_nn(hd:dim J=1):0≤lineR J:=
 mixed_nonneg (proper1 T_good) hd.le
theorem cross(hj:J.IsPrime)(hd:dim J=1)(h₀:lineR J<Census.p)
  (hz:On g s J Γ):
  (Γ.card:ℚ)≤Census.p*lineN J+lineR J+7*lineH J:=by
 have hn:=lineN_nn hd.le
 have hr:=opposite_nn hd
 have hh:=lineH_nn hd.le
 by_cases he:pEquation∈J
 · have hs:¬Nonconstant J 3:=by
    intro hs
    have h:=(graph_cost hj hd hs he).1
    rw[h] at h₀
    linarith only[h₀,mul_le_mul_of_nonneg_left (lineN_pos hj hd hs)
     (show 0≤Census.p by norm_num[Census.p])]
   exact(vertical hj hd he hs hz).trans (le_add_of_nonneg_left
    (add_nonneg (mul_nonneg (by norm_num[Census.p]) hn) hr))
 have h:=cross_aux hj hd p7000 he hz (fun z _=>pEquation_zero g s z)
 rw[p_eq] at h
 exact h.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) hh))
end
section
open Finset
/- IrisEchoTally -/
section
theorem cross_total{C:Finset (Ideal R)}
  (has:∀J∈C,J.IsPrime∧P≤J∧image twist P≤J∧dim J=1)
  (hN:(∑J∈C,lineN J)≤degreeG P*degreeJ P/Link.c θ)
  (hR:(∑J∈C,lineR J)≤degreeG P*degreeJ P/Link.c θ)
  (hY : (∑ J ∈ C, mixed J [«Y»]) ≤ 88024*degreeJ P*degreeJ P / Link.c θ)
  (hg:degreeG P≤668)(hj:degreeG P*degreeJ P≤668*(142*(1460-668/2)))(hr:0≤degreeJ P)
  (g:Decoders)(s:K)(Γ:Finset K):
  (∑J∈C,((taken g s Γ J).card:ℚ)) ≤
   (Census.p+1)*degreeG P*degreeJ P/Link.c θ+7*degreeJ P^2/Link.c θ:=by
 have h₀:degreeG P*degreeJ P/Link.c θ<Census.p:=by
  have hu:=hj
  norm_num[Link.c,θ,Census.p]
  linarith only[hu]
 have h (J:Ideal R) (h:J∈C):((taken g s Γ J).card:ℚ) ≤
   Census.p*lineN J+lineR J+7*lineH J:=by
  obtain⟨hp,_,_,hd⟩:=has J h
  exact cross hp hd ((single_le_sum (f:=lineR)
   (fun j h'=>opposite_nn (has j h').2.2.2) h).trans_lt (hR.trans_lt h₀))
   (taken_on g s Γ J)
 apply(sum_le_sum h).trans
 simp only[sum_add_distrib,←mul_sum,lineH,←sum_div]
 apply(add_le_add (add_le_add (mul_le_mul_of_nonneg_left hN
  (show 0≤Census.p by norm_num[Census.p])) hR)
  (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hY
   (show(0:ℚ)≤88024 by norm_num)) (show(0:ℚ)≤7 by norm_num))).trans
 exact le_of_eq (by ring)
theorem Data.sheet_total{U:Finset (Ideal R)}(e:Data P F)
  (b:Ledger P (image twist P) a U)
  (pk:naf3 g s t h)(ht:Tuning72 c h)(hΓ:Γ⊆t)
  (hw:(c.L:ℚ)≤c.L₂*Plane.a θ)
  (h₀:∀z∈Γ, ∀J:Ideal R,J.IsPrime→dim J=1→ P≤J→pEquation∈J →
   Nonconstant J 3→atPrime g s J z→ ¬Stationary J):
  reciprocal (c.L₂*degreeG P)*(∑M∈U,((taken g s Γ M).card:ℚ)) ≤
   (Census.p+1)*degreeG P*(Plane.fee θ (planeX F) (planeY F))*a/Plane.a θ:=by
 rw[mul_sum]
 have h (M:Ideal R) (hm:M∈U):
   reciprocal (c.L₂*degreeG P)*(taken g s Γ M).card ≤
    (Plane.fee θ (planeX F) (planeY F))/Plane.a θ*(Census.p*surfaceH M+surfaceJ M):=by
  obtain⟨hM,h₁,h₂⟩:=b.has M hm
  exact e.surface hM h₂ h₁ (taken_on g s Γ M) pk ht ((taken_sub ..).trans hΓ) hw
   (fun z hz=>h₀ z (taken_sub _ _ _ _ hz))
 apply(sum_le_sum h).trans
 rw[←mul_sum,sum_add_distrib,←mul_sum]
 have h':=add_le_add (mul_le_mul_of_nonneg_left b.left
  (show 0≤Census.p by norm_num[Census.p])) b.right
 apply(mul_le_mul_of_nonneg_left h' (zero_le_one.trans e.allowed)).trans
 exact le_of_eq (by ring)
end
/- IrisEchoIncidence -/
section
open scoped Classical
theorem Data.incidence(e:Data P F)(hi:degreeI P=0)
  {f:JetRing}{b:ℕ}(j:JetLaw P f b a)
  (hg:degreeG P≤668)(hj:degreeG P*degreeJ P≤668*(142*(1460-668/2)))(hr:0≤degreeJ P)
  (hz:On g s P Γ)(pk:naf3 g s t h)(ht:Tuning72 c h)(hΓ:Γ⊆t)
  (hw:(c.L:ℚ)≤c.L₂*Plane.a θ)
  (h₀:∀z∈Γ, ∀J:Ideal R,J.IsPrime→dim J=1→ P≤J→pEquation∈J →
   Nonconstant J 3→atPrime g s J z→ ¬Stationary J):
  reciprocal (c.L₂*degreeG P)*((Γ.card:ℚ) -
   ((Census.p+1)*degreeG P*degreeJ P/Link.c θ+7*degreeJ P^2/Link.c θ)) ≤
   (Census.p+1)*degreeG P*(Plane.fee θ (planeX F) (planeY F))*a/Plane.a θ:=by
 have hp:=e.host
 obtain⟨U,hU⟩:=ledger hp e.base hi j
 have hq:=parent hp
 obtain⟨C,hC,covers,hN,hR,hY⟩:=Pairing.incidence hp hq hi ((degree_j hp.size).trans hi)
 rw[degree_i hp.size] at hN hY
 rw[degree_g hp.size] at hR
 have hd:=cross_total hC hN hR hY hg hj hr g s Γ
 apply le_trans _ (e.sheet_total hU pk ht hΓ hw h₀)
 apply mul_le_mul_of_nonneg_left _ (reciprocal_nn _)
 have hs:=samples hp e.base pk ht hΓ hz
 have hu:Γ⊆C.biUnion (taken g s Γ) ∪ U.biUnion (taken g s Γ):=by
  intro z hzg
  rcases covers (point g s z) (mem_zeroLocus_iff.mpr (hz z hzg))
   (mem_zeroLocus_iff.mpr (hs z hzg)) with ⟨J,hj,hj'⟩|⟨M,h₁,h₂,h₃,h₄,h₅⟩
  · exact mem_union_left _ (mem_biUnion.mpr ⟨J,hj,mem_filter.mpr
     ⟨hzg,mem_zeroLocus_iff.mp hj'⟩⟩)
  exact mem_union_right _ (mem_biUnion.mpr ⟨M,hU.all M ⟨h₁,sup_le h₂ h₃,h₄⟩,
   mem_filter.mpr ⟨hzg,mem_zeroLocus_iff.mp h₅⟩⟩)
 have hcard:(Γ.card:ℚ)≤(∑J∈C,((taken g s Γ J).card:ℚ)) +
   (∑M∈U,((taken g s Γ M).card:ℚ)):=by
  exact_mod_cast (card_le_card hu).trans
   ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))
 linarith only[hd,hcard]
theorem Data.charge(e:Data P F)(hi:degreeI P=0)
  {f:JetRing}{b:ℕ}(j:JetLaw P f b a)
  (hg:degreeG P≤668)(hj:degreeG P*degreeJ P≤668*(142*(1460-668/2)))(hr:0≤degreeJ P)
  (hz:On g s P Γ)(pk:naf3 g s t h)(ht:Tuning72 c h)(hΓ:Γ⊆t)
  (hw:(c.L:ℚ)≤c.L₂*Plane.a θ):
  reciprocal (c.L₂*degreeG P)*((Γ.card:ℚ)-(planeX F:ℚ)^2 -
   ((Census.p+1)*degreeG P*degreeJ P/Link.c θ+7*degreeJ P^2/Link.c θ)) ≤
   (Census.p+1)*degreeG P*(Plane.fee θ (planeX F) (planeY F))*a/Plane.a θ:=by
 let Λ:=Echo.excluded P g s Γ
 have hs:Γ \ Λ⊆Γ:=sdiff_subset
 apply le_trans _ (e.incidence hi j hg hj hr (fun z hx=>hz z (hs hx)) pk ht (hs.trans hΓ) hw ?_)
 · apply mul_le_mul_of_nonneg_left _ (reciprocal_nn _)
   refine sub_le_sub ?_ le_rfl
   have hh:(Γ.card:ℚ)≤((Γ \ Λ).card:ℚ)+Λ.card:=by
    exact_mod_cast (card_le_card (show Γ⊆(Γ \ Λ) ∪ Λ by
     intro z hz;by_cases hu:z∈Λ<;>simp[hu,hz])).trans (card_union_le _ _)
   exact sub_le_iff_le_add.mpr (hh.trans (add_le_add_right (e.excluded pk ht hΓ) _))
 intro z hz J hj hd hl he hn hu hst
 exact(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hs hz,J,hj,hd,hl,he,hn,hst,hu⟩)
end
end
end
end
end Iris71.Geo.Echo
end
end
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section.Live72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable{g:Decoders}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}
section
variable(q:Live72 g w t Γ h P r)
include q
theorem headroom(axis:isAxis P=false)(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (hb:1≤planeB F):
  0<degreeI P∧degreeI P≤19000∧degreeJ P≤300000 ∧
  (planeX F:ℚ)*degreeJ P≤570000000 ∧
  r.N*Settlement.scale+(Flow.na0K r.G+(degreeI P/Link.c θ)^2)≤Γ.card:=by
 have hd:=q.degrees
 have hg:=q.ordinary axis
 have hi:0<degreeI P:=by
  have h₁:0<(2*θ-θ^2):=by norm_num[θ]
  have h₂:(0:ℚ)<d:=by exact_mod_cast p.pos
  have h₃:(0:ℚ)<planeB F:=by exact_mod_cast hb
  exact(mul_pos h₁ (mul_pos h₂ h₃)).trans_le (p.lowerI q.parent.prime q.parent.size hv)
 have hu:=q.first
 have hj:=q.second
 norm_num[Lines.A,Lines.B] at hu hj
 have hm:degreeI P≤13*r.H:=by linarith only[hu,hd.1,hd.2.2.1]
 have hh:degreeI P≤19000:=by linarith only[hm,q.left]
 refine⟨hi,hh,by linarith only[hj,hd.1,q.right],?_,?_⟩
 · have hx:=(depth_width q.parent.size p).trans (depth_global p q.parent.size q.base)
   have hs:0≤degreeJ P:=by rw[hg.2.2];exact(mul_nonneg (by norm_num[Lines.A]) (sub_nonneg.mpr q.back))
   have hx':0≤r.G/θ:=div_nonneg hd.1 Dual.slope.pos.le
   have hv':degreeJ P≤4*Lines.A*(1460-r.G/2):=
    q.second.trans (mul_le_mul_of_nonneg_left (sub_le_sub q.right le_rfl) (by norm_num[Lines.A]))
   apply(mul_le_mul hx hv' hs hx').trans
   norm_num[θ,Lines.A]
   linarith only[sq_nonneg (r.G-1460)]
 apply le_trans _ q.reserve
 have hs:=mul_le_mul hh hm hi.le (show(0:ℚ)≤19000 by decide)
 have he:=mul_le_mul hd.2.1 (show r.G≤2*r.H by linarith only[q.front]) hd.1
  (show(0:ℚ)≤2920 by decide)
 norm_num[Flow.na0K,Link.c,θ]
 linarith only[hs,he,hd.2.2.1,hd.2.2.2]
variable{b:Tariff}
theorem trial(axis:isAxis P=false)(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (hb:1≤planeB F)(hn:ParentProbe P F)(cfg:Numbers72 b)(ht:Tuning72 b.phase h):
  ∃Γ',Trial72 b.phase (na6h r) P F d Γ':=by
 have hx:1≤planeX F:=by have h₁:=p.xy;have h₂:=q.banShort hv p;omega
 have hp:Parent P false:=by simpa only[axis] using q.parent
 obtain⟨hi,hu,hj,hw,he⟩:=q.headroom axis hv p hb
 obtain⟨f,a,l,hf⟩:=jet_law hp
 have data:naf3 g w t h:=q.data
 obtain⟨Γ',hs,hr,hc⟩:=nhX8 hp hf (last_positive hf p hb) hi hu data ht q.subset
 have hJ:=q.ordinary axis
 have h₁:=hJ.2.1.trans (left72 r).symm
 have h₂:=hJ.2.2.trans (ncV3 r).symm
 have ha:planeA F<p7000:=by
  have hd:=(q.planar hv p).2.1
  exact_mod_cast (show(planeA F:ℚ)<p7000 by
   apply lt_of_le_of_lt _ (show(450000:ℚ)<p7000 by norm_num[p7000]);linarith only[hd,q.right,q.degrees.1])
 refine⟨Γ',hp,hv,p,hx,hb,hJ.1,h₁,h₂,h₂.ge.trans hj,.inr ?_,?_⟩
 · change r.N*Settlement.scale+Flow.na0K r.G≤Γ'.card
   linarith only[he,hc]
 intro k u l fare
 exact nna6 p hp hv hx ha hb hJ.1 (q.degrees.2.1.trans (by norm_num)) hj hw hn
  data ht cfg.balance (hs.trans q.subset) (fun _ hm=>q.cover _ (hs hm)) hr fare
end
section
variable{b:QuotePanel}
def na06(b:QuotePanel)(P:Ideal R)(r:Entry):=
 ∃v:Family,naY2 v P∧(v= .back→Iris71.Geo.Classified .back P) ∧
  ParentCase b (WithGrade r v) P
variable(q:Live72 g w t Γ h P r)
include q
theorem minorRoute(axis:isAxis P=false)(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (hb:1≤planeB F)(hn:ParentProbe P F)(cfg:Numbers72 b.sheet.law)
  (ht:Tuning72 b.sheet.law.phase h)(hy:planeY F=1)(hx:planeX F≤5):
  na06 b P r:=by
 obtain⟨_,c⟩:=q.trial axis hv p hb hn cfg ht
 have h₀:=(mul_nonneg (Dual.val_nn _) q.degrees.2.2.1).trans q.high.le
 have hg:=(q.cuts hv p).2.2.2.2.2.2
 have hx':1≤planeX F:=hy.ge.trans p.xy
 have step (k:ℕ) (hk:9≤k) (hl:k≤11) (hg':naY2 (face k) P)
   (hu:∀x≥r.G,r.G/2+b.sheet.law.tax.lowRate k x*r.N≤r.H)
   (cheap:k=9→ r.N≤Dual.val 417619641):na06 b P r:=by
  refine⟨face k,hg',?_,ParentCase.curve (k:=k) ⟨axis,hv,hk,by omega,rfl,hg,fun _=>hu,cheap,
   fun h=>by omega,fun h=>by omega,fun h=>by omega,
   fun _=>⟨F,d,p,hn,hy,by omega⟩,fun h=>by omega,fun h=>by omega⟩⟩
  unfold face;split_ifs<;>simp
 by_cases he:5≤planeX F
 · exact step 10 Dp Dp (show naY2 .weak P from
    ⟨F,d,p,hy.ge,he,hb⟩)
    (fun _ hl=>cfg.low_bound_5 h₀ q.front (c.cut_5 hx hy) hl) (fun h=>by omega)
 by_cases hf:(1≤planeX F∧18≤planeB F)∨(2≤planeX F∧14≤planeB F) ∨
   (3≤planeX F∧10≤planeB F)∨(4≤planeX F∧6≤planeB F)
 · exact step 11 Dp Dp (show naY2 .front P from p.front hy.ge hf)
    (fun _ hl=>cfg.low_bound_4 h₀ q.front (c.cut_4 (by omega) hy) hl)
    (fun h=>by omega)
 exact step 9 Dp Dp (show naY2 .base P from trivial)
  (fun _ hl=>cfg.low_bound_4 h₀ q.front (c.cut_4 (by omega) hy) hl)
  (fun _=>q.lowCount hv p (by omega) hy hb (by clear * - hx hx' he hf; omega) (by omega))
theorem generalRoute(axis:isAxis P=false)(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (hb:1≤planeB F)(hn:ParentProbe P F)(cfg:Numbers72 b.sheet.law)
  (ht:Tuning72 b.sheet.law.phase h):na06 b P r:=by
 by_cases hl:planeY F=1∧planeX F≤5
 · exact q.minorRoute axis hv p hb hn cfg ht hl.1 hl.2
 have hx:=q.banShort hv p
 obtain⟨_,c⟩:=q.trial axis hv p hb hn cfg ht
 have h₀:=(mul_nonneg (Dual.val_nn _) q.degrees.2.2.1).trans q.high.le
 have hu (x:ℚ) (hl:r.G≤x):=cfg.high_bound h₀ q.degrees.1 q.front (c.proper (by omega)) hl
 have hg:=(q.cuts hv p).2.2.2.2.2.2
 refine⟨.full,p.full (by clear * - hl hx; omega),by simp,ParentCase.curve (k:=12)
  ⟨axis,hv,by decide,by decide,rfl,hg,fun h=>by omega,fun h=>by omega,
   fun _=>hu,fun h=>by omega,fun h=>by omega,fun h=>by omega,?_,fun h=>by omega⟩⟩
 intro _
 refine⟨F,d,p,?_⟩
 by_cases h:planeY F=0
 · have hh:(137:ℚ)≤planeX F:=by exact_mod_cast hx h
   exact Or.inl ⟨h,by change 1≤r.G;linarith only[hh,(q.cuts hv p).1]⟩
 exact Or.inr ⟨hn,by omega,by omega⟩
end
section
variable(q:Live72 g w t Γ h P r)
section
include q
open Echo MvPolynomial
theorem narrowDormant(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (ha:1≤planeA F)(hb:planeB F=0)(hy:planeY F=1)
  (hx:planeX F≤5)(hg:900≤r.G):False:=by
 have hw:degreeOf 2 (twist F)=0:=(twist_deg F 2).trans p.free
 have hu:planeY (twist F)=1:=(twist_deg F 1).trans hy
 have ht:planeA (twist F)=0:=(twist_deg F 4).trans hb
 have hs:planeB (twist F)=planeA F:=twist_deg F 3
 have hn:¬ F∣twist F:=by
  intro e
  have hh:=var_dvd 3 e ((map_ne_zero_iff _ twist.injective).mpr p.prime.ne_zero)
  exact(not_le_of_gt ha) ((show planeA F≤planeA (twist F) from hh).trans_eq ht)
 let R₀:=Slope.det F (twist F)
 have hA:planeA R₀≤planeA F:=(Slope.det_degree 3).trans (by change planeA F+planeA (twist F)≤_;rw[ht,add_zero])
 have hB:planeB R₀≤planeA F:=(Slope.det_degree 4).trans (by change planeB F+planeB (twist F)≤_;rw[hb,hs,zero_add])
 have hW:degreeOf 2 R₀=0:=
  Nat.eq_zero_of_le_zero ((Slope.det_degree 2).trans (by rw[p.free,hw]))
 have hY:=Slope.det_free hy.le hu.le
 have hX:=Slope.det_width hx ((twist_width F).le.trans hx)
 have hz (z) (hz:z∈Γ):aeval (point g w z) R₀=0:=by
  have hF:=q.cover z hz F p.mem
  dsimp only[R₀]
  rw[Slope.det,map_sub,map_mul,map_mul,evaluated q.data q.span (q.subset hz) F hb,
   hF,map_zero,mul_zero,zero_mul,sub_self]
 have hm:=(q.cuts hv p).2.1
 have hp:planeA F<p7000:=by
  exact_mod_cast (show(planeA F:ℚ)≤450000 by linarith only[hm,q.right,hg]).trans_lt
   (show(450000:ℚ)<p7000 by norm_num[p7000])
 have hd:=q.shortValue (D:=9) hz (Slope.det_ne p.prime hy hn) hW hY (hA.trans_lt hp)
  hX Dp Dp
 have hq:=Nat.cast_le (α:=ℚ) |>.mpr hd
 norm_num[p7000] at hq
 have hr:=q.count
 have hj:=q.wide
 unfold Settlement.scale at hr
 norm_num[Dual.val,Dual.unit,rat] at hj
 linarith only[hq,hr,hj,hm,hg,q.right,Nat.cast_le (α:=ℚ) |>.mpr hA,
  Nat.cast_le (α:=ℚ) |>.mpr hB]
theorem reverseTrial(axis:isAxis P=false)(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (ha:1≤planeA F)(hb:planeB F=0)(hy:1≤planeY F)
  (hn:ParentProbe P F){b:Tariff}(cfg:Numbers72 b)(ht:Tuning72 b.phase h)
  (hg:r.G≤900):
  ∃Γ',DrowsyTrial b.phase (na6h r) P F d Γ':=by
 have hp:Parent P false:=by simpa only[axis] using q.parent
 have hJ:=q.ordinary axis
 have hj:=hJ.2.2.trans (ncV3 r).symm
 have hi:degreeI P=0:=by
  have h₀:=p.linked_ratio hp
  rw[hb,Nat.cast_zero,zero_mul] at h₀
  exact(mul_eq_zero.mp h₀).resolve_left (Nat.cast_ne_zero.mpr (by omega))
 have hv':0<degreeJ P:=(mul_pos (show 0<2*θ-θ^2 by norm_num[θ])
  (mul_pos (show(0:ℚ)<d by exact_mod_cast p.pos)
   (show(0:ℚ)<planeA F by exact_mod_cast ha))).trans_le (p.lowerJ hp.prime hp.size hv)
 have hu:=q.second
 norm_num[Lines.A] at hu
 have hm:degreeJ P≤142*r.J:=by linarith only[hu,q.degrees.1,q.degrees.2.2.2]
 have h₁:degreeJ P≤207320:=by linarith only[hm,q.right]
 have h₂:(planeX F:ℚ)*degreeJ P≤570000000:=by
  have hx:=(depth_width hp.size p).trans (depth_global p hp.size (q.base.trans hg))
  have hv₀:(planeX F:ℚ)≤2742:=hx.trans (by norm_num[θ])
  exact(mul_le_mul hv₀ h₁ hv'.le (by norm_num)).trans (by norm_num)
 have hd:planeA F<p7000:=by
  exact_mod_cast (show(planeA F:ℚ)≤450000 by
   linarith only[(q.cuts hv p).2.1,q.right,q.degrees.1]).trans_lt
   (show(450000:ℚ)<p7000 by norm_num[p7000])
 obtain⟨f,a,l,hf⟩:=jet_law hp
 have data:naf3 g w t h:=q.data
 obtain⟨Γ',hs,hr,hc⟩:=clear_second hp hf (last_second hf p ha) hv'
  (h₁.trans (by norm_num)) data ht q.subset
 refine⟨Γ',hp,hv,p,hy.trans p.xy,hb,hJ.1,hi,hj,hj.ge.trans (h₁.trans (by norm_num)),.inr ?_,?_⟩
 · change r.N*Settlement.scale+Flow.na0K r.G≤Γ'.card
   have hs':=mul_le_mul h₁ hm hv'.le (show(0:ℚ)≤207320 by decide)
   have he:=mul_le_mul hg (show r.G≤2*r.H by linarith only[q.front]) q.degrees.1
    (show(0:ℚ)≤900 by decide)
   norm_num[Flow.na0K,Link.c,θ] at hc ⊢
   linarith only[q.reserve,hc,he,hs',q.degrees.2.2.1,q.degrees.2.2.2]
 intro k u l fare
 exact drowsy_paid p hp hv (hy.trans p.xy) hd ha hJ.1 (hg.trans (by norm_num))
  (h₁.trans (by norm_num)) h₂ hn data ht cfg.balance (hs.trans q.subset)
  (fun _ hm=>q.cover _ (hs hm)) hr fare
end
section
include q
theorem reverseSmall(axis:isAxis P=false)(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (ha:1≤planeA F)(hb:planeB F=0)(hy:1≤planeY F)
  (hn:ParentProbe P F){b:Tariff}(cfg:Numbers72 b)(ht:Tuning72 b.phase h)
  (hg:r.G≤900):False:=by
 obtain⟨Γ',u⟩:=q.reverseTrial axis hv p ha hb hy hn cfg ht hg
 have hm:=depth_width q.parent.size p
 have hh:=depth_height p
 have he:=(graph_fee q.parent.size).trans (q.ordinary axis).1
 have hi:=graph_index q.parent.size
 have hv₀:1≤depthN P:=le_trans (by exact_mod_cast hy) hh
 obtain⟨M,hM⟩:=depth_nat q.parent.size
 obtain⟨N,hN⟩:=depth_nat' p
 have hu:=u.bill (.high hv₀ M N hM hN) (Link.high_pos Dual.slope _).le
  (high_direct hi hm hh (depth_order q.parent.size) hv₀ he.le)
 rw[ncV3] at hu
 have hk:(1:ℚ)/500≤reciprocal (b.phase.L₂*r.G):=by
  apply le_trans _ (reciprocal_anti (mul_le_mul
   (show(b.phase.L₂:ℚ)≤276686 by exact_mod_cast cfg.limit) hg q.degrees.1 (by norm_num)))
  norm_num[reciprocal,max_def,min_def]
 have hn₀:=(mul_nonneg (Dual.val_nn _) q.degrees.2.2.1).trans q.high.le
 have hn₁:=mul_nonneg (show 0≤4*Lines.A by norm_num[Lines.A]) (sub_nonneg.mpr q.back)
 have hu':=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hn₀)
  Census.scale_pos.le).trans (hu.trans (mul_le_mul_of_nonneg_left
   (high_cost q.degrees.1 hg) hn₁))
 have hw:=q.wide
 norm_num[Census.scale,areaCost,max_def,Dual.val,unit,rat,Lines.A] at hu' hw
 linarith only[q.degrees.1,q.degrees.2.2.2,hu',hw]
end
end
section
variable{b:QuotePanel}{H:Raw}
section
structure Lids72(r:Entry) (P:Ideal R):Prop where
 full:Iris71.Geo.Classified .full P→ r.G≤668∧r.H≤640∧r.J≤640
 front:Iris71.Geo.Classified .front P→ r.H≤640
 back:Iris71.Geo.Classified .back P→ r.J≤640
theorem graphPay{c:Tariff}(cfg:Numbers72 c)(hg:0<r.G)(hh:r.G/2≤r.H)
  (h:r.N*Settlement.scale≤na90 c.tax.g₁ r.G (4*Lines.B*(r.H-r.G/2))):
  ∀x≥r.G, ∀z≥r.H-r.G/2,r.G/2+1/c.tax.graphCost x z*r.N≤r.H:=by
 intro x hx z hz
 have ht:0<c.tax.g₁:=by rcases cfg.tier with ⟨_,e⟩|e<;>omega
 have h₁:=hg.trans_le hx
 have h₂:=sub_nonneg.mpr hh
 have h₃:=h₂.trans hz
 have h₄:0<c.tax.graphCost x z:=by
  unfold Tax.graphCost
  have:0<Dual.val c.tax.g₁:=Dual.val_pos ht
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos this (pow_pos h₁ _))
   (mul_nonneg (Dual.val_nn _) (sq_nonneg _))) (mul_nonneg (Dual.val_nn _) (mul_nonneg h₁.le h₃))
 have h₅:c.tax.graphCost r.G (r.H-r.G/2)≤c.tax.graphCost x z:=by
  unfold Tax.graphCost
  exact add_le_add (add_le_add
   (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le hx 2) (Dual.val_nn _))
   (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂ hz 2) (Dual.val_nn _)))
   (mul_le_mul_of_nonneg_left (mul_le_mul hx hz h₂ h₁.le) (Dual.val_nn _))
 rw[add_comm,←le_sub_iff_add_le,div_mul_eq_mul_div,one_mul,div_le_iff₀ h₄]
 apply le_trans _ (mul_le_mul_of_nonneg_left h₅ h₂)
 rw[Tax.graphCost,cfg.second,cfg.third]
 norm_num[na90,Lines.B,Dual.val,Dual.unit,rat,Settlement.scale] at h ⊢
 linarith only[h]
variable(q:Live72 g w t Γ h P r)
include q
theorem narrowGraph(axis:isAxis P=false)(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (hb:1≤planeB F)(v:InGraph P F H)(lid:Lids72 r P)(hy:planeY F=1)
  (hx:planeX F≤5):False:=by
 have hp:Parent P false:=by simpa only[axis] using q.parent
 have hu:(planeB F:ℚ)≤15907:=by
  by_cases hh:18≤planeB F
  · have hl:=lid.front (p.front hy.ge (.inl ⟨hy.ge.trans p.xy,hh⟩))
    have hc:=(plane_base hp hv p).trans q.first
    norm_num[Plane.a,θ,Lines.B] at hc
    linarith only[hc,hl,q.degrees.1]
  exact_mod_cast (show planeB F≤15907 by omega)
 have hx':(planeX F:ℚ)≤5:=by exact_mod_cast hx
 have hl:2*planeX F*(planeB F:ℚ)<p7000:=by
  exact(mul_le_mul (mul_le_mul_of_nonneg_left hx' (by norm_num)) hu
   (Nat.cast_nonneg _) (by norm_num)).trans_lt (by norm_num[p7000])
 have hh:=Pin.nBD0 hp hv p v hy.ge hb hl q.data q.span q.subset q.cover
 have hm:=Pin.nu4Q hp hv p v hy hx hu
 have hi:=q.first
 have h₀:=q.high
 have hc:=q.reserve
 norm_num[Dual.val,Dual.unit,rat] at h₀
 norm_num[Lines.B] at hi
 unfold Settlement.scale at hc
 linarith only[q.degrees.2.2.1,q.degrees.2.2.2,(p.one_le hp.size hy.ge).trans q.base,
  h₀,hi,hm,hc,hh,pow_le_pow_left₀ (Nat.cast_nonneg _) hx' 2]
theorem graphRoute(axis:isAxis P=false)(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (hb:1≤planeB F)(v:InGraph P F H)(lid:Lids72 r P)
  (cfg:Numbers72 b.sheet.law)(ht:Tuning72 b.sheet.law.phase h)
  (hy:1≤planeY F):na06 b P r:=by
 by_cases hx:planeX F≤5∧planeY F=1
 · exact(q.narrowGraph axis hv p hb v lid hx.2 hx.1).elim
 have hp:Parent P false:=by simpa only[axis] using q.parent
 have hg:=(q.cuts hv p).2.2.2.2.2.2
 have fg:FixedGraph P:=
  ⟨F,_,_,_,d,_,_,p,(v.lift.fits p.free).polar p.xy hy,v.graph.law,v.graph.live⟩
 refine⟨.full,p.full (by omega),by simp,ParentCase.curve (k:=13)
  ⟨axis,hv,by decide,by decide,rfl,hg,fun h=>by omega,fun h=>by omega,
   fun h=>by omega,?_,fun h=>by omega,fun h=>by omega,fun h=>by omega,fun _=>fg⟩⟩
 intro _
 have hg':0<r.G:=lt_of_lt_of_le (by norm_num[Dual.val,Dual.unit,rat]) hg
 have hy':0<b.sheet.law.tax.g₁:=by rcases cfg.tier with ⟨_,e⟩|e<;>omega
 refine⟨hy',graphPay (r:=r) cfg hg' q.front ?_⟩
 have hl:∃κ₀,nbA8 κ₀ b.sheet.law.tax.g₁∧(κ₀=66003∨κ₀=65000∧h≤1801):=by
  rcases cfg.tier with ⟨hu,hq⟩|hq
  · exact⟨65000,.inr ⟨rfl,hq⟩,.inr ⟨rfl,by have hu:=ht.value;unfold nav3 at hu;split_ifs at hu<;>omega⟩⟩
  exact⟨66003,.inl ⟨rfl,hq⟩,.inl rfl⟩
 obtain⟨κ₀,t₀,hf⟩:=hl
 have hx₀:planeX F<p7000:=by
  exact_mod_cast ((q.cuts hv p).1.trans (mul_le_mul_of_nonneg_left q.degrees.2.1 (by norm_num))).trans_lt
   (show(4:ℚ)*2920<p7000 by norm_num[p7000])
 obtain⟨hi,hu,_,_,he⟩:=q.headroom axis hv p hb
 have hh:=nna0 t₀ hf hx₀ hp hv p hy hb v.graph v.lift hi hu q.data q.span q.subset q.cover
 rw[(q.ordinary axis).1] at hh
 rw[←(q.ordinary axis).2.1]
 linarith only[hh,he]
end
section
variable(q:Live72 g w t Γ h P r)
section
include q
open Echo Iris71.Height
theorem echoDues(axis:isAxis P=false)(total:264940000000000000=t.card)
  (e:Echo.Data P F)(v:InGraph P F H)(hg:r.G≤668)
  {c:Tariff}(ht:Tuning72 c.phase h)(cfg:Numbers72 c)
  {κ₀:ℕ}(hf:κ₀=66003∨κ₀=65000∧h≤1801):
  ∃i j,Echo.Dues κ₀ c.phase r i j (Plane.fee θ (planeX F) (planeY F)):=by
 have hi:degreeI P=0:=by
  have h₀:=e.law.linked_ratio e.host
  rw[e.second,Nat.cast_zero,zero_mul] at h₀
  exact(mul_eq_zero.mp h₀).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt e.first))
 have hr:0<degreeJ P:=(mul_pos (show 0<2*θ-θ^2 by norm_num[θ])
  (mul_pos (show(0:ℚ)<(↑(1:ℕ):ℚ) by norm_num)
   (show(0:ℚ)<planeA F by exact_mod_cast e.first))).trans_le (e.law.lowerJ e.host.prime e.host.size e.plane)
 have hu:=q.second
 norm_num[Lines.A] at hu
 have hm:degreeJ P≤142*r.J:=by linarith only[hu,q.degrees.1,q.degrees.2.2.2]
 have hj:degreeJ P≤247000:=by linarith only[hm,q.right]
 obtain⟨f,i,j,A,k,he⟩:=graph_jet_exists e.host v.graph
 have hs:0≤ staticFee slots (fromJet f):=area_pos ..
 have h₁:1≤j:=by
  by_contra! h'
  rw[k.degreeJ_eq,show j=0 by omega,Nat.cast_zero,zero_mul] at hr
  exact lt_irrefl _ hr
 have h₂:staticFee slots (fromJet f)≤247000:=by
  rw[k.degreeJ_eq] at hj
  exact(le_mul_of_one_le_left hs (show 1≤(j:ℚ) by exact_mod_cast h₁)).trans hj
 have hl:degreeJ P=r.na5y:=(q.ordinary axis).2.2
 refine⟨j,_,e.price.trans (q.ordinary axis).1.le,hs,Nat.cast_nonneg _,hl.symm.trans k.degreeJ_eq,?_,?_,?_⟩
 · exact q.count.trans (Tuned.not7 hf e.host k he (last_second k e.law e.first) h₂
    q.data q.span.high q.subset q.cover)
 · intro hsmall
   have h₀:=Tuned.static_tuned q.data total q.span k.prime (fixed_jet _) hsmall q.subset
    (fun z hz=>q.cover z hz _ k.mem)
   have hb:Tuned.trimRate 84443≤16/10000*Census.scale:=by
    norm_num[Tuned.trimRate,V,Census.scale]
   have h₁:=(q.count.trans h₀).trans (mul_le_mul_of_nonneg_right hb (pow_nonneg hs 3))
   apply le_of_mul_le_mul_right _ Census.scale_pos
   rw[mul_right_comm (16/10000:ℚ)]
   exact h₁
 have hjg:degreeG P*degreeJ P≤668*(142*(1460-668/2)):=by
  have hu':degreeJ P≤142*(1460-r.G/2):=by
   linarith only[hu,q.right,q.back]
  rw[(q.ordinary axis).1]
  nlinarith only[mul_le_mul_of_nonneg_left hu' q.degrees.1,hg,sq_nonneg (r.G-668)]
 have ha:=e.charge hi k ((q.ordinary axis).1.le.trans hg) hjg hr.le q.cover q.data ht q.subset cfg.weight
 rw[(q.ordinary axis).1,hl] at ha
 apply le_trans _ ha
 apply mul_le_mul_of_nonneg_left _ (reciprocal_nn _)
 have hx:(planeX F:ℚ)≤61/20*r.G:=by
  have h:=e.price.trans q.base
  norm_num[Plane.fee,θ] at h
  linarith only[h,Nat.cast_nonneg (α:=ℚ) (planeY F),q.degrees.1]
 have hx':=mul_le_mul hx (hx.trans (mul_le_mul_of_nonneg_left hg (by norm_num)))
  (Nat.cast_nonneg _) (mul_nonneg (by norm_num) q.degrees.1)
 have hj':=mul_le_mul hm hj hr.le (hr.le.trans hm)
 rw[hl] at hj'
 have hres:=q.reserve
 norm_num[Link.c,θ,Settlement.scale,Census.scale] at hres ⊢
 linarith only[hx',hj',hres,q.front,q.degrees.2.2.1,q.degrees.2.2.2]
end
section
include q
theorem echoRoute(axis:isAxis P=false)(total:264940000000000000=t.card)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)(ha:1≤planeA F)
  (hb:planeB F=0)(hy:1≤planeY F)(v:InGraph P F H)(lid:Lids72 r P)
  (cfg:Numbers72 b.sheet.law)(ht:Tuning72 b.sheet.law.phase h):
  na06 b P r:=by
 have hp:Parent P false:=by simpa only[axis] using q.parent
 obtain rfl:=Pin.graph_one hp p v hy
 have hl:∃κ₀,nb6r κ₀ b.sheet.law.tax.d₂∧(κ₀=66003∨κ₀=65000∧h≤1801):=by
  rcases cfg.quiet with ⟨hu,hq⟩|hq
  · exact⟨65000,.inr ⟨rfl,hq⟩,.inr ⟨rfl,by have hu:=ht.value;unfold nav3 at hu;split_ifs at hu<;>omega⟩⟩
  exact⟨66003,.inl ⟨rfl,hq⟩,.inl rfl⟩
 obtain⟨κ₀,t₀,hf⟩:=hl
 have sn (hn:¬ Iris71.Geo.Classified .full P):planeY F=1∧planeX F≤5:=by
  by_contra hx
  exact hn (p.full (by omega))
 have small (hn:¬ Iris71.Geo.Classified .full P):r.G≤3:=
  (q.ordinary axis).1.symm.le.trans (Pin.G_cap hp p v (sn hn).1 (sn hn).2)
 have hg:r.G≤668:=by
  by_cases hh:Iris71.Geo.Classified .full P
  · exact(lid.full hh).1.trans (by norm_num)
  exact(small hh).trans (by norm_num)
 have hx:(planeX F:ℚ)≤2100:=by
  have ht:=(p.fee_le hp.size).trans q.base
  norm_num[Plane.fee,θ] at ht
  linarith only[hg,ht,Nat.cast_nonneg (α:=ℚ) (planeY F)]
 have hu:=q.second
 norm_num[Lines.A] at hu
 have hj:degreeJ P≤247000:=by linarith only[hu,q.degrees.1,q.right]
 have e:Echo.Data P F:=⟨hp,Echo.base_dim hp p v hb,hv,p,ha,hb,hy,by exact_mod_cast hx,
  (mul_le_mul hx hj (by rw[(q.ordinary axis).2.2];exact mul_nonneg (by norm_num[Lines.A]) (sub_nonneg.mpr q.back)) (by norm_num)).trans (by norm_num)⟩
 obtain⟨i,j,hh⟩:=q.echoDues axis total e v hg ht cfg hf
 have loose:Loose72 r:=⟨q.degrees.1,(mul_nonneg (Dual.val_nn _) q.degrees.2.2.1).trans q.high.le,q.back⟩
 by_cases hf':Iris71.Geo.Classified .full P
 · have fg:FixedGraph P:=
    ⟨F,_,_,_,1,_,_,p,(v.lift.fits p.free).polar p.xy hy,v.graph.law,v.graph.live⟩
   exact⟨.full,hf',by simp,ParentCase.curve (k:=14)
    ⟨axis,hv,by decide,by decide,rfl,(q.cuts hv p).2.2.2.2.2.2,fun h=>by omega,fun h=>by omega,
     fun h=>by omega,fun h=>by omega,fun _=>(hh.bill loose).price loose t₀ cfg.linear,
     fun h=>by omega,fun h=>by omega,fun _=>fg⟩⟩
 exfalso
 refine(not_lt_of_ge (hh.low loose cfg.limit (e.one.trans (q.ordinary axis).1.le) (small hf') ?_)) q.wide
 have hx':(planeX F:ℚ)≤5:=by exact_mod_cast (sn hf').2
 norm_num[Plane.fee,θ,(sn hf').1]
 linarith only[hx']
theorem ordinaryRoute(axis:isAxis P=false)(total:264940000000000000=t.card)
  (lid:Lids72 r P)(cfg:Numbers72 b.sheet.law)(ht:Tuning72 b.sheet.law.phase h):
  na06 b P r:=by
 obtain⟨hv,F,d,p⟩:=q.plane
 have hc:=q.cuts hv p
 have hp:Parent P false:=by simpa only[axis] using q.parent
 have hx₀:planeX F<p7000:=by
  exact_mod_cast (hc.1.trans (mul_le_mul_of_nonneg_left q.degrees.2.1 (by norm_num))).trans_lt
   (show(4:ℚ)*2920<p7000 by norm_num[p7000])
 have br:=p.branch hp.prime (p.xy.trans_lt hx₀)
 by_cases hb:1≤planeB F
 · by_cases hy:0<planeY F
   · rcases br with hn|⟨H,v⟩
     · exact q.generalRoute axis hv p hb hn cfg ht
     exact q.graphRoute axis hv p hb v lid cfg ht hy
   exact q.generalRoute axis hv p hb (fun hn=>(hy hn).elim) cfg ht
 have hz:planeB F=0:=by omega
 obtain⟨ha,hy⟩:=hc.2.2.2.1.resolve_left hb
 rcases br with hn|⟨H,v⟩
 · exfalso
   by_cases hg:r.G≤900
   · exact q.reverseSmall axis hv p ha hz hy hn cfg ht hg
   have hw:planeY F=1∧planeX F≤5:=by
    by_contra h'
    exact hg ((lid.full (p.full (by omega))).1.trans (by norm_num))
   exact q.narrowDormant hv p ha hz hw.1 hw.2 (le_of_not_ge hg)
 exact q.echoRoute axis total hv p ha hz hy v lid cfg ht
end
end
end
end Iris71.Certificate.Corridor.Section.Live72
end
end
section
set_option maxHeartbeats 9600000
set_option maxRecDepth 43000
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
def closeAt(ticks:ℕ→ℕ)(stop:ℕ):ℕ→ℕ→ℕ→ℕ
 | 0,_,b=>b
 | n+1,a,b=>
  if b≤a then b else
  let j:=(a+b)/2
  if stop≤ticks j then closeAt ticks stop n a j else closeAt ticks stop n (j+1) b
def capAt(b:QuotePanel)(j:ℕ):Prop:=
 j≤b.sheet.n∧b.stop≤b.sheet.tick j∧(b.sheet.row j).G≤668*unit ∧
  (b.sheet.row j).H≤640*unit∧(b.sheet.row j).J≤640*unit
instance (b:QuotePanel) (j:ℕ):Decidable (capAt b j):=by
 unfold capAt
 infer_instance
def nextCap(b:QuotePanel):ℕ→ℕ→ℕ
 | 0,j=>j
 | k+1,j=>if capAt b j then j else nextCap b k (j+1)
def closeIndex(b:QuotePanel):ℕ:=
 if capAt b b.sheet.n then b.sheet.n else
 let j:=closeAt b.sheet.tick b.stop 16 0 b.sheet.n
 nextCap b (b.sheet.n-j) j
def Ends72(b:QuotePanel):Prop:=
 b.stop≤b.sheet.tick b.sheet.n∧capAt b (closeIndex b)
instance (b:QuotePanel):Decidable (Ends72 b):=by unfold Ends72;infer_instance
theorem nextEnd{k:ℕ}{l:List Bin}{i:Bin}
  (h:Ends72 (venue k i))
  (next:∀j∈l,Ends72 (venue k j)):
  ∀j∈i::l,Ends72 (venue k j):=by
 intro j hj
 rcases List.mem_cons.mp hj with rfl|u
 · exact h
 exact next j u
theorem endsBand0:∀i∈Settlement.lane 0,Ends72 (venue 0 i):=
 fun _ h=>by simp[Settlement.lane] at h
theorem endsBand1:∀i∈Settlement.lane 1,Ends72 (venue 1 i):=
 nextEnd (i:=b1_0) (show Ends72 na6k from by decide+kernel) <|
 nextEnd (i:=b1_1) (show Ends72 na7B from by decide+kernel) <|
 nextEnd (i:=b1_2) (show Ends72 na7c from by decide+kernel) <|
 nextEnd (i:=b1_3) (show Ends72 na7k from by decide+kernel) <|
 nextEnd (i:=b1_4) (show Ends72 na7t from by decide+kernel) <|
 nextEnd (i:=b1_5) (show Ends72 na7C from by decide+kernel) <|
 nextEnd (i:=b1_6) (show Ends72 na7d from by decide+kernel) <|
 nextEnd (i:=b1_7) (show Ends72 na7l from by decide+kernel) <|
 nextEnd (i:=b1_8) (show Ends72 na7u from by decide+kernel) <|
 nextEnd (i:=b1_9) (show Ends72 na7D from by decide+kernel) <|
 nextEnd (i:=b1_10) (show Ends72 na7e from by decide+kernel) <|
 nextEnd (i:=b1_11) (show Ends72 na7m from by decide+kernel) <|
 nextEnd (i:=b1_12) (show Ends72 na7v from by decide+kernel) <|
 (by simp)
theorem endsBand2:∀i∈Settlement.lane 2,Ends72 (venue 2 i):=
 nextEnd (i:=b2_0) (show Ends72 na6m from by decide+kernel) <|
 nextEnd (i:=b2_1) (show Ends72 panel19 from by decide+kernel) <|
 nextEnd (i:=b2_2) (show Ends72 na7n from by decide+kernel) <|
 nextEnd (i:=b2_3) (show Ends72 na7w from by decide+kernel) <|
 nextEnd (i:=b2_4) (show Ends72 na7E from by decide+kernel) <|
 nextEnd (i:=b2_5) (show Ends72 na7f from by decide+kernel) <|
 nextEnd (i:=b2_6) (show Ends72 na7o from by decide+kernel) <|
 nextEnd (i:=b2_7) (show Ends72 na7x from by decide+kernel) <|
 nextEnd (i:=b2_8) (show Ends72 na7F from by decide+kernel) <|
 nextEnd (i:=b2_9) (show Ends72 na7g from by decide+kernel) <|
 nextEnd (i:=b2_10) (show Ends72 na7p from by decide+kernel) <|
 (by simp)
theorem endsBand3:∀i∈Settlement.lane 3,Ends72 (venue 3 i):=
 nextEnd (i:=b3_0) (show Ends72 na6l from by decide+kernel) <|
 nextEnd (i:=b3_1) (show Ends72 na7G from by decide+kernel) <|
 nextEnd (i:=b3_2) (show Ends72 na7h from by decide+kernel) <|
 nextEnd (i:=b3_3) (show Ends72 na7q from by decide+kernel) <|
 nextEnd (i:=b3_4) (show Ends72 na7y from by decide+kernel) <|
 nextEnd (i:=b3_5) (show Ends72 na69 from by decide+kernel) <|
 nextEnd (i:=b3_6) (show Ends72 na7i from by decide+kernel) <|
 nextEnd (i:=b3_7) (show Ends72 na7r from by decide+kernel) <|
 nextEnd (i:=b3_8) (show Ends72 na7z from by decide+kernel) <|
 nextEnd (i:=b3_9) (show Ends72 na7a from by decide+kernel) <|
 nextEnd (i:=b3_10) (show Ends72 na7j from by decide+kernel) <|
 nextEnd (i:=b3_11) (show Ends72 na7s from by decide+kernel) <|
 nextEnd (i:=b3_12) (show Ends72 na7A from by decide+kernel) <|
 (by simp)
theorem endsBand4:∀i∈Settlement.lane 4,Ends72 (venue 4 i):=
 nextEnd (i:=b4_0) (show Ends72 na7b from by decide+kernel) <|
 (by simp[Iris71.Certificate.Corridor.lane4])
theorem endsAt{k:ℕ}(hk:k≤4){i:Bin}(hi:i∈Settlement.lane k):
  Ends72 (venue k i):=by
 interval_cases k
 · exact endsBand0 i hi
 · exact endsBand1 i hi
 · exact endsBand2 i hi
 · exact endsBand3 i hi
 · exact endsBand4 i hi
end Iris71.Certificate.Corridor.Auction
end
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section.Live72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable{g:Decoders}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}
variable{b:QuotePanel}{H:Raw}
def na2o(b:QuotePanel)(P:Ideal R)(r:Entry):=
 ∀v,naY2 v P→(v= .back→Iris71.Geo.Classified .back P)→ CapsAt b (WithGrade r v)
theorem lids(he:Ends72 b)(o:OpenGroup b r)(caps:na2o b P r):Lids72 r P:=by
 obtain⟨hj₀,ht₀,h₁,h₂,h₃⟩:=he.2
 have ht:=o.2.1.le.trans (val_le.mpr ht₀)
 have hg:Dual.val (b.sheet.row (closeIndex b)).G≤668:=by
  exact(val_le.mpr h₁).trans (by norm_num[Dual.val,Dual.unit,rat])
 have hh:Dual.val (b.sheet.row (closeIndex b)).H≤640:=by
  exact(val_le.mpr h₂).trans (by norm_num[Dual.val,Dual.unit,rat])
 have hj:Dual.val (b.sheet.row (closeIndex b)).J≤640:=by
  exact(val_le.mpr h₃).trans (by norm_num[Dual.val,Dual.unit,rat])
 constructor
 · intro h
   have u:=caps .full h (by simp) _ hj₀ ht
   exact⟨u.1.trans hg,u.2.1.trans hh,u.2.2.1.trans hj⟩
 · intro h
   exact(caps .front h (by simp) _ hj₀ ht).2.1.trans hj
 · intro h
   exact(caps .back trivial (fun _=>h) _ hj₀ ht).2.2.1.trans hj
end Iris71.Certificate.Corridor.Section.Live72
end
end
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Iris71.Geo Iris71.Certificate
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section.Live72
open scoped Classical
def nc0v:Prop:=
 ∀{g w t h m N rows i j},(s:Scene g w t h m N rows i j) →
  ∀cut,Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
  let C:=(panel h m).cost h*1000
  let Δ:=keepOnly N C i t cut
  let plan:=naT4 h m s.high
  ∀P∈sponsors N C i Δ cut,
   let r:=postedRow N C i plan.terms Δ cut P
   P≠ ⊥ → OpenGroup (venue (band h m) i) r →
   na2o (venue (band h m) i) P r
def nc0m:Prop:=
 ∀{g w t h m N rows i j},(s:Scene g w t h m N rows i j) →
  ∀cut,Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
  let C:=(panel h m).cost h*1000
  let Δ:=keepOnly N C i t cut
  let plan:=naT4 h m s.high
  ∀P∈sponsors N C i Δ cut,
   let r:=postedRow N C i plan.terms Δ cut P
   P≠ ⊥ → OpenGroup (venue (band h m) i) r →
   Live72 g w t (fiber Δ (home N C i cut) P) h P r →
   na2o (venue (band h m) i) P r→isAxis P=true →
   na06 (venue (band h m) i) P r
theorem shapeByGrades(motion:nc0v)(axis:nc0m):nbB6:=by
 intro g w t h m N rows i j s cut sel
 let C:=(panel h m).cost h*1000
 let Δ:=keepOnly N C i t cut
 let plan:=naT4 h m s.high
 have ht:median<value i.stop:=lt_of_eq_of_lt
  (show median=Settlement.mid by norm_num[median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
 have keep:=sel.keep ht
 have q:Regular N C i j g w t Δ cut:=⟨sel,ht,keep.sub,keep.ok⟩
 have hk:band h m≤4:=by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs<;>decide
 have loc:=s.sel.located
 have he:10751/1000≤((panel h m).slope:ℚ)/1000:=by
  unfold Atlas71.Physical.Mixed.Numeric.panel
  split_ifs<;>norm_num[Atlas71.Physical.Mixed.Numeric.panel0,Atlas71.Physical.Mixed.Numeric.panel1,
   Atlas71.Physical.Mixed.Numeric.panel2,Atlas71.Physical.Mixed.Numeric.panel3,Atlas71.Physical.Mixed.Numeric.panel4]
 intro _ _ _ P hp _ hn ho
 have cap:=motion s cut sel P hp hn ho
 have u:=q.live72 s.sel plan.limits s.data ⟨(show 1108≤1108 by decide).trans s.low,s.high⟩ he hp hn ho
 have c:na06 (venue (band h m) i) P (postedRow N C i plan.terms Δ cut P):=by
  cases e:isAxis P with
  | true=>exact axis s cut sel P hp hn ho u cap e
  | false=>
   obtain⟨_,v,hv,hh⟩:=bandService h m s.high
   obtain⟨_,_,h₁,h₂,h₃⟩:=(hh i loc.row).1
   have hz:=nbs3 hv
   have hjFrame:=nbs5 hv
   exact u.ordinaryRoute e s.count (lids (endsAt hk loc.row) ho cap) (numbersAt hk loc.row)
    ⟨(show 1108≤1108 by decide).trans s.low,s.high,by omega,by omega,by clear * - h₃ hz; omega⟩
 obtain⟨v,hv,hb,hc⟩:=c
 exact⟨v,hv,hc,cap v hv hb⟩
end Atlas71.Physical.Mixed.Numeric
end
end
end
section
section
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
section
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Dual
set_option maxHeartbeats 50000000
set_option maxRecDepth 72000
def rootOf(k:ℕ):=if k=4 then 0 else if k=5 then 39 else if k=6 then 518 else 1175
structure Subflags(a b:ℕ):Prop where
 back:a.testBit 1=true→ b.testBit 1=true
 front:a.testBit 2=true→ b.testBit 2=true
 pair:a.testBit 3=true→ b.testBit 3=true
 floor:a/16≤b/16
def nodeBelow(i j:ℕ):=
 j<9920∧(boundsPeak i).coarser (boundsPeak j) ∧
 ((flagsPeak i).testBit 1=true→(flagsPeak j).testBit 1=true) ∧
 ((flagsPeak i).testBit 2=true→(flagsPeak j).testBit 2=true) ∧
 ((flagsPeak i).testBit 3=true→(flagsPeak j).testBit 3=true) ∧
 flagsPeak i/16≤flagsPeak j/16
instance (i j:ℕ):Decidable (nodeBelow i j):=by unfold nodeBelow;infer_instance
def orderly(i:ℕ):Bool:=
 decide ((boundsPeak i).ready∧((boundsPeak i).l≠0 →
  nodeBelow i (boundsPeak i).l∧nodeBelow i (boundsPeak i).r))
private theorem sortedPeakjoin(p n:ℕ)
  (u:allN p orderly=true)(v:allN n (fun j=>orderly (p+j))=true):
  allN (p+n) orderly=true:=by
 refine allN_eq.mpr ?_
 intro j hj
 by_cases h:j<p
 · exact allN_eq.mp u j h
 have hx:=allN_eq.mp v (j-p) (by omega)
 rwa[show p+(j-p)=j by omega] at hx
private theorem sortedPeakup0:allN 0 orderly=true :=Kq
private theorem nB4f:allN 256 orderly=true:=sortedPeakjoin 0 256 sortedPeakup0 Kq
private theorem nB4q:allN 512 orderly=true:=sortedPeakjoin 256 256 nB4f Kq
private theorem nB4B:allN 768 orderly=true:=sortedPeakjoin 512 256 nB4q Kq
private theorem nB39:allN 1024 orderly=true:=sortedPeakjoin 768 256 nB4B Kq
private theorem nB4a:allN 1280 orderly=true:=sortedPeakjoin 1024 256 nB39 Kq
private theorem nB4b:allN 1536 orderly=true:=sortedPeakjoin 1280 256 nB4a Kq
private theorem nB4c:allN 1792 orderly=true:=sortedPeakjoin 1536 256 nB4b Kq
private theorem nB4d:allN 2048 orderly=true:=sortedPeakjoin 1792 256 nB4c Kq
private theorem nB4e:allN 2304 orderly=true:=sortedPeakjoin 2048 256 nB4d Kq
private theorem nB4g:allN 2560 orderly=true:=sortedPeakjoin 2304 256 nB4e Kq
private theorem nB4h:allN 2816 orderly=true:=sortedPeakjoin 2560 256 nB4g Kq
private theorem nB4i:allN 3072 orderly=true:=sortedPeakjoin 2816 256 nB4h Kq
private theorem nB4j:allN 3328 orderly=true:=sortedPeakjoin 3072 256 nB4i Kq
private theorem nB4k:allN 3584 orderly=true:=sortedPeakjoin 3328 256 nB4j Kq
private theorem nB4l:allN 3840 orderly=true:=sortedPeakjoin 3584 256 nB4k Kq
private theorem nB4m:allN 4096 orderly=true:=sortedPeakjoin 3840 256 nB4l Kq
private theorem nB4n:allN 4352 orderly=true:=sortedPeakjoin 4096 256 nB4m Kq
private theorem nB4o:allN 4608 orderly=true:=sortedPeakjoin 4352 256 nB4n Kq
private theorem nB4p:allN 4864 orderly=true:=sortedPeakjoin 4608 256 nB4o Kq
private theorem nB4r:allN 5120 orderly=true:=sortedPeakjoin 4864 256 nB4p Kq
private theorem nB4s:allN 5376 orderly=true:=sortedPeakjoin 5120 256 nB4r Kq
private theorem nB4t:allN 5632 orderly=true:=sortedPeakjoin 5376 256 nB4s Kq
private theorem nB4u:allN 5888 orderly=true:=sortedPeakjoin 5632 256 nB4t Kq
private theorem nB4v:allN 6144 orderly=true:=sortedPeakjoin 5888 256 nB4u Kq
private theorem nB4w:allN 6400 orderly=true:=sortedPeakjoin 6144 256 nB4v Kq
private theorem nB4x:allN 6656 orderly=true:=sortedPeakjoin 6400 256 nB4w Kq
private theorem nB4y:allN 6912 orderly=true:=sortedPeakjoin 6656 256 nB4x Kq
private theorem nB4z:allN 7168 orderly=true:=sortedPeakjoin 6912 256 nB4y Kq
private theorem nB4A:allN 7424 orderly=true:=sortedPeakjoin 7168 256 nB4z Kq
private theorem nB4C:allN 7680 orderly=true:=sortedPeakjoin 7424 256 nB4A Kq
private theorem nB4D:allN 7936 orderly=true:=sortedPeakjoin 7680 256 nB4C Kq
private theorem nB4E:allN 8192 orderly=true:=sortedPeakjoin 7936 256 nB4D Kq
private theorem nB4F:allN 8448 orderly=true:=sortedPeakjoin 8192 256 nB4E Kq
private theorem nB4G:allN 8704 orderly=true:=sortedPeakjoin 8448 256 nB4F Kq
private theorem nB4H:allN 8960 orderly=true:=sortedPeakjoin 8704 256 nB4G Kq
private theorem nB4I:allN 9216 orderly=true:=sortedPeakjoin 8960 256 nB4H Kq
private theorem nB4J:allN 9472 orderly=true:=sortedPeakjoin 9216 256 nB4I Kq
private theorem nB4K:allN 9728 orderly=true:=sortedPeakjoin 9472 256 nB4J Kq
private theorem nB4L:allN 9920 orderly=true:=sortedPeakjoin 9728 192 nB4K Kq
theorem sortedPeak:allN 9920 orderly=true:=nB4L
theorem child{x y:ℕ}(h:Path boundsPeak x y)(hy:y<9920):
  (boundsPeak y).ready∧(boundsPeak y).coarser (boundsPeak x) ∧
  Subflags (flagsPeak y) (flagsPeak x):=by
 have sound (i:ℕ) (hi:i<9920):=of_decide_eq_true (allN_eq.mp sortedPeak i hi)
 have step {a b:ℕ} (ha:a<9920) (p:nodeBelow a b)
   (ih:b<9920→(boundsPeak b).ready∧(boundsPeak b).coarser (boundsPeak x) ∧
    Subflags (flagsPeak b) (flagsPeak x)):
   (boundsPeak a).ready∧(boundsPeak a).coarser (boundsPeak x) ∧
    Subflags (flagsPeak a) (flagsPeak x):=by
  obtain⟨h₁,h₂,h₃,h₄,h₅,h₆⟩:=p
  obtain⟨_,u,v⟩:=ih h₁
  exact⟨(sound a ha).1,h₂.trans u,v.back ∘ h₃,v.front ∘ h₄,v.pair ∘ h₅,h₆.trans v.floor⟩
 induction h with
 | leaf _=>exact⟨(sound x hy).1,by unfold Bounds.coarser;simp,fun h=>h,fun h=>h,fun h=>h,le_rfl⟩
 | left hl _ ih=>exact step hy (((sound _ hy).2 hl).1) ih
 | right hl _ ih=>exact step hy (((sound _ hy).2 hl).2) ih
end Iris71.Certificate.Corridor.Auction.Peak
end
section
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Port.Peak
open Iris71.Geo Iris71.Geo.Radial Iris71.Dual Iris71.Certificate.Corridor.Auction.Peak
set_option maxHeartbeats 50000000
set_option maxRecDepth 72000
def discount(r:Ticket):=
 if r.x=4∧r.y=1 then min r.rate ((392000*(2130706433*r.bh+30100)+9999999)/10000000)
 else if r.x=5∧r.y=1∧r.bh≤80 then
  min r.rate (Quintic.Catalog.charge true r.ah r.bh*10000000)
 else if r.x=6∧r.y=1∧r.ah≤80∧r.bh≤24 then
  min r.rate (Sextic.Catalog.charge r.ah*10000000)
 else if r.x=4∧r.y=2 then min r.rate ((100000*(2130706433*r.bh+4011010)+826400000000000+9999999)/10000000)
 else if r.x=5∧r.y=2 then min r.rate ((1800000*(2130706433*r.bh+4011010)+826400000000000+9999999)/10000000)
 else r.rate
def five(r:Ticket):=r.x=5∧r.y=1∧r.bl=58∧r.bh=100
def six(r:Ticket):=r.x=6∧r.y=1∧r.bh≤24∧r.al=81∧r.ah=8800
instance (r:Ticket):Decidable (five r):=by unfold five;infer_instance
instance (r:Ticket):Decidable (six r):=by unfold six;infer_instance
def traverse(ok:ℕ→Bool):ℕ→ℕ→ℕ→Bool
 | 0,_,_=>false
 | d+1,j,m=>
  let u:=Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j
  if u.l=0 then ok j else
  traverse ok d (if m%2=0 then u.l else u.r) (m/2)
def AxisFloor(f x y b:ℕ):Prop:=
 f/16=0 ∨
 f/16≤11168834-5469532 ∧
 (1489907*100000000≤(11168834-5469532-f/16)*(88024*(27*x+124*y)) ∨
  1579715*100000000≤(11168834-5469532-f/16)*(88024*(27*x+124*y+7*b)))
instance (f x y b:ℕ):Decidable (AxisFloor f x y b):=by
 unfold AxisFloor
 infer_instance
theorem AxisFloor.mono{f x y b x₁ y₁ b₁:ℕ}(h:AxisFloor f x y b)
  (hxy:27*x+124*y≤27*x₁+124*y₁)(hb:b≤b₁):
  AxisFloor f x₁ y₁ b₁:=by
 rcases h with h | ⟨hu,h⟩
 · exact Or.inl h
 refine Or.inr ⟨hu,?_⟩
 rcases h with h|h
 · exact Or.inl (h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hxy)))
 exact Or.inr (h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add hxy
  (Nat.mul_le_mul_left 7 hb)))))
theorem AxisFloor.valid{f x y b:ℕ}{t:ℚ}(h:AxisFloor f x y b)
  (hy:1≤y)(ht:0≤t)
  (hc:((11168834:ℚ)-5469532)/100000000 -
   1489907/88024/((27*x+124*y:ℕ):ℚ)≤t)
  (hd:((11168834:ℚ)-5469532)/100000000 -
   1579715/88024/((27*x+124*y+7*b:ℕ):ℚ)≤t):
  val (f/16)≤t:=by
 rcases h with hz | ⟨hu,h|h⟩
 · rwa[hz,val_zero]
 · apply le_trans _ hc
   let n:=27*x+124*y
   have hn:0<(n:ℚ):=Nat.cast_pos.mpr (by unfold n;clear * - hy; omega)
   have hr:(1489907:ℚ)*100000000 ≤
     ((11168834-5469532-f/16:ℕ):ℚ)*(88024*(n:ℚ)):=by
    exact_mod_cast h
   rw[Nat.cast_sub hu,Nat.cast_sub (by decide:5469532≤11168834)] at hr
   norm_num only[Nat.cast_ofNat] at hr
   change ((f/16:ℕ):ℚ)/(100000000:ℕ) ≤
     (11168834-5469532)/100000000-1489907/88024/(n:ℚ)
   norm_num only[Nat.cast_ofNat]
   field_simp
   linarith only[hr]
 · apply le_trans _ hd
   let n:=27*x+124*y+7*b
   have hn:0<(n:ℚ):=Nat.cast_pos.mpr (by unfold n;clear * - hy; omega)
   have hr:(1579715:ℚ)*100000000 ≤
     ((11168834-5469532-f/16:ℕ):ℚ)*(88024*(n:ℚ)):=by
    exact_mod_cast h
   rw[Nat.cast_sub hu,Nat.cast_sub (by decide:5469532≤11168834)] at hr
   norm_num only[Nat.cast_ofNat] at hr
   change ((f/16:ℕ):ℚ)/(100000000:ℕ) ≤
     (11168834-5469532)/100000000-1579715/88024/(n:ℚ)
   norm_num only[Nat.cast_ofNat]
   field_simp
   linarith only[hr]
def visible(f:ℕ)(r:Ticket):=
 (f.testBit 1=true→500≤r.al) ∧
 (f.testBit 2=true→1≤r.y∧(1≤r.x∧18≤r.bl∨2≤r.x∧14≤r.bl ∨
  3≤r.x∧10≤r.bl∨4≤r.x∧6≤r.bl)) ∧
 (f.testBit 3=true→ r.x=4∧r.y=2)∧AxisFloor f r.x r.y r.bl
instance (f:ℕ) (r:Ticket):Decidable (visible f r):=by unfold visible;infer_instance
def takePath(r:Ticket)(m:ℕ):=
 traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) {r with rate:=discount r} 14875 &&
  decide (visible (flagsPeak j) r)) 16 (rootOf (4+m%4)) (m/4)
def alternative(r:Ticket)(m:ℕ):=
 if five r then takePath {r with bh:=80} (m%65536) && takePath {r with bl:=81} (m/65536)
 else if six r then
  takePath {r with ah:=900} (m%65536) &&
  takePath {r with al:=901,ah:=3000} (m/65536%65536) &&
  takePath {r with al:=3001,ah:=6000} (m/65536/65536%65536) &&
  takePath {r with al:=6001} (m/65536/65536/65536)
 else takePath r m
def direction(i:ℕ):=(entry 15 0x35e30bc6678d0f19d7b70becf7ffef985f07be2f7d831fe335426dd2da09ac333866f0cfe1980636276c29c853bfa7789e7e9da27b8237c66e84d825a24b7516722cc45b68b6d4e669df73fc4f2d9e9b3cc11fe133426412c1259a8b7116222cb45fea7f94e7b9ff73bacf6d9e9b8dd71a9e325c68bcca7dac5f57be6f7ca2f9b3f3e7e708da318a1320c6504c619ac8b706644ec49da7a72f4ede9df93af27589e293d327bc2328c6784df09a213f826422c545b08b7916d29de538ca76dce3b9d773b6cf3dc63b8cd718ae365c6d3cc6bd82f310be317d42fbbdf267eccfd59fbb3f6a7ec88ca11846348c6a18c431841308660a2d2198a1b427600ed91387274e4e5c9dd93944f489ec93d511a4236846318c3098e130426f04c119a08b4c369a9d153ace715ce4b9cb73a6e7509ee13c1678a230846308fe1196136426484ce09ac130116246c35382a751ce639d573a2e70dcefc1ff838acf6f865f0d3e187c37786af0c5e1b3c347860f0fdf1bcf3f9e63bcd7799ef37de7fbcc1f98df35be677cdef9fdf336f6edec3bd977b6ef63dec57daafb35f6cbedd7d8efb5df617ecf7da5fb7df7fbecafd8dfb6bf6057db7d9a5f42be457d8afba5f54be997cb2f855f4abe557c7ef9fdf7bbeb0ffe1f873f7e7e34fce9ffd3f4a7e5afcf5faabf757e870d07190e361c6238cc71a8e344e6c9cc939ba7334e6f9cd7398e732ce629cd53986736ce699cd239947368e631cd6399c73f8e6f1cd29d953b6a76b4ec69d9d3b7a76a4efe9d993b72765cec39da73b06768cec99db33b76766cec59dab3bfc7601ed03dfe4f003e807c80fb01f103e047c48f991f723e147d28f951f6a3e4a7d54f8e9f5d3efa7ce61bf237cc6798c73196634cc6aa4df499e93752662cdc59a8b31166cccc9998333466602cdd99ab333667fccdf999f331e66bccfe9984736b96272d4e5ad4b70e6752cc39fd4b4e961d2dea5af4b6c96b92cf25bd8b3b16362d6c5a78b67164e2db8daa3b374eee9d5d387a71c4eb89cf13be27fc4e139ca739ce779ce313d827924f0c9e393cf27fc433886d10ca21984360866c8d5918f232e46dc8c891b1237c46b88cc49909341268a4d7c987930726f44d48989132b26964cf89af131e2654cc299a5333a66b4cc8e58d336296152d0a5a54b1a96d52da25ac4b5096392d525b58b2b16462c3c5a38b0716ae2cdc58b8b5d17fa2dd53a427384e189d31396276c4e039d07390e719cee49d593ab072e0edc1cc2792431886910d421904300860c8d1918b230e469c8c091a1233c46388d491a8931126c24dfc98f934f264e4c5c9ad131a26164d4c997136e261c4d389bb133626172c0e5a1cb2296052d4a5894b72965d2c325844b1096292dcc5998b5316262c0c5858b4316ca2c9458e8b154eaa9cd539427584ff09dc13ba274a4e549da9388e7324ea49cd83a7071e0ebc1cc31a3cbf896f66df25b24b7a37f46d08db11b506660cda45811b5f4ef69d7e79fcf6047ef2c5e5fe67fe36e46d933bea73d4e604c419a48b414eeb9cad3ffcf2046ef2cde5be675797f92c933aea71d4ea04d809848b514e6b9d0d3b6cf4c46f18db09b9cb7896fc6cd25924b2236804c019fc8b5437fc9cf938da7fd9e3f3c311ff93fa26ac4d9e583cbfe96e92d209b81318261a2d34596a7394e149dde7b6cf2447f18d631b9333c66e12c025aa8b2066d0cc645813b6e4ecc9d7679ecf7d9ff33c111b8933a26d4ccce5bf4b7696962ca19a28b7d16e86d113b2e7364eaf3c3e797cf66467c8d7918513fe26c72cfa59b4b6316946ddc59e8b3436529c17391cf7a4e2f3cde7b6cf1f86d70fde19bc34b864f0d1f1bbe307c7f78c5f1abe337c673cc3798cf359e6ebccb79b6f36be64bcd9798af355e66bcc4f985f32be697cd4f9a1f323e6c7cccf9b9f306f68dec5bd937b66f6adec17da2fb0df69becb7d8cfb59f673ede7d825f44be497d92f8a5f0cbe397d72fbe5f3cbe0cfd19f943f1e7ebcfc61f87df167e54fd661a4c31986130c629ac53f8a7fa4d531866314c62a4cd4992936526718d28995136a26e44d09999131c66b8cc0999133626664cc499a9337a66984d1199233646628cd51996336c6668cdd19a04b3096592fec58d1b5a36746c28d9f1b3236a46ca8db51b4076ca9c5d393a7674e8e9c1d3884f349ee93d727fd4f264ed33d667bccf399ed90d921bc437086a58d0b1a45338a6f14d029ac9319261a4d3499f932f26de4c04982934726ce4cdc9bb937e26464d8c98b330e665ccdb999dcb5b96572c889b11316268c4c319a6331896552ca25a64b46962d2d5a59f8b6f16fe2ffc5af1b4e363c6cb8d9b1b7636419dc33a867684ef09d4139827ff8e553daa7ad4f259e1b3ce9381cf079e4f3dd219a435886210c4b1816308a6514da29b05376a6f94cf298e535ca6b2cda558cab595672ade55fcab7156ae4c0c9a1931326664dcc9a7337b96372d2e5ae130226844c18993136626712cca5a44b1e960d2c9a5b34b1f165e2d7c5870b4e16dc2cb85871b6636ac6c033a06730ce4a9c6138827604ffe1ff439f477e8e8b3d9678d27719e873d1e799c31386370c9f19bf317e6afcc9f9b3f347e6fdec0fda1fb23f6c7ec4fda9fb47f667edcfdadfb3bf6f7efefdabfb06be357d6afa35f3abef57feaf935f66be2d7d5af9b5f0ebe9d7cbafb75f76bff77d11f923f047ec8fcd1fba3f0c7ea8fd31fb73f2e7e9cfde1f8a3f5a7ea4fde5ffcbf327edafc55f84bf0d7e6afd95ffcc32386f30c0e1b8e349c6538da71997372e6f5cceb985734ae655cd6b98d736ae7f9ccf3980f341e6bcec79d9f3b7e77fcedb9dbc7b38f631ed63d847b48f651eda3d887b50f661edc3d907b60f6087d10f841f483e507da0f8c1f583e707cc0fb81f783ff07d40f911f623e847d48f8d1f5a3e747de8ffd1f653e6a7dd4f9e9f153eab7cb6f8edf7dbe630d86190c34186d58d2b1ad634ea64d4c1a9a35325668acc15994b375666acd5598ab302e609cc75589ab3d569aacb55a4cb09967e6d7cd8f9b5736ce6c5cda59b2b36166d8cd919b5336866c0cd999b13369a6d21d843b307620ec81da83b607668ec91d8a3b3c76c19d5139a27144ede1c4a7a94f329ee53c8a7b14f7a9e753de8384cf499e333d0c7be434c86a90d12199231ea6ad4d4a9895372a6654d32996536ca6694dd29b4b3396686ac855b7cb6196432d0658aab3556eaace65fccb7996b32d365aecb2d96db2dd659acb2596cb2d785969b0d36ea6cd4daa9b65364a6d14db89b16364c6ff0dbe1b5c36109c813a0270c37f21cb438e875d0efa1c2a7a54f1a9e449cc67a8cf231e790c3218a430486248c3a98b5342a6054d8a9915370a6194d929925344a6f64dac981ab49561f2d3e597cb01964aac155a2ab3196e32d46588cb1d96332c3659ecb55962b2d16582cb1e17fc2df859f0b76166c2c54d849b31360a6d18d831b5136786c70db61b2c36ce1d3c3bc870d0e9a1db439e87350eea1d5438127419ec33c467b48371460c1dd419d431146e81d6f195e373c6c78d279857b4af7f5ed82f93df70c614efecdae675faef79fef3ade7669e004d019948bff4ee69c1cfa823feced99dfeb8fe76bce979dcf390131026a22c7d3b8a76d9ebb8cfbda77b5ef6257d4af94f36cbeff7debda45f6fbffafd611feab2796766c733ba671bcec0cd4f3934f339ea93d8d38ecf453e208dfcdad9b2cce799caf385e713cead3c4e799e7034eab3df77fee36dc6ab8d17181f36af6017cbefa83f7d7e888df55ffcb7476366da1d9a6754ce879c8f3b9cf469e029ce27964f3dde4c8cfa9fe536356bf2ca6bfecb0cce999cff3826703cea73c1a784a7fa4e7c1c7779dc35b86170def19de35af693eda7dfc5ff7be20fc75fb4c32986cd4d959bb5b5d56ff2fe1db59b2876e0ec5338e3b244ff39db27a327209ffa3cb2184437ea66d4dfd591ab1f96135df6583d77336899d23394677f8ffd1dc73bf87124e2c1d747a2c35186d28cab199635cc6d98c931916362c6014dd319a6301c6da4c749ae93096692cd05990b36167f2cfee59fcb2996d32db55839b47364e6c3cda79b2f36de6cdcdbb9b6d3630ed61dae3b38cef19fe33b76736ceed9d6b3bd673ace9f9cbf3bbe7f7cff71d6e3b1e71b8fef1d5c3bb87170e6e1c6e7adcf639eb63cec7bd8ffb1e0c9ce839e8f7286450d721bca32146628c65195236a46b48de91826364c7f24c24994932d26b64c429985354a6294de5994ab0156c2ac355aaab0b5656adad5922b6456a8ac74dae9bfd36fa6ca4d9c9b7ecebd9d3b3976726cead9d8b3b9670fcecf9d5f38be737ce771d5e3bdc7178eef1cde3b7c75f8e3f1cfe397875f0e573d9c7ab8f4f1e1e3c7c79f8f624ecc1fe4799430286390ce51fca36146148dc91a5231a46748fe91a2633926f24d249b4931b26414d42982533b27f64c65984ab415662ac455a8ab655696ac115a22b145668ac315a62b74567a6d24db49b3ece3d9c3b3836746cecd9c4b3996707ce4f9d1f399c7738ea71d8e393c7678e0f1d1e397c70f8e9f1c3c38f874b9e8e3c9c78b8f371eee3cbc7a127260e5a3d8c1a38315860e0d05185632d669acd0b9a9731756aeadbd59fab5a560d6d1ad935b66b69d6c3ad8f5b7937f26d64dbc3b3876c8ed11d963b6c76f8ed31dfe5716ce859c0b391676ace559d2b385671aceb19c633b6c7658eeb1cd63aac7158eb61fec3bd873b0ed61cac3a5870b0ebc3cf87bf0ffe1e663dcc7b18f044ee41de47b8834106550d251a2a31ac637ad2f5b3ab2f56beade95fd2b0e56ecacb95b72b5e56b8adaada55b2ab6f56feadb65b0dae9b5cc6bb8d751ae235d32bb6572caee55daab95574aae755c6ab9357f98ebb1c7639ec77d8ffb1dae395c7258e8b1c163a5c70b8e361dcc39987270ea61dd87838f2b1ed63c6c7aa8f351e441d483b28f3106c20c2a184a30d46a28c2d985eb47561eac7d5992b2a566cad595a72b1e567cacf15fe2b7c57f0aceadad5b2cb60b5d16b90d761ae835c06bfc5778ae715c32b995712aec55c8aba157398ef31d46388c7318ec31dc6389c7238e431d06380c7438e071d1c3b187230e0e1c4c3ab0f361e163d2c7898f531e2a3c013b107251e9e0c3c1b3832f06c70c271fd7311e6a3ccc79b8f321e613cd8799ebb7d77faec13da27b24f6c9ec53daa7b34f6e9ec33da67bf8f659edb3d8e7b5cf679edf3dfe7b0c3e987cb0fb61f1c3eb87cf0fbe1ffc3e287d50f9a1f743e487d90f831f463e4c7d98f8b1f563e6c7dd8f871f4e3edc7cb8f8f1f5e3e7c7df8fff1f0d3e9a7cb4fb69ffd3e637dc6f9adf75bedb7d76f9edf05be2b7ff6f99831306460c0c182c33ac6354c6d9adb33366a6cd8b9a9eb63d627accf598eb71d6d3ac1ed895b52b6656dcad915b62b6856c2adbe5bfcb612ed25d90bb3176c2ed45d88bb55762aed95d92bb45760aec35dbe573caeb95c72bba5734ae9b1c36396c75aaff91df239e47f88edd1cba3bc474e8e1d1d623b487290e921db87970f4e1e1c3c787fd0f7a1ff83df079e0f741e683df039907391e920c241908352865a8c15199d373a6974c6e9add32aa60fad0f591eb05d6c3ac475a8eb09d653ace958b2b66564cac715b42b2856296d52d9a5b74b6396d72d9e5b68b6996fe2dbc5b38b6a16d62d8c5b58ae315dc2b985750ae895c12b94c7198eb31c2abb6475c8e391ce23b447288e311d2238447648e6e5d5cbb30f261e8c3c1878b0f6a1eb43c6879d0f5c1e383d507920f1c0e841d14794831106f50c4a180a325460f4c2e9b5d33ba6f74d26991b303d603ad07590eb1256a4ac295a52b46560cac215a42b1856b0ade159c2b3056e0ad92d925b44b6096ca2da45b08b6216c32d8c9b60ae415d02b805710ae931c263b4c702ae991c3239647748e691d5238a47448e491c1239197172ece5c9cba397072eed1cda3950f4a1ed83cb07a60f0c1e283db038107051ec40db41aa837e86cd0ced1bda309a6981da81a10325064d0d5d19ba329a7f5acd0382034406180c08182834e862e8d9d186d366d62dadabbaa071bc6978c4f191e303c6417d1effe6340c6ed3ffa7fdcf75dedbbc4d3fda7fe46808ffeb9f4f7b9e6bbcb7788a76b4e5b8c7afb95f32be817da2fbd3ffc465f6fed5ff9bf9aedf5fff39de7594eb69dbe79623ff567d6cdeba7d71fae7f5cee7a4a74b4ed69df7186e305c655ede2faebf6bfe688d6d5ff5b47eef35cbebbfe7369efd3ce77b4ef55de1bbc8d3aeef1b3e528d7a9ff531b56f6ada6bbbf70faebf9d3ab975764367e1d377b99ffb86570d9fd83fb17f67d7d7afb55f5fbffcfd3efb93f397e9afd2ffb8c301869f6d4d5bf5b39aeaf5dbf38b4f61ded39dfc7ff8f7d1e667d8a1a043f7d676aff95a4d717aecd5c3ab90ef61cede3d7c78e8f533ee70d4e1b3e34de64befe7dfe5f38be40fcc1faac36586230dba9afebfd66e6ade5daf5b7176b35feb3b46749cff41d027be4ffa86850d35197531fd7f54ccd5bfdb7e56356c66ba96708ce219da83a3070e0ed60d4c19ea3fac6b54cea98eb35d667acdf59b6b34b6656cdad991733756eeacaf5b5eb73d66d6c5adab5b2eb6dd6c3eda3db17b6af6ca5db4bb1976b2ecd5dbabb6dae3b5d76b9ed77daffb5c9ebb3d70bae975caebb5d71baeb75ceebbdd7fbaeed5ffab9e6f1cdeb9bc337a66f2cded9bcd379b571e9ebd3c3a7a74f2e9edd3c537aa6f04ded73ca7784ef49de33bc977b2ef2f5edebc7d7bdaf3b5ff6bd4d7829f793ff03c027ac8351063a8d9518b6336c6474d8e9a1d30fa69f4cbe9a3d327a6cf4c9f5a3eb17d6f54daa983ab27569eadc95b52b49d633ad6759ceb79d7f3acdedbbdb15ae4b5d96baad735aeeb5cb6ba3d703ae875c8ebb1d713aea75ccebb9d71eaebd5cfabbf576eae765decbfd971f2ebe5cfcbbf97ff2ede5d0cbb197772e1e5cbcba7970b9e03bd07788ef51de2bbd17785af4b5e56bdad782ef1b5eb6bccd7b9affc0ed69cac193837587fa8deb1a9d3136634ac0ada0bb4d77f55c1aba3575e8e941c683ad07049ff20dda1ad437d46ea8c4e9fdd36256d8adc2db2577aaead5d0c39507f836086dc0dbc833686350d7519aa303a6574c895962b30b6d15d4ab8b57030e141c90dfe0b44368c0c2c19ac36b46cd8c67186b312e6416c05d96bb54ae295c2439c875c0e903ca47819f72062a0d5a1ada35546af4d2a9a12b50d6c16d22b9257612e425dc23a347780ef06df05b807491e640cd418b431b462a8c5e98553025621ad415945708ae825c04b9847068e701ce0d9e0b300e123c981ad832d86568c9b19ce30f665ecc7d99fb37f66c6cdfb99f731ee6ddccd75baeb27b6276d4ed99db73b6f76ceedaddb3b76f6ec6ddadbb4b7656edaddb0f721ee63ddc7b88f751eed3dd67bba775ceeba5ff4bbe973d2ef25fe4b9c97712ee65cccbb16f22de49bfe37bc6f38deb1bc637b06f70de61bd437886f415ec2bcc57b8af595e72bde57fcaf135e46bd8d7a1af001ea03d24fa9032d068d0d2d1b9a319a63b4cf69bed3fda7f34d7d993b367663bacf75beeb52d649ad5359a6b7cd7f9ade35fc6b1bb6d76caed85db4bb7f36de6daaf725ee83dd97b86f729ee73dd53b9a772ceed9dc73bba976d2e5a5d24bb4976b2e565d6cba99712de85bc0b7b46f28de91bfe17aaaf015ef0bd817906f40de01bd887910f721e643d487890f0a1e883d807900f450ed82d705b2071206ca0c1a185a33346d34cb69a6d35da6b34ce69bcd351a6e34c375a6eb5dd62bac135a26b64d6e9acf358c6b58d671ada35946b48d661adc6d9cdb15ee0bdc07ba2f749ee13dc67bb27724ee89dd33b8677652eaa5c54b9a97092e965c2cb8d97132ff8ddf1bb6372c6ea8ddd1b9a3708de7c5df8baf176e2ff45de8bb917322ea45c48b9117568e2d1fea393476a8e4a1d3058e0b240eb80d3019e030e062e0d3618f6346c69dcc3b9977316e64dcd9b9b96b14d6076d0edb1db23b68b6c86db1bb0b7646ed0dd81bb537626eccddb6bb7376baec75db47758ee31dce3bfc7778ee9a5c34b8e97292eb25c64ba897312e225cd17b42f285e90bc217ac2f385e30bc817a02f005e20bd417982f705e42bc457a8af195e12bd25794af695e323d647b80f101e623dc479a031406140c3418d835d86468c1b1bbb337662ecd5d9a3b326d68dac4b5996b4ad655adab58d6b0cd6cb6c16d92db61b6636d46dacdb69b6536dcbb997752ee25dd43b887708ee91dca3b827714eeb85ff0bbe173c2ed85cb0ba817f86ef0dc31bb237446eec5cd8bb3172e2e9c5d68bb517422ff05da0bad47328ea51c4a3a887610e421c103b407280e901cb059007000ec06d501b2034a069a0c7a189a36346068d96992d345a6634c1d9836b02d685ac8b5b16b0ad675ac735ae6b5ad699acb35b66b08d6236c66da4db09b6c5dc8bba17702ee81dc03b907760eee1dcc3ba297052e4a5c70ba6170c2ee05cc0bb437706e60dd41b8837562e2c5c78b87173a2e545c28bbc17382e105d8a39147428e051c443a087010eb01c6038407100e182d0038c1b2036b00ce01be035e06be0cfe197e36fc67fccffd8ffb5ff641fd83f847f0cfe66fd9dfacff23fe17fc45f83ff497ea2fcc5fb8bf5006300c581bd8337061b0c3b1ace303660dcd1b9a0db01b6816c02d8a17047618edca3810f041e843cc07808f411e423d847888f511e200d2018d033d061d0c76193a34ec6034c869a1b360d641ad815902b442e226d185950b5a16e82d439b41b2836906c20da01b60e641cca0184032406b40c741974307468e8d0d188d341a6c34d035806b105680ac10b802b0616142c6859a0b10e6e42cc85fc0b7816702d039807372c6b7adbedfbd757eff9bd6f7fbef37dedfbd9cfa79f3f3ffe7fecfa9a7594677afef5bbd737efefdd2f7abef17de5fbdff7879f6f3eb67cacfb5a776467f6d6fbb3f77cde37bfef79fef67de8e7ddcf8f9f7f3ef67dacf9da76c46d7dc5fbb7f70bde77bddf7ffef5fde6e7cbcfaf9f3b3e967dad3ba23fbee37dc9fb976f3edef7bc9f7a7ef1e4e113db51ffd36fa6f7ad7edfff707ee7fddfb795ef47de3fbd693b5a77b87fdefdf993fbf7f6fd7c27d845f0a7e4b0fff5af731fb7f2ecefbff6f4ede2dbd4f7b9ef0fde4e7d12794cffc867fad9f5bbeb2bee97dd7fbb5ef5ede87bd8f783efff5eec1dad3b54376c676cffedabeb3976f7ddbb7a7f71edff3bc4f799ef3f5ff27d5cf90cf6d1ffd0d2a1ab637fa6ffacdf5b2eb0beeffdcbfb8ff766de07bc8f7afaf7f5e2e7c543b5a77306860fed9bdb36fd6e7dfedda9f70edeadbc9b7bcef59de853c347a68f1906020cfe99bd34fd6c7dfdeda1f70feeedbd1b798ef71decd1ce07b5a73f06de0d7e187e30fe65fcc3fd97fbfebe38fc03fae3f7c7e58fda1f9c3f707ff60d2c1b6c35ec6bf4dcd997eb67b667dc4fb9b6f5deee9bc0cb814f781ed03ff419c833e87f68c7e9fbd30fd64bac8fb81f7fdeef3dfe7b8f47590e781cb039f031e063f8d7f1b7f31fe69fedbfdbbfbfc7e32fd65fa43f217ec0fd85fab030606be8dfb1b7b3ff668bafeedbef74dee7bdc1b7b26f44deb03d907940f691e740c8818fa37746ef4db75aaeb70d6dbddd7b8ef74aeff9dff8b8c87650e181d007b7031f067f8d3f9bbf337f681fcf1fb63f087e80fd05f803f017ecc0d5c1ff6379c7fdcff75a3bb07765bdd4b795777ceea11fe038c0f440e103ca81a28353466b4cb75ab6b7ad66bdcebb85773ceeac2c585a8075836c01fe01fe037e06fe0dfe1a7e37fe6bfcd6bf9d7f7afff5fc5bfab7f0efe9dfcbbfb77f3efe8bfc97fb2ff15feabfcd7fbaff0afe95fcabf817f42fe45fd8bfa97f10fea1fcc3fb87f68fe91ffe3fbc7f38feb1fc63ffe7f7cfe79fd73f8e7f05fec3fc87fa0ff01fe23fd4dfb9bf51fe63fd1df83bf277eaefdc7f84ff49fe53fda7f8cff39fef3ffe7f81ff43fec7fc4ffa9ff33fee7fc95fa2bf0ffed80dd819703fd87fe8cfb1a7b356e7feecdddbbbbf776aeec9ddb3bb0eee5dddbbb8f775eee7dddfbbff777aeff5dc2b7a56f2aded5bc6b7ad6f3adef5bfeb7996f72dffcbdf979f2f5e5e3cbd297b52f2a5ff4bde979d2f5a5e34bdc97992ffc5ef8bcf17ae2f1c5ea8bdd179aaf755e7abdf57feaf5d5e1ebd3d78baf575e6ebddd7fbaf393e327d64fb49f713e867c8cfb19f133e06bc24f859f7406f40df41af437f465e8db6982d35ed66daddb59adb75b6ab6c1bba37726eecddc5bbab7736eeeddd3bb8d775aee5addb5b8eb75d6e7addf5bfeb76b6e7eddfdbffb75f6e3eddbdb97b74f6e1eddb9b9737fe6efcdcf9baf371e6ff4dde9b9d37526ee4dcc9bae371c6e78dd31b8a37246e08dc98ba317062e345d28bb117022e505d20bbd473a8e351d2a385472a8ee21cc4382876416482c503a0037807fc0ffc1ffc37fc7ff8fff9bffbfff60dfd1bf937f66fe6dfddbf8f7f5efefdfffbf86ff4dfe5bfdb7f8eff5dfe7bfdf7ffeff1afed5fc4bf947f72fe65fdd3f9a7f54fe29fc93fb27f44fe09fdb3f967f4cfe57fc6ffadff3bfef7ffeff8bff57fe6ffd1ff93ff67feefffdffa7ff2ffed2fc3dfa7bf6ffe3ffd7ff9fff2f7edefc7dfafbf7ffffffcfdfbfbfff7ee3ecc7da8fb11f6e00c701a7037706fb0cbb1fce336e6edcd3dd87bb2f76deedfdd9fbb1f76beec5dd81b7436e46dd8db99b7736e26dd4dbadb7665e4cbd197832f165eacbdd979b2f6e5e5cbd397872f0a5ec4bc897a12f025ea4bc497b62f2c5e98bc317b22f245e08bd1178a2f155e8abc157b2af255e3abc357a6af2d5edabc1d7a3af275ecebca4f809f413e427d84f989f113ea27c00da81b1036606cc0196033606760cf61b7a36ec62b4fdd9ff6b7ed61b6d36d96db6db67b6df6dfedb616e12dd25b94b7696ff2dde5b9cb74d6ecadc95b95b70b6e36dfedbbdb73b6feeddddb9bb7576e2edd99bbb37366eacdc59bb5372a6e94dc49bb137586e30dce1bb037206ee85cd0baa17582e305c00bb047208e211c84d809b2616f42da85a90b1216842da05940b4816a82c505a80b0416c02c805b0032006d00fe81ae836e867e8c3d1a7a375a6ab4cfb58f6b0ed69dacbb5b76b1db6bb6c56d80b7416e42dc45ba8b7716e62dc65bacb70d6e8adc15baab7156eeadcd5ba5b7676e4edd1db83b74e6e1cdd19b8337266eb4dc69b8537226e84dc09ba437086e50dd01b8037642e485d80b9017402e205d02380476136826d985fd0b3a16942d885910b0216b02c605840b7016882cc05880b4016002c13f00fe05fc1bf81ff07fe077c1ef819f023e0fbc0f7836f01de0ebc0d780af025e00bc09b803f017e06fc1df80ff02be037c04f801f02de0f3c0e780cf071e01bc0c7814f009e006c01b80b7036e0edc07b81f707ee0f5c0eb80d707ce079c073816700ce043c007808f032a0fd405683ad077a0f641d4837702ee015c04b8117074e071c0d38387014e049c013809503ea04b41f681bd03b205641cd8077072e065c00b83c7018e051c0238187010e041c003811501ea00b40f6807d01b206e40cd83db06f604ec1d583cb03960fcc1b981b307c60e8c0d1801500ea053407680bd07320fa404d81db02b602ec0b580ab019607cc1d980b303c6038c0518105026a01340d6813d0332016408d80db00b600ec0d5814b01e605cc039813302c6048c0118005006a0434036803d023207a41fc83fb02f60fac035838b00960f4c0a9803300c6050c08183a5024a05141ea8375079a05b40be809901d207e40fd83bb03d604ac0c5810b03a60e4c08983c30086060c1f28025008a07540ba81cd073a0f741be816901f203ec03d80eb0056022c00580d300a6024c0e1838300060794052838501aa0ed4066819d03ba0ff40348379025206ec03883d1072202441f081930026030c1c0808301ca0f140628395036a0e3404e80dd003204e40bc80a906e20ec40e88151022207840308121078206040808165038a06140aa800d031a04740ae81fd007201e401480f1036204c4028819102c20e8401081c10282020403281a5010a015405a808d003a017407e80b9077206a40b880b10062034400880e10342028406080410002060a04140028085001a0434186828d011a06341c6804d049a05341a680cd059a07341e6802d065a02b409682ad035a0eb4136806d02da0db40f680ed05da0fb418e809d053a067408e839d05ba07741ee803d027a0cf405e82bd037a0ef400e80dd00fa09f40be837d01fa0bf40fe83fd001800b000e003c00f80d040a0804104820f04190816106c209841f08091052200c4098833103620ec417881f107e20aa405483e903d20ba4074826900d205a41b480d905b20f641428185070a01141228145018a0b140e283c504ca039417281e507ca0a5402a825502aa07541ea81b5076a05d40fa805d06ba00400380038004801d01c08281020203040e0812105420e8407081e102220644028835101620ac4038817106e203c416480c9079207241848329025200a40d483a902320c6402c825906b2076405c82b903720ee40bc8379068a009419282a500ca05941b28315012a0e541aa8035066a0ad413a837507ea057401000080030001001a01810102000418082c1004202840d0806105c20044188839104a2054406882d103a20f44138824900920d240a4800902120a2404481890712006404c829903320e640ac803902720ce403c827901f20be40fc83f9024a02940d283a5002a04540ca80d505aa04d405a807501ea0bd412e8000006000a003c0014) i+65536*(entry 47 0xdf8eef806fa1bf2ddf20df637e1bbe61be46fc977c437ca5f82ef846f89bf15df28df0b7e6bbe09be96fc077c937cadf90ef8a6fb5bf11df34df1b7e63be19beb6fc277cb37cedf94ef8e6fbdbf19df3cdffb7e73bef9be2efc24fc8b7cddf809f896fbbbf213f32dff77e227e0dbe0afcc4fc9b7d87d9cbd98bd90fb197b117b41f652f642f603ec25ec05ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) i
def switch(i:ℕ):=alternative (offer i) (direction i)
private theorem trafficjoin(p n:ℕ)
  (u:allN p switch=true)(v:allN n (fun j=>switch (p+j))=true):
  allN (p+n) switch=true:=by
 refine allN_eq.mpr ?_
 intro j hj
 by_cases h:j<p
 · exact allN_eq.mp u j h
 have hx:=allN_eq.mp v (j-p) (by omega)
 rwa[show p+(j-p)=j by omega] at hx
private theorem trafficup0:allN 0 switch=true :=Kq
private theorem nC6p:allN 96 switch=true:=trafficjoin 0 96 trafficup0 Kq
private theorem nC5L:allN 192 switch=true:=trafficjoin 96 96 nC6p Kq
private theorem nC5W:allN 288 switch=true:=trafficjoin 192 96 nC5L Kq
private theorem nC57:allN 384 switch=true:=trafficjoin 288 96 nC5W Kq
private theorem nC6i:allN 480 switch=true:=trafficjoin 384 96 nC57 Kq
private theorem nC6l:allN 576 switch=true:=trafficjoin 480 96 nC6i Kq
private theorem nC6m:allN 672 switch=true:=trafficjoin 576 96 nC6l Kq
private theorem nC6n:allN 768 switch=true:=trafficjoin 672 96 nC6m Kq
private theorem nC6o:allN 864 switch=true:=trafficjoin 768 96 nC6n Kq
private theorem nC6q:allN 960 switch=true:=trafficjoin 864 96 nC6o Kq
private theorem nC5C:allN 1056 switch=true:=trafficjoin 960 96 nC6q Kq
private theorem nC5D:allN 1152 switch=true:=trafficjoin 1056 96 nC5C Kq
private theorem nC5E:allN 1248 switch=true:=trafficjoin 1152 96 nC5D Kq
private theorem nC5F:allN 1344 switch=true:=trafficjoin 1248 96 nC5E Kq
private theorem nC5G:allN 1440 switch=true:=trafficjoin 1344 96 nC5F Kq
private theorem nC5H:allN 1536 switch=true:=trafficjoin 1440 96 nC5G Kq
private theorem nC5I:allN 1632 switch=true:=trafficjoin 1536 96 nC5H Kq
private theorem nC5J:allN 1728 switch=true:=trafficjoin 1632 96 nC5I Kq
private theorem nC5K:allN 1824 switch=true:=trafficjoin 1728 96 nC5J Kq
private theorem nC5M:allN 1920 switch=true:=trafficjoin 1824 96 nC5K Kq
private theorem nC5N:allN 2016 switch=true:=trafficjoin 1920 96 nC5M Kq
private theorem nC5O:allN 2112 switch=true:=trafficjoin 2016 96 nC5N Kq
private theorem nC5P:allN 2208 switch=true:=trafficjoin 2112 96 nC5O Kq
private theorem nC5Q:allN 2304 switch=true:=trafficjoin 2208 96 nC5P Kq
private theorem nC5R:allN 2400 switch=true:=trafficjoin 2304 96 nC5Q Kq
private theorem nC5S:allN 2496 switch=true:=trafficjoin 2400 96 nC5R Kq
private theorem nC5T:allN 2592 switch=true:=trafficjoin 2496 96 nC5S Kq
private theorem nC5U:allN 2688 switch=true:=trafficjoin 2592 96 nC5T Kq
private theorem nC5V:allN 2784 switch=true:=trafficjoin 2688 96 nC5U Kq
private theorem nC5X:allN 2880 switch=true:=trafficjoin 2784 96 nC5V Kq
private theorem nC5Y:allN 2976 switch=true:=trafficjoin 2880 96 nC5X Kq
private theorem nC5Z:allN 3072 switch=true:=trafficjoin 2976 96 nC5Y Kq
private theorem nC50:allN 3168 switch=true:=trafficjoin 3072 96 nC5Z Kq
private theorem nC51:allN 3264 switch=true:=trafficjoin 3168 96 nC50 Kq
private theorem nC52:allN 3360 switch=true:=trafficjoin 3264 96 nC51 Kq
private theorem nC53:allN 3456 switch=true:=trafficjoin 3360 96 nC52 Kq
private theorem nC54:allN 3552 switch=true:=trafficjoin 3456 96 nC53 Kq
private theorem nC55:allN 3648 switch=true:=trafficjoin 3552 96 nC54 Kq
private theorem nC56:allN 3744 switch=true:=trafficjoin 3648 96 nC55 Kq
private theorem nC58:allN 3840 switch=true:=trafficjoin 3744 96 nC56 Kq
private theorem nC59:allN 3936 switch=true:=trafficjoin 3840 96 nC58 Kq
private theorem nC6a:allN 4032 switch=true:=trafficjoin 3936 96 nC59 Kq
private theorem nC6b:allN 4128 switch=true:=trafficjoin 4032 96 nC6a Kq
private theorem nC6c:allN 4224 switch=true:=trafficjoin 4128 96 nC6b Kq
private theorem nC6d:allN 4320 switch=true:=trafficjoin 4224 96 nC6c Kq
private theorem nC6e:allN 4416 switch=true:=trafficjoin 4320 96 nC6d Kq
private theorem nC6f:allN 4512 switch=true:=trafficjoin 4416 96 nC6e Kq
private theorem nC6g:allN 4608 switch=true:=trafficjoin 4512 96 nC6f Kq
private theorem nC6h:allN 4704 switch=true:=trafficjoin 4608 96 nC6g Kq
private theorem nC6j:allN 4800 switch=true:=trafficjoin 4704 96 nC6h Kq
private theorem nC6k:allN 4873 switch=true:=trafficjoin 4800 73 nC6j Kq
theorem traffic:allN 4873 switch=true:=nC6k
def nb9G:Ticket:=⟨6,6,1,1,1,12,16843568534⟩
theorem nhY3:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) nb9G 14875 &&
  decide (visible (flagsPeak j) nb9G∧18+2≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick))
   16 (rootOf 7) 8123=true:=by decide+kernel
def nb9H:Ticket:=⟨6,6,1,1,13,24,19732736656⟩
theorem nhY4:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) nb9H 14875 &&
  decide (visible (flagsPeak j) nb9H∧18+2≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick))
   16 (rootOf 7) 3315=true:=by decide+kernel
def nb9I:Ticket:=⟨6,6,1,1,25,32,22845630061⟩
theorem nhY5:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) nb9I 14875 &&
  decide (visible (flagsPeak j) nb9I∧18+2≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick))
   16 (rootOf 7) 7923=true:=by decide+kernel
def nb9J:Ticket:=⟨6,6,1,1,33,46,23480978125⟩
theorem nhY6:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) nb9J 14875 &&
  decide (visible (flagsPeak j) nb9J∧18+2≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick))
   16 (rootOf 7) 4083=true:=by decide+kernel
def nb9K:Ticket:=⟨6,6,1,1,47,60,26500000000⟩
theorem nhY7:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) nb9K 14875 &&
  decide (visible (flagsPeak j) nb9K∧18+2≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick))
   16 (rootOf 7) 1715=true:=by decide+kernel
def nb9L:Ticket:=⟨6,6,1,1,61,61,26500000000⟩
theorem nhY8:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) nb9L 14875 &&
  decide (visible (flagsPeak j) nb9L∧18+2≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick))
   16 (rootOf 7) 1577=true:=by decide+kernel
def nb9M:Ticket:=⟨17,1,1,1,1,6,15941148320⟩
theorem nhY9:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) nb9M 14875 &&
  decide (visible (flagsPeak j) nb9M∧19+2≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick))
   16 (rootOf 7) 361=true:=by decide+kernel
def nb9N:Ticket:=⟨17,1,1,1,7,15,18630708729⟩
theorem nhZ0:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) nb9N 14875 &&
  decide (visible (flagsPeak j) nb9N∧19+2≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick))
   16 (rootOf 7) 2409=true:=by decide+kernel
def nb9O:Ticket:=⟨17,1,1,1,16,30,22995134040⟩
theorem nhZ1:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) nb9O 14875 &&
  decide (visible (flagsPeak j) nb9O∧19+2≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick))
   16 (rootOf 7) 1385=true:=by decide+kernel
def nb9P:Ticket:=⟨17,1,1,1,31,48,24342933193⟩
theorem nhZ2:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) nb9P 14875 &&
  decide (visible (flagsPeak j) nb9P∧19+2≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick))
   16 (rootOf 7) 873=true:=by decide+kernel
def nb9Q:Ticket:=⟨17,1,1,1,49,49,26500000000⟩
theorem nhZ3:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) nb9Q 14875 &&
  decide (visible (flagsPeak j) nb9Q∧19+2≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick))
   16 (rootOf 7) 24=true:=by decide+kernel
def nb9R:Ticket:=⟨18,1,1,1,1,8,17446158568⟩
theorem nhZ4:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) nb9R 14875 &&
  decide (visible (flagsPeak j) nb9R∧20+2≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick))
   16 (rootOf 7) 713=true:=by decide+kernel
def nb9S:Ticket:=⟨18,1,1,1,9,20,22888612940⟩
theorem nhZ5:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) nb9S 14875 &&
  decide (visible (flagsPeak j) nb9S∧20+2≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick))
   16 (rootOf 7) 3177=true:=by decide+kernel
def nb9T:Ticket:=⟨18,1,1,1,21,39,23738996330⟩
theorem nhZ6:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) nb9T 14875 &&
  decide (visible (flagsPeak j) nb9T∧20+2≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick))
   16 (rootOf 7) 3689=true:=by decide+kernel
def nb9U:Ticket:=⟨18,1,1,1,40,40,26500000000⟩
theorem nhZ7:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) nb9U 14875 &&
  decide (visible (flagsPeak j) nb9U∧20+2≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick))
   16 (rootOf 7) 536=true:=by decide+kernel
def nb9V:Ticket:=⟨19,1,9301,9301,1,1,26500000000⟩
theorem nhZ8:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) nb9V 14875 &&
  decide (visible (flagsPeak j) nb9V∧21+2≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick))
   16 (rootOf 7) 99=true:=by decide+kernel
def nb9W:Ticket:=⟨19,1,1,1,1,7,19987837918⟩
theorem nhZ9:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) nb9W 14875 &&
  decide (visible (flagsPeak j) nb9W∧21+2≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick))
   16 (rootOf 7) 51=true:=by decide+kernel
def nb9X:Ticket:=⟨19,1,1,1,8,16,23749074154⟩
theorem nh0a:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) nb9X 14875 &&
  decide (visible (flagsPeak j) nb9X∧21+2≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick))
   16 (rootOf 7) 2099=true:=by decide+kernel
def nb9Y:Ticket:=⟨19,1,1,1,17,17,26500000000⟩
theorem nh0b:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) nb9Y 14875 &&
  decide (visible (flagsPeak j) nb9Y∧21+2≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick))
   16 (rootOf 7) 1048=true:=by decide+kernel
def nb9Z:Ticket:=⟨20,1,9301,9301,1,1,26500000000⟩
theorem nh0c:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) nb9Z 14875 &&
  decide (visible (flagsPeak j) nb9Z∧22+2≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick))
   16 (rootOf 7) 2547=true:=by decide+kernel
def nb90:Ticket:=⟨20,1,1,1,1,6,20641237595⟩
theorem nh0d:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) nb90 14875 &&
  decide (visible (flagsPeak j) nb90∧22+2≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick))
   16 (rootOf 7) 3747=true:=by decide+kernel
def nb91:Ticket:=⟨20,1,1,1,7,12,23437744047⟩
theorem nh0e:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) nb91 14875 &&
  decide (visible (flagsPeak j) nb91∧22+2≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick))
   16 (rootOf 7) 1443=true:=by decide+kernel
def nb92:Ticket:=⟨20,1,1,1,13,13,26500000000⟩
theorem nh0f:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) nb92 14875 &&
  decide (visible (flagsPeak j) nb92∧22+2≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick))
   16 (rootOf 7) 2072=true:=by decide+kernel
def band23:Ticket:=⟨21,1,1,1,1,1,26500000000⟩
theorem edge23:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) band23 14875 &&
  decide (visible (flagsPeak j) band23∧25≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick)) 16 (rootOf 7) 99=true:=by decide+kernel
def band24:Ticket:=⟨22,1,1,1,1,1,26500000000⟩
theorem edge24:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) band24 14875 &&
  decide (visible (flagsPeak j) band24∧26≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick)) 16 (rootOf 7) 2547=true:=by decide+kernel
def band25:Ticket:=⟨23,1,1,1,1,1,26500000000⟩
theorem edge25:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) band25 14875 &&
  decide (visible (flagsPeak j) band25∧27≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick)) 16 (rootOf 7) 577=true:=by decide+kernel
def band26:Ticket:=⟨24,1,1,1,1,1,26500000000⟩
theorem edge26:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) band26 14875 &&
  decide (visible (flagsPeak j) band26∧28≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick)) 16 (rootOf 7) 8=true:=by decide+kernel
def outsideRow:Ticket:=⟨25,1,1,1,1,1,26500000000⟩
theorem outside:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) (outsideRow) 14875 &&
  decide (visible (flagsPeak j) (outsideRow)∧(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).z=0)) 16 (rootOf 7) 0=true:=by decide+kernel
end Iris71.Certificate.Corridor.Auction.Port.Peak
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Port.Peak
open Iris71.Geo Iris71.Geo.Radial Iris71.Dual Iris71.Certificate.Corridor.Auction.Peak
variable{x y a b c j d m:ℕ}{r:Ticket}{N:ℚ}
def OpenFlags(f x y a b:ℕ):Prop:=
 (f.testBit 1=true→500≤a) ∧
 (f.testBit 2=true→1≤y∧(1≤x∧18≤b∨2≤x∧14≤b ∨
  3≤x∧10≤b∨4≤x∧6≤b)) ∧
 (f.testBit 3=true→x=4∧y=2)∧AxisFloor f x y b
def CoveredPeak(x y a b:ℕ)(N:ℚ):Prop:=
 ∃k i,4≤k∧k≤7∧Path Iris71.Certificate.Corridor.Auction.Peak.boundsPeak i (rootOf k) ∧
  Bid (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak i) (14875/1000) x y a b N∧OpenFlags (flagsPeak i) x y a b
theorem traverse_ok{ok:ℕ→Bool}(q:traverse ok d j m=true):
  ∃i,Path Iris71.Certificate.Corridor.Auction.Peak.boundsPeak i j∧ok i=true:=by
 induction d generalizing j m with
 | zero=>contradiction
 | succ d ih=>
  simp only[traverse] at q
  split at q
  · exact⟨j,Path.leaf (by assumption),q⟩
  rename_i h
  split at q
  · obtain⟨i,p,he⟩:=ih q
    exact⟨i,.left h p,he⟩
  obtain⟨i,p,he⟩:=ih q
  exact⟨i,.right h p,he⟩
theorem take_ok(h:takePath r m=true)(hc:r.covers x y a b)
  (hn:N≤val (discount r)):CoveredPeak x y a b N:=by
 obtain⟨i,hp,ht⟩:=traverse_ok h
 simp only[Bool.and_eq_true,decide_eq_true_eq] at ht
 obtain⟨u,he⟩:=test.sound ht.1
 have hf:=hc.cls he
 obtain⟨rfl,rfl,ha,_,hb,_⟩:=hc
 refine⟨4+m%4,i,by omega,by omega,hp,?_,?_⟩
 · exact u.relax (by norm_num) (u.cls.trans hf.symm) le_rfl ha hb hn (.inr (.inl le_rfl))
 obtain⟨v,w,t,vf⟩:=ht.2
 refine⟨fun h=>(v h).trans ha,?_,t,AxisFloor.mono vf le_rfl hb⟩
 intro h
 obtain⟨s,k⟩:=w h
 exact⟨s,by clear * - hb k; omega⟩
theorem choose_ok(h:alternative r m=true)(hc:r.covers x y a b):
  ∃t:Ticket, ∃v:ℕ,takePath t v=true∧t.covers x y a b∧t.rate=r.rate:=by
 obtain⟨hx,hy,ha,ha',hb,hb'⟩:=hc
 unfold alternative at h
 split at h
 · rename_i p
   obtain⟨_,_,hl,hu⟩:=p
   obtain⟨c,d⟩:=Bool.and_eq_true_iff.mp h
   by_cases u:b≤80
   · exact⟨_,_,c,⟨hx,hy,ha,ha',hb,u⟩,rfl⟩
   exact⟨_,_,d,⟨hx,hy,ha,ha',show 81≤b by omega,hb'⟩,rfl⟩
 split at h
 · simp only[Bool.and_eq_true] at h
   by_cases u:a≤900
   · exact⟨_,_,h.1.1.1,⟨hx,hy,ha,u,hb,hb'⟩,rfl⟩
   by_cases v:a≤3000
   · exact⟨_,_,h.1.1.2,⟨hx,hy,show 901≤a by omega,v,hb,hb'⟩,rfl⟩
   by_cases w:a≤6000
   · exact⟨_,_,h.1.2,⟨hx,hy,show 3001≤a by omega,w,hb,hb'⟩,rfl⟩
   exact⟨_,_,h.2,⟨hx,hy,show 6001≤a by omega,ha',hb,hb'⟩,rfl⟩
 exact⟨_,_,h,⟨hx,hy,ha,ha',hb,hb'⟩,rfl⟩
theorem transport(hj:j<desk0.book.size)(hc:(offer j).covers x y a b)
  (cost:∀r:Ticket,r.covers x y a b→ r.rate=(offer j).rate→N≤val (discount r)):
  CoveredPeak x y a b N:=by
 have h:alternative (offer j) (direction j)=true:=allN_eq.mp traffic j hj
 obtain⟨r,m,hp,hr,hc⟩:=choose_ok h hc
 exact take_ok hp hr (cost _ hr hc)
end Iris71.Certificate.Corridor.Auction.Port.Peak
end
end
end
end
section
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
section
namespace Pressure
namespace Tiny
variable{P Q:Panel}{A:I→Frame}{q:I→ℕ}{d y B w m u S E:ℕ}
 {f:K→ Polynomial L}{Γ:Finset K}
variable{a b l r x z h k c e n lo hi:ℕ}
namespace Rule
def p4200:Rule:=⟨4,2,0,158792,69,15,51,26,0,268000,⟨57586000,29400000,0⟩,⟨42900000,30576000,0⟩⟩
theorem ns2b:p4200.Checked 100000:=by
 apply by_tests
 · unfold regular;decide+kernel
 · decide+kernel
 · decide+kernel
def p4201:Rule:=⟨4,2,0,158792,69,15,51,26,268001,786434,⟨88036000,14175000,0⟩,⟨74568000,14742000,0⟩⟩
theorem ns2c:p4201.Checked 100000:=by
 apply by_tests
 · unfold regular;decide+kernel
 · decide+kernel
 · decide+kernel
def p4210:Rule:=⟨4,2,1,158792,69,15,51,26,0,289865,⟨73161000,28700000,0⟩,⟨59098000,29848000,0⟩⟩
theorem ns2d:p4210.Checked 100000:=by
 apply by_tests
 · unfold regular;decide+kernel
 · decide+kernel
 · decide+kernel
def p4211:Rule:=⟨4,2,1,158792,69,15,51,26,289866,655361,⟨87336000,14525000,14175000⟩,⟨73840000,15106000,14742000⟩⟩
theorem ns2e:p4211.Checked 100000:=by
 apply by_tests
 · unfold regular;decide+kernel
 · decide+kernel
 · decide+kernel
def p4220:Rule:=⟨4,2,2,158792,69,15,51,26,0,280000,⟨88386000,28000000,0⟩,⟨74932000,29120000,0⟩⟩
theorem ns2f:p4220.Checked 100000:=by
 apply by_tests
 · unfold regular;decide+kernel
 · decide+kernel
 · decide+kernel
def p4221:Rule:=⟨4,2,2,158792,67,16,50,26,385000,524288,⟨115271000,375000,14250000⟩,⟨102856000,390000,14820000⟩⟩
theorem ns2g:p4221.Checked 100000:=by
 apply by_tests
 · unfold regular;decide+kernel
 · decide+kernel
 · decide+kernel
end Rule
theorem nhX4(hgap:¬(a=2∧280000<x∧x<385000))(ha:a+2≤4)(hx:x≤limit 4 2 a):
  ∃R:Rule,R.Checked 100000∧R.d=4∧R.y=2∧R.a=a∧R.cap=158792∧R.lo≤x∧x≤R.hi:=by
 rcases (show a=0∨a=1∨a=2 by omega) with rfl|rfl|rfl
 · by_cases h:x≤268000
   · exact⟨_,Rule.ns2b,rfl,rfl,rfl,rfl,Nat.zero_le _,h⟩
   exact⟨_,Rule.ns2c,rfl,rfl,rfl,rfl,Nat.lt_of_not_ge h,hx⟩
 · by_cases h:x≤289865
   · exact⟨_,Rule.ns2d,rfl,rfl,rfl,rfl,Nat.zero_le _,h⟩
   exact⟨_,Rule.ns2e,rfl,rfl,rfl,rfl,Nat.lt_of_not_ge h,hx⟩
 · by_cases h:x≤280000
   · exact⟨_,Rule.ns2f,rfl,rfl,rfl,rfl,Nat.zero_le _,h⟩
   exact⟨_,Rule.ns2g,rfl,rfl,rfl,rfl,(by change 385000≤x;omega),hx⟩
end Tiny
end Pressure
end
section
namespace Pressure
namespace Tiny
variable{P Q:Panel}{A:I→Frame}{q:I→ℕ}{d y B w m u S E:ℕ}
 {f:K→ Polynomial L}{Γ:Finset K}
variable{a b l r x z h k c e n lo hi:ℕ}
open Germ
theorem nv9M{D:I→ℕ}(T:∀i,Chip f Γ (A i) E (D i))(hg:GridData A f Γ)
  (hD:∀i,D i≤2)(hf:2000000≤E)(hc:158792≤ ∑i,D i):
  Γ.card≤100000*E:=by
 have hs:∀r≤2,pureSite r 339 67 37 15≤238317+271985*r:=by
  intro r hr
  interval_cases r<;>decide+kernel
 have ht:=residual_price (n:=80020) T hg hD hf Dp Dp hs
  (by decide+kernel) Dp (by decide+kernel) Dp hc
 clear * - hf ht; omega
namespace Sixth
def need(j:ℕ):=52+(if 6≤j then 8 else 0)
def base(q:I→ℕ):Board:=⟨4,2,72,15,fun i=>need (q i)⟩
def liftHeight(q:I→ℕ):=9261880+8*cnt q 6
theorem slots{j:ℕ}(hj:j≤6):
  23*area 72 15 (need j)≤22*area 68 13 (need j-j) +
   90707+17267*cost 2 2 j+(if 6≤j then 43760 else 0) ∧
  23*area 72 15 (need j)≤23*area 68 13 (need j-j) +
   74796+20263*cost 2 2 j+(if 6≤j then 36984 else 0) ∧
  area 72 15 (need j)+area 68 13 (need j-j)≤44283 ∧
  (if 6≤j then 2 else 0)≤rho 4 2 j:=by
 interval_cases j<;>decide+kernel
theorem fees(hq:∀i,q i≤6)(hc: ∑i,cost 2 2 (q i)≤x)
  (hr: ∑i,rho 4 2 (q i)≤158792):
  23*(base q).fullFee≤22*(base q).subFee q +
   (262144*90707+17267*x)+43760*cnt q 6 ∧
  23*(base q).fullFee≤23*(base q).subFee q +
   (262144*74796+20263*x)+36984*cnt q 6 ∧
  (base q).fullFee+(base q).subFee q≤262144*44283 ∧
  cnt q 6≤79396:=by
 have h₁:=sum_le_sum (s:=univ) fun i _=>(slots (hq i)).1
 have h₂:=sum_le_sum (s:=univ) fun i _=>(slots (hq i)).2.1
 have h₃:=sum_le_sum (s:=univ) fun i _=>(slots (hq i)).2.2.1
 have h₄:=sum_le_sum (s:=univ) fun i _=>(slots (hq i)).2.2.2
 simp only[sum_add_distrib,←mul_sum,←sum_filter,sum_const,smul_eq_mul,card_univ,
  IRSProfile.card_index] at h₁ h₂ h₃ h₄
 simp only[Board.fullFee,Board.subFee,base,cnt,Nat.reduceSub]
 clear * - hc hr h₁ h₂ h₃ h₄; omega
theorem bottom(q:I→ℕ):
  4268576592+1048*8*cnt q 6≤layers 72 15 (liftHeight q):=by
 have h:=Miss.layer_floor 72 15 (liftHeight q)
 rw[show cols 72 15=1048 by decide+kernel,
  show weights 72 15=41488 by decide+kernel] at h
 unfold d₀ at h
 unfold liftHeight at *
 omega
theorem top(hlo:280000≤x)(hhi:x≤385000)(h:4*d₀+x≤ht P)(hn₀:cnt q 6≤79396):
  layers 68 13 (liftHeight q-ht P)≤3072201720+847*(8*cnt q 6+(385000-x)):=by
 let n:=8*cnt q 6+(385000-x)
 have hn:n≤740168:=by unfold n;omega
 have hstep:(740168-n+n)*(740168-n)=(740168-n)*740168+n*0:=by
  rw[Nat.sub_add_cancel hn,mul_zero,add_zero,mul_comm]
 have hs:=layers_line 68 13 9092764 0 hstep
 rw[Nat.sub_add_cancel hn,show layers 68 13 (9092764-(0+740168))=3072201720
   by decide+kernel,
  show layers 68 13 (9092764-(0+0))=3698982420 by decide+kernel] at hs
 refine(layers_mono (show liftHeight q-ht P≤9092764-(0+(740168-n)) from ?_)).trans ?_
 · unfold liftHeight
   unfold d₀ at h
   dsimp[n]
   clear * - hlo hhi h hn; omega
 · dsimp[n] at *
   clear * - hn hs; omega
theorem room_price(hq:∀i,q i≤6)(hc: ∑i,cost 2 2 (q i)≤x)
  (hr: ∑i,rho 4 2 (q i)≤158792)(hx:4*d₀+x≤ht P)(hlo:280000≤x)(hhi:x≤385000)
  (he:degreeOf 3 P≤E)(hE:2000000≤E):
  (23*E-degreeOf 3 P)*layers 68 13 (liftHeight q-ht P)+(23*E+72)*(base q).fullFee <
   23*E*layers 72 15 (liftHeight q)+(23*E-degreeOf 3 P-72)*(base q).subFee q:=by
 obtain⟨h₁,h₂,h₃,h₄⟩:=fees hq hc hr
 have h₅:=bottom q
 have h₆:=top hlo hhi hx h₄
 exact mix_width (c:=4000000) he Dp hE (by omega) (by clear * - hlo hhi h₁ h₂ h₃ h₄ h₅ h₆; omega) (by omega)
def loss(A:I→Frame)(f:Polynomial L)(z:L)(q:I→ℕ):=
 (univ.filter fun i=>6≤q i∧ ¬(A i).hit f z).card
theorem filter_price(hg:GridData A f Γ)(hi:Irreducible P)
  (hu:jdeg P=4)(hv:degreeOf 1 P=2)
  (he:degreeOf 3 P+4≤E)(hE:2000000≤E)
  (hh:Exact A P q)(hz:Solves f Γ P):
  ∃Δ⊆Γ,Γ.card≤Δ.card+6013*E ∧
   ∀z∈Δ,loss A (f z) (label z) q≤435:=by
 let R (z:K) (i:I):=6≤q i∧ ¬(A i).hit (f z) (label z)
 let Δ:=Γ.filter fun z=> ¬435<(univ.filter (R z)).card
 have bound (i:I):(Γ.filter fun z=>R z i).card≤10*E:=by
  by_cases hq:6≤q i
  · obtain⟨C⟩:=make_chip hi hu.le hv Dp he hz
     ((pow_dvd_pow _ hq).trans (hh.vanish i))
    have h₀:degreeOf 0 C.W=0:=Nat.eq_zero_of_le_zero C.valCap
    have hJ:jdeg C.W=0:=by
     apply Nat.eq_zero_of_le_zero
     refine jdeg_le.mpr fun e he'=> ?_
     have h₁:=(le_degreeOf_of_mem_support 0 he').trans h₀.le
     have h₂:=(le_degreeOf_of_mem_support 1 he').trans C.freeV.le
     omega
    have hH:ht C.W≤0:=by
     refine ht_le.mpr fun e he'=> ?_
     have h₁:=(jdeg_index he').trans hJ.le
     have h₂:=(le_degreeOf_of_mem_support 2 he').trans C.freeX.le
     unfold grade
     rw[Nat.eq_zero_of_le_zero h₁,mul_zero,zero_add]
     exact h₂
    have sol:Solves f (Γ.filter fun z=>R z i) C.W:=by
     intro z hz'
     obtain⟨hz',_,hm⟩:=mem_filter.mp hz'
     have hd:=C.miss z hz' Dp hm
     rw[sample_fixed hJ _ (f z)] at hd
     by_contra hn
     have hl:=(Polynomial.natDegree_le_of_dvd hd hn).trans
      ((sample_degree (hg.degree z hz') (label z) C.W).trans hH)
     rw[Polynomial.natDegree_X] at hl
     omega
    have hs:=hg.values (filter_subset ..) C.nonzero C.freeV
     (show degreeOf 0 C.W≤2 by omega) C.seed Dp Dp sol
    clear * - hE hs; omega
  · simp[R,hq]
 refine⟨Δ,filter_subset ..,?_,fun z hz'=>le_of_not_gt (mem_filter.mp hz').2⟩
 have ht:=charge_generic Γ R (m:=435) bound
 rw[IRSProfile.card_index] at ht
 have hsize:(Γ.filter fun z=>435<(univ.filter (R z)).card).card+Δ.card =
   Γ.card:=card_filter_add_card_filter_not _
 clear * - ht hsize; omega
theorem credit{F:Polynomial L}{z:L}(hs:target≤ score A F z)
  (hl:loss A F z q≤435):
  liftHeight q≤ ∑i,if (A i).hit F z then (base q).need i else 0:=by
 have h (i:I):
   (if (A i).hit F z then 52 else 0)+(if 6≤q i then 8 else 0) =
   (if (A i).hit F z then (base q).need i else 0) +
    (if 6≤q i∧ ¬(A i).hit F z then 8 else 0):=by
  by_cases h₁:(A i).hit F z<;>by_cases h₂:6≤q i<;>simp[base,need,h₁,h₂]
 have ht:=sum_congr (s₁:=univ) (s₂:=univ) rfl fun i _=>h i
 simp only[sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_one] at ht ⊢
 unfold liftHeight cnt
 unfold target score at hs
 unfold loss at hl
 clear * - hs hl ht; omega
theorem price(hg:GridData A f Γ)(hi:Irreducible P)
  (hu:jdeg P=4)(hv:degreeOf 1 P=2)
  (he:degreeOf 3 P+4≤E)(hE:2000000≤E)
  (hh:Exact A P q)(hz:Solves f Γ P)(hq:∀i,q i≤6)
  (hr: ∑i,rho 4 2 (q i)≤158792)(hx:4*d₀+x≤ht P)(hlo:280000≤x)(hhi:x≤385000)
  (hc: ∑i,cost 2 2 (q i)≤x):
  Γ.card≤100000*E:=by
 obtain⟨Δ,hΔ,hpay,hgood⟩:=filter_price hg hi hu hv he hE hh hz
 have hp:(base q).regular:=⟨by change 4≤72;decide,by change 2≤15;decide⟩
 have he':degreeOf 3 P≤E:=by omega
 obtain⟨Q,hQ,hnd,ht⟩:=train_flex (p:=base q) (S:=23*E) (h:=liftHeight q)
  hp hi.ne_zero hu hv hh (room_price hq hc hr hx hlo hhi he' hE)
 have hne:Q≠0:=fun hzero=>hnd (hzero ▸ dvd_zero _)
 obtain⟨h₀,h₁,hz',hH⟩:=box_caps hQ hne
 have hxy:2≤4:=by decide
 have hv':degreeOf 1 Q≤15:=h₁
 have hu':jdeg Q≤72:=h₀
 have heQ:degreeOf 3 Q≤23*E:=hz'.le
 have hsol:Solves f Δ (Syl.mat P Q 15 2).det:=by
  intro z h
  refine Syl.det_zero _ Dp hv.le hv' (hz z (hΔ h)) ?_
  by_contra hn
  have hf:=degree_floor hg.injective (hg.degree z (hΔ h)) hn
   (fun i=>if (A i).hit (f z) (label z) then (base q).need i else 0) (by
    intro i
    split
    · rename_i hit
      obtain⟨M,hM⟩:=ht i
      have hd:=(A i).contact_at hit hM
      rw[map_sub,map_mul,hz z (hΔ h),zero_mul,sub_zero] at hd
      exact hd
    · rw[pow_zero];exact one_dvd _)
  exact hH.not_ge ((credit (hg.hits z (hΔ h)) (hgood z h)).trans hf)
 have hb:=hg.values hΔ (Syl.det_ne hi hv Dp hv' hnd) (Syl.degree_V ..)
  (Syl.degree_U hu hu' hxy) (Syl.degree_Z he' heQ) Dp Dp hsol
 clear * - hE hpay hb; omega
end Sixth
theorem pair42(hg:GridData A f Γ)(hi:Irreducible P)(hu:jdeg P=4)
  (hv:degreeOf 1 P=2)(he:degreeOf 3 P+4≤E)(hE:2000000≤E)
  (hz:Solves f Γ P):Γ.card≤100000*E:=by
 by_cases hs:Γ.card≤10*E+30
 · omega
 obtain⟨q,hq,hh⟩:=exact_profile A hi hu.le (by omega)
 rw[hv] at hq
 rcases le_total 158792 (∑i,rho 4 2 (q i)) with hr|hr
 · let D i:=rho 4 2 (q i)
   let T:∀i,Chip f Γ (A i) E (D i):=fun i=>
    Classical.choice (make_chip hi hu.le hv Dp he hz (hh.vanish i))
   have hD (i:I):D i≤2:=by unfold D rho;have:=hq i;omega
   exact nv9M T hg hD hE hr
 obtain⟨a,ha,hk⟩:=total_cost hg hh hi.ne_zero hv (Nat.le_of_add_right_le he) (not_le.mp hs)
 rw[hu] at ha
 obtain⟨x,hx,hd,hc⟩:=cost_level ha hq hk hu
 by_cases hgap:a=2∧280000<x∧x<385000
 · obtain⟨rfl,hlo,hhi⟩:=hgap
   change ∑i,cost 2 2 (q i)≤x+0 at hc
   exact Sixth.price hg hi hu hv he hE hh hz hq hr hd hlo.le hhi.le (by omega)
 obtain⟨R,hR,hd',hy',ha',hc',hlo,hhi⟩:=nhX4 hgap ha hx
 refine hR.apply hg hi (hu.trans hd'.symm) (hv.trans hy'.symm)
  (by omega) hh hz ?_ ?_ ?_ hlo hhi ?_ (Nat.le_of_add_right_le he) hE
 · rw[hd',hy'];exact hq
 · rw[hd',hy',hc'];exact hr
 · rw[ha',hy',hd'];exact hc
 · rw[hd'];exact hd
theorem pair_count(hg:FieldData A f Γ)(hn:P≠0)(hf:Solves f Γ P)
  (hv:degreeOf 1 P=2)(hu:jdeg P≤4):
  Γ.card≤100000*weight P+826400000000000:=by
 obtain⟨Q,⟨R,rfl⟩,hi,hQ⟩:=find_slope (show 0<degreeOf 1 P by omega)
 have hR:=right_ne_zero_of_mul hn
 have hm:=degree1 Q
 have hk:=degree1 R
 rw[degreeOf_mul_eq hi.ne_zero hR] at hv
 rw[show jdeg (Q*R)=jdeg Q+jdeg R from weightedTotalDegree_mul _ _ _ hi.ne_zero hR] at hu
 obtain⟨Δ,hΔ,Ω,hΩ,h₁,h₂,hΓ⟩:=split_solves hf
 rw[weight_mul hi.ne_zero hR,mul_add]
 by_cases hz:degreeOf 1 Q=2
 · have hc:Δ.card≤100000*weight Q:=by
    by_cases h:jdeg Q=4
    · exact pair42 (hg.mono hΔ).grid hi h hz (by unfold weight;omega) (by unfold weight;omega) h₁
    exact strong (hg.mono hΔ) hi h₁ (by unfold Small;clear * - hv hu hm hz h; omega) Dp (by omega) (by omega)
   have hd:=scalar (hg.mono hΩ) hR h₂ (by omega) (by omega) (show 14356≤100000 by decide)
   omega
 have hc:=near_pair (hg.mono hΔ) hi.ne_zero h₁ (by omega) (by omega)
 have hd:=near_pair (hg.mono hΩ) hR h₂ (by omega) (by omega)
 split at hc<;>split at hd<;>omega
end Tiny
end Pressure
end
section
namespace Pressure
namespace Tiny
open Sheet
variable{P Q:Panel}{H:Law}{J:Switch}
variable{r:I→K}{g F f:Decoders}{t Γ Δ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{E z d y n b e:ℕ}
theorem nh0q(ht:Transfer J f g t)(hΓ:Γ⊆t)
  (hi:Irreducible H)(hx:jetDegree H=4)(hy:degreeOf 1 H=2)
  (ha:degreeOf 2 H≤11000)(hc:Counts g Γ H):
  ∃Q:Panel,Q≠0∧Solves (raw f) Γ Q∧degreeOf 1 Q=degreeOf 1 H ∧
   jdeg Q≤jetDegree H∧degreeOf 3 Q≤ seedDegree H+10:=by
 have hm:degreeOf 2 H<p:=ha.trans_lt Dp
 obtain⟨P,b,hb,h₀,h₁,h₂,h₃⟩:=clear_exists (pack H) (pack_degree2 H)
 have hp:P≠0:=by
  intro hz
  rw[hz,map_zero] at h₀
  exact mul_ne_zero (C_ne_zero.mpr hb) (pack_ne hm hi.ne_zero) h₀.symm
 have hv:=Line.lifted_slope hb h₀ hm hi.ne_zero h₂
 have hu:=h₁.trans (pack_jdeg H)
 have hx:jdeg P+degreeOf 1 P≤10:=by omega
 have hr:=ht.toBase.revBase
 let Q:=J.rev.map2.lift 10 P
 have he:degreeOf 3 Q≤degreeOf 3 P+10:=
  ht.toBase.in_seed ht.degreeB ht.degreeF ht.degreeG hx
 refine⟨Q,hr.lift_ne hp hx,?_,(exact_slope hr hp hx).trans hv,
  (hr.base_linear.jet _ _).trans hu,
  he.trans (Nat.add_le_add_right (h₃.trans (pack_degree3 H)) _)⟩
 intro z hz
 have hh:=ht.toBase.fit_rev (ht.fit z (hΓ hz))
 apply(hr.fit_spec hh).zero hx
 apply RatFunc.algebraMap_injective L
 rw[raw,←embed_eval,map_zero,h₀,map_mul,lifted,pack_eval]
 exact mul_eq_zero_of_right _ (hc z hz)
theorem nd7Z(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hi:Irreducible H)(hx:jetDegree H=4)(hy:degreeOf 1 H=2)
  (ha:degreeOf 2 H≤11000)(he:degreeOf 3 H≤b)
  (hc:Counts g Γ H):Γ.card≤100000*(2130706433*b+4011010)+826400000000000:=by
 obtain⟨f,ho⟩:=output_exists h
 obtain⟨Q,hq,hf,hv,hu,hd⟩:=nh0q (bank_transfer h ho) hΓ hi hx hy ha hc
 have hg:=(field_data ho h).mono hΓ
 have hw:=pair_count hg hq hf (hv.trans hy) (hu.trans hx.le)
 unfold seedDegree Soft.Twist.p at hd
 unfold weight at hw
 clear * - hy ha he hv hd hw; omega
theorem nEA9(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hi:Irreducible H)(hx:jetDegree H=4)(hy:degreeOf 1 H=2)
  (ha:degreeOf 2 H≤11000)(he:degreeOf 3 H≤9)
  (hc:Counts g Γ H):Γ.card≤68000000000000000:=by
 have hz:=nd7Z h hΓ hi hx hy ha he hc
 omega
end Tiny
end Pressure
end
end Quartz72
end
end
section
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
noncomputable section
namespace Koala29.Contact.MissCount
open Finset Module
open scoped Classical
def support(B W S v:ℕ):Set (Fin 4 →₀ ℕ):=
 { e | e 0+e 1≤B∧e 3<S∧e 2<v∧W+e 1≤e 0+2*e 2 }
def space(K:Type*)[Field K](B W S v:ℕ):Submodule K (MvPolynomial (Fin 4) K):=
 MvPolynomial.restrictSupport K (support B W S v)
def fac(x:ℕ):=(1+x/2)*(1+x-x/2)
def total(B W S v:ℕ):=S * ∑j∈range v,fac (B-W+2*j)
variable{B W S v:ℕ}
instance finite_space (K:Type*) [Field K] (B W S v:ℕ):
  Module.Finite K (space K B W S v):=by
 let idx:support B W S v→Fin (B+1)×Fin (B+1)×Fin v×Fin S:=fun e=>
  ⟨⟨e.val 0,by have:=e.property.1;omega⟩,
   ⟨e.val 1,by have:=e.property.1;omega⟩,
   ⟨_,e.property.2.2.1⟩,⟨_,e.property.2.1⟩⟩
 have hi:Function.Injective idx:=by
  intro a b h
  simp only[idx,Prod.mk.injEq,Fin.mk.injEq] at h
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2
 letI:=Fintype.ofInjective idx hi
 exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport K (support B W S v))
private abbrev Slice(x:ℕ):=Σ u:Fin (x/2+1),Fin (x+1-2*u.val)
private abbrev Layout(B W S v:ℕ):=
 Fin S×Σ j:Fin v,Slice (B-W+2*j.val)
private def encode(hle:W≤B)(hv:2*(v-1)≤W):
  support B W S v ≃ Layout B W S v where
 toFun e:=by
  have h₀:=e.property.1
  have h₃:=e.property.2.1
  have h₂:=e.property.2.2.1
  have h₁:=e.property.2.2.2
  exact⟨⟨_,h₃⟩,⟨_,h₂⟩,⟨e.val 1,by dsimp;clear * - hle h₀ h₁; omega⟩,
   ⟨e.val 0-(W+e.val 1-2*e.val 2),by dsimp;clear * - hle h₀ h₁; omega⟩⟩
 invFun p:=by
  let s:=p.1.val
  let j:=p.2.1.val
  let u:=p.2.2.1.val
  let r:=p.2.2.2.val
  refine⟨Finsupp.equivFunOnFinite.symm ![r+(W+u-2*j),u,j,s],?_⟩
  change r+(W+u-2*j)+u≤B∧s<S∧j<v∧W+u≤r+(W+u-2*j)+2*j
  have hr:r<B-W+2*j+1-2*u:=p.2.2.2.isLt
  have hj:j<v:=p.2.1.isLt
  exact⟨by omega,p.1.isLt,hj,by clear * -; omega⟩
 left_inv e:=by
  apply Subtype.ext
  ext i
  fin_cases i
  · change e.val 0-(W+e.val 1-2*e.val 2)+(W+e.val 1-2*e.val 2)=e.val 0
    have:=e.property.2.2.2
    clear * - this; omega
  all_goals rfl
 right_inv p:=by
  rcases p with ⟨⟨s,hs⟩,⟨j,hj⟩,⟨u,hu⟩,⟨r,hr⟩⟩
  apply Prod.ext
  · rfl
  apply Sigma.ext
  · rfl
  apply heq_of_eq
  apply Sigma.ext
  · rfl
  apply heq_of_eq
  apply Fin.ext
  exact Nat.add_sub_cancel _ _
private theorem card_slice(x:ℕ):Fintype.card (Slice x)=fac x:=by
 simp only[Slice,Fintype.card_sigma,Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun i=>x+1-2*i)]
 let m:=x/2+1
 have haux:(∑i∈range m,(x+1-2*i))+(∑i∈range m,i)*2=m*(x+1):=by
  rw[Finset.sum_mul,←sum_add_distrib]
  calc
   _= ∑_i∈range m,(x+1):=by
    apply sum_congr rfl
    intro i hi
    have:i<x/2+1:=mem_range.mp hi
    omega
   _=_:=by rw[sum_const,card_range,smul_eq_mul]
 rw[sum_range_id_mul_two,show m-1=x/2 by unfold m;omega] at haux
 rw[fac,add_comm 1 (x/2),add_comm 1 x,Nat.mul_sub]
 exact Nat.eq_sub_of_add_eq haux
theorem dim_space(K:Type*)[Field K]{B W S v:ℕ}(hle:W≤B)(hv:2*(v-1)≤W):
  finrank K (space K B W S v)=total B W S v:=by
 letI:=Fintype.ofEquiv _ (encode (S:=S) hle hv).symm
 rw[space,finrank_eq_card_basis (MvPolynomial.basisRestrictSupport K _),
  Fintype.card_congr (encode hle hv)]
 rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma,total]
 simp only[card_slice]
 rw[Fin.sum_univ_eq_sum_range (fun j=>fac (B-W+2*j))]
end Koala29.Contact.MissCount
end
namespace Quartz72.Pressure.Tiny
open MvPolynomial
theorem entire_cost{P:Panel}{R:Frame}{y m:ℕ}
  (hv:degreeOf 1 P≤y)(hh:xVar^m∣R.shift P)
  {e:Exp}(he:e∈(R.move P).support):
  m+e 1≤e 0+2*e 2+y:=by
 rw[R.shift_scale] at hh
 exact(shift_lower (R.move_jdeg P) ((R.move_slope P).trans hv) hh he).2
theorem entire_support{P:Panel}{R:Frame}{B w S W m v:ℕ}
  (hp:P∈strip B w S)(hh:xVar^m∣R.shift P)(hm:W+w≤ m)
  {e:Exp}(he:e∈(R.move P).support)(hv:e 2<v):
  e 0+e 1≤B∧e 3<S+B∧e 2<v∧W+e 1≤e 0+2*e 2:=by
 obtain⟨hb,_,hs⟩:=mem_strip.mp (R.move_strip hp) e he
 have hw:degreeOf 1 P≤w:=degreeOf_le_iff.mpr fun d hd=>(mem_strip.mp hp d hd).2.1
 have hc:=entire_cost hw hh he
 exact⟨hb,hs,hv,by clear * - hm hc; omega⟩
end Quartz72.Pressure.Tiny
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open K1_14 (L)
open MvPolynomial
namespace Pressure.Tiny.Miss
theorem move_contact{R:Frame}{P Q:Panel}{v:ℕ}{F:Polynomial L}{z:L}
  (hz:sample F z P=0)(hd:∃T:Panel,xVar^v∣R.move Q-R.move P*T):
  (Polynomial.X-Polynomial.C R.α)^v∣sample F z Q:=by
 obtain⟨T,hT⟩:=hd
 have h:=map_dvd (sample (Germ.delta R F z) z) hT
 have hx:sample (Germ.delta R F z) z xVar=Polynomial.X:=insert_X ..
 rw[map_sub,map_mul,Germ.moved,Germ.moved,hz,map_zero,zero_mul,sub_zero,
  map_pow,hx] at h
 exact Sheet.remove_taylor h
theorem move_prime{R:Frame}{P:Panel}(hi:Irreducible P)
  (hs:0<degreeOf 1 P):¬ xVar∣R.move P:=by
 intro hx
 obtain⟨e,he,hz⟩:=base_nonempty R hi hs
 have h:=divide_iff.mp (show xVar^1∣R.move P by rwa[pow_one]) e he
 omega
open Finset
open scoped Classical
private theorem ni3h{ι:Type} [Fintype ι](Q:ι→ Prop)[DecidablePred Q]
  (hn:Fintype.card ι=262144)(hc:178286≤(univ.filter Q).card):
  10571022≤ ∑i,if Q i then 56 else 7:=by
 have h:(∑i,if Q i then 56 else 7) =
   (∑i,if Q i then 49 else 0) + ∑_:ι,7:=by
  rw[←sum_add_distrib]
  exact sum_congr rfl fun i _=>by by_cases hh:Q i<;>simp[hh]
 rw[h, ←sum_filter,sum_const,sum_const,card_univ,hn,smul_eq_mul,smul_eq_mul]
 exact Nat.add_le_add_right (Nat.mul_le_mul_right 49 hc) (262144*7)
theorem ni3g{A:I→Frame}{f:Polynomial L}{z:L}
  (hs:target≤ score A f z):
  10571022≤ ∑i,if (A i).hit f z then 56 else 7:=
 ni3h (fun i=>(A i).hit f z) IRSProfile.card_index
  ((show 178286≤target by decide).trans hs)
end Pressure.Tiny.Miss
end Quartz72
noncomputable section
namespace Quartz72
section
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open K1_14 (L)
open MvPolynomial Finset
open Module (finrank)
open scoped Pointwise Classical
open Koala29.Contact.MissCount (space total dim_space)
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
namespace Pressure.Tiny.Miss
variable{P Q:Panel}{D q B W S E v:ℕ}
def modMap(P:Panel)(v:ℕ):
  Panel →ₗ[L] (Panel ⧸ Ideal.span {P,xVar^v}):=
 (Ideal.Quotient.mkₐ L (Ideal.span {P,xVar^v})).toLinearMap
theorem mod_zero(h:modMap P v Q=0):
  ∃T:Panel,xVar^v∣Q-P*T:=by
 change Ideal.Quotient.mk (Ideal.span {P,xVar^v}) Q=0 at h
 obtain⟨a,b,hab⟩:=Ideal.mem_span_pair.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
 refine⟨a,b,?_⟩
 rw[←hab]
 ring
theorem mod_zero_of(T:Panel)(h:xVar^v∣Q-P*T):
  modMap P v Q=0:=by
 change Ideal.Quotient.mk (Ideal.span {P,xVar^v}) Q=0
 obtain⟨b,hb⟩:=h
 apply Ideal.Quotient.eq_zero_iff_mem.mpr
 apply Ideal.mem_span_pair.mpr
 exact⟨T,b,by rw[mul_comm b,←hb];ring⟩
def keep(v:ℕ)(Q:Panel):Panel:=
 ∑e∈Q.support with e 2<v,monomial e (Q.coeff e)
theorem coeff_keep(v:ℕ)(Q:Panel)(e:Exp):
  (keep v Q).coeff e=if e 2<v then Q.coeff e else 0:=by
 rw[keep,MvPolynomial.coeff_sum]
 simp only[coeff_monomial,Finset.sum_ite_eq',Finset.mem_filter]
 by_cases he:e∈Q.support
 · simp only[he,true_and]
 · rw[MvPolynomial.mem_support_iff,not_not] at he
   simp[he]
theorem keep_index{e:Exp}(h:e∈(keep v Q).support):
  e∈Q.support∧e 2<v:=by
 rw[MvPolynomial.mem_support_iff,coeff_keep] at h
 split at h
 · exact⟨MvPolynomial.mem_support_iff.mpr h,by assumption⟩
 · contradiction
def keepMap(v:ℕ):Panel →ₗ[L] Panel where
 toFun:=keep v
 map_add' a b:=by
  ext e
  simp only[coeff_keep,MvPolynomial.coeff_add]
  split<;>simp
 map_smul' a b:=by
  ext e
  simp only[coeff_keep,coeff_smul,RingHom.id_apply]
  split<;>simp
theorem keep_congr(v:ℕ)(Q:Panel):xVar^v∣Q-keep v Q:=by
 apply divide_iff.mpr
 intro e he
 by_contra! h
 apply MvPolynomial.mem_support_iff.mp he
 rw[MvPolynomial.coeff_sub,coeff_keep,if_pos h,sub_self]
theorem trunc_mem_of_forall(h:∀e∈Q.support,e 2<v →
  e 0+e 1≤B∧e 3<S∧e 2<v∧W+e 1≤e 0+2*e 2):
  modMap P v Q∈(space L B W S v).map (modMap P v):=by
 refine⟨keep v Q,?_,?_⟩
 · apply(mem_restrictSupport_iff L).mpr
   exact fun {e} he=>h e (keep_index he).1 (keep_index he).2
 · apply Eq.symm
   rw[←sub_eq_zero,←map_sub]
   exact mod_zero_of 0 (by simpa using keep_congr v Q)
theorem trunc_mem(hu:jdeg Q≤B)(hz:degreeOf 3 Q<S)
  (hc:∀e∈Q.support,W+e 1≤e 0+2*e 2):
  modMap P v Q∈(space L B W S v).map (modMap P v):=by
 apply trunc_mem_of_forall
 exact fun e he hv=>⟨(jdeg_index he).trans hu,
  lt_of_le_of_lt (degreeOf_le_iff.mp le_rfl e he) hz,hv,hc e he⟩
theorem product_keep_mem(hu:jdeg P≤D)(hz:degreeOf 3 P≤E)
  (hc:∀e∈P.support,q+e 1≤e 0+2*e 2+2)
  (hB:D+2+W≤B)
  (hy:Q∈space L (B-D) (W+2-q) (S-E) v):
  keep v (P*Q)∈space L B W S v:=by
 apply(mem_restrictSupport_iff L).mpr
 intro e he
 obtain⟨he',ht⟩:=keep_index he
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (support_mul _ _ he')
 have ha₁:=(jdeg_index ha).trans hu
 have ha₂:=degreeOf_le_iff.mp hz a ha
 have ha₃:=hc a ha
 obtain⟨hb₁,hb₂,hb₃,hb₄⟩:=(mem_restrictSupport_iff L).mp hy hb
 refine⟨?_,?_,ht,?_⟩<;>simp only[Finsupp.add_apply]<;>omega
theorem keep_mul_inj(hp:¬xVar∣P)
  {Q R:Panel}(hQ:Q∈space L B W S v)(hR:R∈space L B W S v)
  (h:keep v (P*Q)=keep v (P*R)):Q=R:=by
 have hd:xVar^v∣P*(Q-R):=by
  have ha:=keep_congr v (P*Q)
  rw[h] at ha
  have hb:=dvd_sub ha (keep_congr v (P*R))
  rwa[sub_sub_sub_cancel_right,←mul_sub] at hb
 have hqr:xVar^v∣Q-R:=(prime_X (i:=(2:Fin 4))).pow_dvd_of_dvd_mul_left v hp hd
 have hmem:=(space L B W S v).sub_mem hQ hR
 apply sub_eq_zero.mp
 by_contra hn
 obtain⟨e,he⟩:=MvPolynomial.support_nonempty.mpr hn
 have hl:=((mem_restrictSupport_iff L).mp hmem he).2.2.1
 exact hl.not_ge (divide_iff.mp hqr e he)
theorem mod_rank(hu:jdeg P≤D)(hz:degreeOf 3 P≤E)(hp:¬xVar∣P)
  (hc:∀e∈P.support,q+e 1≤e 0+2*e 2+2)
  (hq:q≤7)(hB:D+2+W≤B)(hw:2*(v-1)+5≤W):
  finrank L ((space L B W S v).map (modMap P v)) +
   total (B-D) (W+2-q) (S-E) v≤total B W S v:=by
 let A:=space L B W S v
 let shortSpace:=space L (B-D) (W+2-q) (S-E) v
 let f:=(modMap P v).domRestrict A
 let g:shortSpace →ₗ[L] A:=
  ((keepMap v).comp ((LinearMap.mulLeft L P).comp shortSpace.subtype)).codRestrict A
   (fun z=>product_keep_mem hu hz hc hB z.property)
 have hker (z:shortSpace):g z∈LinearMap.ker f:=by
  change modMap P v (keep v (P*z.val))=0
  apply mod_zero_of z.val
  simpa using (dvd_neg.mpr (keep_congr v (P*z.val)))
 let u:=g.codRestrict (LinearMap.ker f) hker
 have hinj:Function.Injective u:=by
  intro z t h
  exact Subtype.ext (keep_mul_inj hp z.property t.property (congrArg (fun x=>x.val.val) h))
 have hs:finrank L shortSpace≤finrank L (LinearMap.ker f):=LinearMap.finrank_le_finrank_of_injective hinj
 have hh:=f.finrank_range_add_finrank_ker
 dsimp only[f,A] at hh
 rw[LinearMap.range_domRestrict,dim_space L (by omega) (by clear * - hw; omega)] at hh
 dsimp only[shortSpace] at hs
 rw[dim_space L (by omega) (by clear * - hq hw; omega)] at hs
 exact(Nat.add_le_add_left hs _).trans_eq hh
end Pressure.Tiny.Miss
end
section
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
open Koala29.Contact.MissCount (space total)
set_option maxHeartbeats 26000000
set_option maxRecDepth 36000
namespace Pressure.Tiny.Miss
section
theorem escape_extra{B w S h:ℕ}{P:Panel}{M N ExtraCodomain:Type}
  [AddCommGroup M][Module L M][Module.Finite L M]
  [AddCommGroup N][Module L N][Module.Finite L N]
  [AddCommGroup ExtraCodomain][Module L ExtraCodomain][Module.Finite L ExtraCodomain]
  (T:(box B w S h)×M →ₗ[L] N)(U:T.ker →ₗ[L] ExtraCodomain)(hn:P≠0)
  (htest:∀f:M,T (0,f)=0→f=0)
  (hc:(S-degreeOf 3 P)*layers (B-jdeg P) (w-degreeOf 1 P) (h-ht P) +
   finrank L N+finrank L ExtraCodomain<S*layers B w h+finrank L M):
  ∃x:T.ker,U x=0∧ ¬P∣x.val.1.val:=by
 obtain⟨V,hV⟩:=LinearMap.exists_extend U
 have htest' (f:M) (hf:(T.prod V) (0,f)=0):f=0:=
  htest f (congrArg Prod.fst hf)
 obtain⟨Q,f,he,hh⟩:=escape (B:=B) (w:=w) (S:=S) (h:=h) (M:=M)
  (N:=N×ExtraCodomain) (T.prod V) hn htest' (by rw[finrank_prod, ←add_assoc];exact hc)
 have hz:T (Q,f)=0:=congrArg Prod.fst he
 refine⟨⟨(Q,f),hz⟩,?_,hh⟩
 rw[←hV]
 exact congrArg Prod.snd he
def board:Board:=⟨5,2,80,16,fun _=>56⟩
theorem board_regular:board.regular:=⟨by decide,by decide⟩
variable{P Q:Panel}{A:I→Frame}{q:I→ℕ}{S h E:ℕ}
 {f:K→ Polynomial L}{Γ:Finset K}
abbrev fiber(P:Panel) (S:ℕ):=
 (space L 80 40 (S+80) 7).map (modMap P 7)
abbrev Second(A:I→Frame) (P:Panel) (S:ℕ):=
 (i:I)→fiber ((A i).move P) S
instance fiberFinite (P:Panel) (S:ℕ):Module.Finite L (fiber P S):=
 Module.Finite.map _ _
instance secondFinite (A:I→Frame) (P:Panel) (S:ℕ):Module.Finite L (Second A P S):=by
 unfold Second
 infer_instance
abbrev firstGate(hu:jdeg P=5) (hv:degreeOf 1 P=2) (A:I→Frame)
  (q:I→ℕ)(S h:ℕ):=
 Board.gridMap (P:=P) board_regular hu.le hv.le A q S h
theorem enter(hu:jdeg P=5)(hv:degreeOf 1 P=2)
  (x:(firstGate hu hv A q S h).ker)(i:I):
  modMap ((A i).move P) 7 ((A i).move (board.adjust P A q S h i x.val)) ∈
   fiber ((A i).move P) S:=by
 have hz:=Board.gate_zero (hp:=board_regular) (hu:=hu.le) (hv:=hv.le)
  (x:=x.val) (A:=A) (q:=q) (S:=S) (h:=h) (P:=P) x.property i
 rw[Board.gate_value,trim_zero] at hz
 have hr:board.adjust P A q S h i x.val∈strip board.B board.w S:=
  Submodule.sub_mem _ (box_strip x.val.1.property)
   ((A i).multiplier_flex_room hu.le hv.le board_regular.1 board_regular.2 (x.val.2 i))
 exact trunc_mem_of_forall fun _ he hv'=>entire_support hr hz (by change 40+16≤56;decide) he hv'
def second(hu:jdeg P=5)(hv:degreeOf 1 P=2)(A:I→Frame)
  (q:I→ℕ)(S h:ℕ):
  (firstGate hu hv A q S h).ker →ₗ[L] Second A P S:=
 LinearMap.pi fun i=>
  (((modMap ((A i).move P) 7).comp
    ((A i).move.toLinearMap.comp (board.adjust P A q S h i))).domRestrict
    (firstGate hu hv A q S h).ker).codRestrict (fiber ((A i).move P) S) (fun x=>enter hu hv x i)
theorem trained_rank{p:Board}(hu:jdeg P=p.d)(hv:degreeOf 1 P=p.y)
  (Zdim:ℕ)
  (hc:(S-degreeOf 3 P)*layers (p.B-p.d) (p.w-p.y) (h-ht P)+(S+p.B)*p.fullFee +
   Zdim<S*layers p.B p.w h+(S-degreeOf 3 P-p.B)*p.subFee q):
  (S-degreeOf 3 P)*layers (p.B-jdeg P) (p.w-degreeOf 1 P) (h-ht P) +
   finrank L (p.Report S)+Zdim<S*layers p.B p.w h+finrank L (p.Extra P q S):=by
 rw[hu,hv,p.extra_rank]
 exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (p.report_rank S) _) _) hc
theorem trained_find(hn:P≠0)(hu:jdeg P=5)(hv:degreeOf 1 P=2)
  (hh:Exact A P q)
  (hc:(S-degreeOf 3 P)*layers 75 14 (h-ht P)+(S+80)*board.fullFee +
   finrank L (Second A P S) <
    S*layers 80 16 h+(S-degreeOf 3 P-80)*board.subFee q):
  ∃x:(firstGate hu hv A q S h).ker,second hu hv A q S h x=0∧ ¬P∣x.val.1.val:=by
 apply escape_extra (P:=P) (B:=board.B) (w:=board.w) (S:=S) (h:=h)
  (M:=board.Extra P q S) (N:=board.Report S) (ExtraCodomain:=Second A P S)
  (firstGate hu hv A q S h) (second hu hv A q S h) hn
 · exact Board.gate_test hh (hp:=board_regular) (P:=P) (hu:=hu.le) (hv:=hv.le)
 · exact trained_rank (p:=board) (P:=P) (q:=q) (S:=S) (h:=h) hu hv
    (finrank L (Second A P S)) hc
theorem second_val(hu:jdeg P=5)(hv:degreeOf 1 P=2)
  (x:(firstGate hu hv A q S h).ker)(i:I):
  (second hu hv A q S h x i).val =
   modMap ((A i).move P) 7 ((A i).move (board.adjust P A q S h i x.val)):=rfl
theorem trained(hn:P≠0)(hu:jdeg P=5)(hv:degreeOf 1 P=2)
  (hh:Exact A P q)
  (hc:(S-degreeOf 3 P)*layers 75 14 (h-ht P)+(S+80)*board.fullFee +
   finrank L (Second A P S) <
    S*layers 80 16 h+(S-degreeOf 3 P-80)*board.subFee q):
  ∃Q∈box 80 16 S h, ¬P∣Q ∧
   ∀i, ∃M:Panel,xVar^56∣(A i).shift (Q-P*M) ∧
    ∃T:Panel,xVar^7∣(A i).move (Q-P*M)-(A i).move P*T:=by
 obtain⟨x,hx,hnd⟩:=trained_find (S:=S) (h:=h) hn hu hv hh hc
 refine⟨x.val.1.val,x.val.1.property,hnd,fun i=> ?_⟩
 have hz:=Board.gate_zero (hp:=board_regular) (hu:=hu.le) (hv:=hv.le)
  (x:=x.val) (A:=A) (q:=q) (S:=S) (h:=h) (P:=P) x.property i
 rw[Board.gate_value,trim_zero] at hz
 refine⟨(A i).multiplier_flex P 5 2 80 16 S 56 (q i) (x.val.2 i),hz,?_⟩
 have hy:=second_val (q:=q) (h:=h) (S:=S) hu hv x i
 rw[hx] at hy
 exact mod_zero hy.symm
end
section
variable{P Q:Panel}{A:I→Frame}{q:I→ℕ}{S h E:ℕ}
 {f:K→ Polynomial L}{Γ:Finset K}
/-- Per-frame price, including both the exact hit constraints and seven
additional coefficients at a nonhit after reducing modulo the moved equation. -/
theorem nfm3{j e R:ℕ}(hj:j≤7)(he:e≤E)(hE:2000000≤E)
  (hr:R+total 75 (42-j) (480*E+80-E) 7≤total 80 40 (480*E+80) 7):
  (480*E+80)*area 80 16 56+R ≤
   (1590616+241769*j)*E+(480*E-e-80)*area 75 14 (56-j):=by
 have h1:area 80 16 56=21012:=by decide+kernel
 have h2:total 80 40 (480*E+80) 7=(480*E+80)*4060:=by
  unfold total
  rfl
 rw[h1]
 rw[h2] at hr
 interval_cases j
 · have ha:area 75 14 (56-0)=19075:=by decide+kernel
   have hb:total 75 (42-0) (480*E+80-E) 7=(480*E+80-E)*2968:=by
    unfold total
    rfl
   rw[ha]
   rw[hb] at hr
   clear * - he hE hr; omega
 · have ha:area 75 14 (56-1)=18340:=by decide+kernel
   have hb:total 75 (42-1) (480*E+80-E) 7=(480*E+80-E)*3115:=by
    unfold total
    rfl
   rw[ha]
   rw[hb] at hr
   clear * - he hE hr; omega
 · have ha:area 75 14 (56-2)=17620:=by decide+kernel
   have hb:total 75 (42-2) (480*E+80-E) 7=(480*E+80-E)*3262:=by
    unfold total
    rfl
   rw[ha]
   rw[hb] at hr
   clear * - he hE hr; omega
 · have ha:area 75 14 (56-3)=16915:=by decide+kernel
   have hb:total 75 (42-3) (480*E+80-E) 7=(480*E+80-E)*3416:=by
    unfold total
    rfl
   rw[ha]
   rw[hb] at hr
   clear * - he hE hr; omega
 · have ha:area 75 14 (56-4)=16225:=by decide+kernel
   have hb:total 75 (42-4) (480*E+80-E) 7=(480*E+80-E)*3570:=by
    unfold total
    rfl
   rw[ha]
   rw[hb] at hr
   clear * - he hE hr; omega
 · have ha:area 75 14 (56-5)=15550:=by decide+kernel
   have hb:total 75 (42-5) (480*E+80-E) 7=(480*E+80-E)*3731:=by
    unfold total
    rfl
   rw[ha]
   rw[hb] at hr
   clear * - he hE hr; omega
 · have ha:area 75 14 (56-6)=14890:=by decide+kernel
   have hb:total 75 (42-6) (480*E+80-E) 7=(480*E+80-E)*3892:=by
    unfold total
    rfl
   rw[ha]
   rw[hb] at hr
   clear * - he hE hr; omega
 · have ha:area 75 14 (56-7)=14245:=by decide+kernel
   have hb:total 75 (42-7) (480*E+80-E) 7=(480*E+80-E)*4060:=by
    unfold total
    rfl
   rw[ha]
   rw[hb] at hr
   clear * - he hE hr; omega
theorem nC5A{x:ℕ}(hx:x≤524288):
  480*layers 75 14 (10571022-(5*d₀+x)) +
   (262144*1590616+241769*(3*262144+2*x))<480*layers 80 16 10571022:=by
 have h:483538*x+480*layers 75 14 (10571022-(5*d₀+x)) +
   (262144*1590616+241769*(3*262144))≤480*layers 80 16 10571022-1:=by
  apply line_lift 75 14 10571022 (5*d₀) (Nat.zero_le _) hx
  · decide+kernel
  · decide+kernel
 omega
theorem contact_sum{a:ℕ}(hu:jdeg P=5)(ha:a+2≤5)(hq:∀i,q i≤7)
  (hk: ∑i,cost a 2 (q i)≤ht P-d₀*(a+2)):
  ∃x≤524288,5*d₀+x≤ht P∧ ∑i,q i≤3*262144+2*x:=by
 have hx:=height_ge P
 rw[hu] at hx
 have hi:Fintype.card I=sites:=by rw[IRSProfile.card_index]
 have hq': ∑i,q i≤ ∑i,(a+2*cost a 2 (q i)):=
  sum_le_sum fun i _=>by unfold cost;clear * -; omega
 rw[sum_add_distrib,sum_const_push hi,←mul_sum] at hq'
 have hq7: ∑i,q i≤ ∑_:I,7:=sum_le_sum fun i _=>hq i
 rw[sum_const_push hi] at hq7
 unfold sites d₀ at *
 exact⟨min (ht P-5*131071) 524288,by omega,by omega,by clear * - ha hk hx hq' hq7; omega⟩
theorem second_sum(hi:Irreducible P)(hu:jdeg P=5)(hv:degreeOf 1 P=2)
  (he:degreeOf 3 P+5≤E)(hE:2000000≤E)
  (hh:Exact A P q)(hq:∀i,q i≤7):
  (480*E+80)*board.fullFee+finrank L (Second A P (480*E)) ≤
   (262144*1590616+241769*(∑i,q i))*E+(480*E-degreeOf 3 P-80)*board.subFee q:=by
 have hlocal (i:I):
   (480*E+80)*area 80 16 56+finrank L (fiber ((A i).move P) (480*E)) ≤
    (1590616+241769*q i)*E+(480*E-degreeOf 3 P-80)*area 75 14 (56-q i):=by
  apply nfm3 (hq i) (by omega) hE
  have hu':=((A i).move_jdeg P).trans hu.le
  have hz:degreeOf 3 ((A i).move P)≤E:=
   ((A i).move_seed P).trans (by omega)
  exact mod_rank (S:=480*E+80) (B:=80) (W:=40) (v:=7)
   hu' hz (move_prime hi (by omega)) (fun _ hi'=>entire_cost hv.le (hh.vanish i) hi')
   (hq i) Dp Dp
 let _:∀i:I,Module.Free L (fiber ((A i).move P) (480*E)):=
  fun _=>by infer_instance
 have hr:=sum_le_sum (s:=univ) (fun i _=>hlocal i)
 have hcard:Fintype.card I=sites:=by rw[IRSProfile.card_index]
 rw[sum_add_distrib,←mul_sum,sum_add_distrib,←sum_mul,sum_add_distrib,
  sum_const_push hcard 1590616,←mul_sum,←mul_sum] at hr
 unfold Second
 rw[finrank_pi_fintype]
 exact hr
theorem ready(hg:GridData A f Γ)(hi:Irreducible P)(hu:jdeg P=5)
  (hv:degreeOf 1 P=2)(he:degreeOf 3 P+5≤E)(hE:2000000≤E)
  (hz:Solves f Γ P)(hs:10*E+30<Γ.card):
  ∃Q∈box 80 16 (480*E) 10571022, ¬P∣Q ∧
   ∀i, ∃M:Panel,xVar^56∣(A i).shift (Q-P*M) ∧
    ∃T:Panel,xVar^7∣(A i).move (Q-P*M)-(A i).move P*T:=by
 obtain⟨q,hq,hh⟩:=exact_profile A hi hu.le (by omega)
 rw[hv] at hq
 obtain⟨a,ha,hk⟩:=total_cost hg hh hi.ne_zero hv (Nat.le_of_add_right_le he) hs
 rw[hu] at ha
 obtain⟨x,hx,hd,hc⟩:=contact_sum hu ha hq hk
 have hcost:=second_sum hi hu hv he hE hh hq
 have htrade:480*layers 75 14 (10571022-ht P)+(262144*1590616+241769*∑i,q i) <
   480*layers 80 16 10571022:=
  lt_of_le_of_lt (Nat.add_le_add
   (Nat.mul_le_mul_left 480 (layers_mono (Nat.sub_le_sub_left hd 10571022)))
   (Nat.add_le_add_left (Nat.mul_le_mul_left 241769 hc) _)) (nC5A hx)
 have hs':=Nat.mul_lt_mul_of_pos_right htrade (show 0<E by omega)
 rw[add_mul,mul_right_comm 480,mul_right_comm 480 (layers 80 16 10571022)] at hs'
 have hmain:=Nat.mul_le_mul_right (layers 75 14 (10571022-ht P))
  (Nat.sub_le (480*E) (degreeOf 3 P))
 exact trained hi.ne_zero hu hv hh (by clear * - hcost hs' hmain; omega)
end
end Pressure.Tiny.Miss
end
section
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
namespace Pressure.Tiny
variable{P:Panel}{A:I→Frame}{E:ℕ}{f:K→ Polynomial L}{Γ:Finset K}
theorem pair52(hg:GridData A f Γ)(hi:Irreducible P)(hu:jdeg P=5)
  (hv:degreeOf 1 P=2)(he:degreeOf 3 P+5≤E)(hE:2000000≤E)
  (hz:Solves f Γ P):Γ.card≤1800000*E:=by
 by_cases hs:Γ.card≤10*E+30
 · clear * - he hs; omega
 obtain⟨Q,hQ,hnd,ht⟩:=Miss.ready hg hi hu hv he hE hz (not_le.mp hs)
 have hne:Q≠0:=fun hzero=>hnd (hzero ▸ dvd_zero _)
 obtain⟨h₀,h₁,hz',hH⟩:=box_caps hQ hne
 have hv':degreeOf 1 Q≤16:=h₁
 have hu':jdeg Q≤80:=h₀
 have heQ:degreeOf 3 Q≤480*E:=hz'.le
 have heP:degreeOf 3 P≤E:=by omega
 have hsol:Solves f Γ (Syl.mat P Q 16 2).det:=by
  intro z hz₀
  refine Syl.det_zero _ Dp hv.le hv' (hz z hz₀) ?_
  by_contra hn
  have hf:=degree_floor hg.injective (hg.degree z hz₀) hn
   (fun i=>if (A i).hit (f z) (label z) then 56 else 7) (by
    intro i
    obtain⟨M,hM,hT⟩:=ht i
    split
    · rename_i hit
      have hd:=(A i).contact_at hit hM
      rw[map_sub,map_mul,hz z hz₀,zero_mul,sub_zero] at hd
      exact hd
    · have hd:=Miss.move_contact (hz z hz₀) hT
      rw[map_sub,map_mul,hz z hz₀,zero_mul,sub_zero] at hd
      exact hd)
  exact hH.not_ge ((Miss.ni3g (hg.hits z hz₀)).trans hf)
 have hb:=hg.values (Subset.refl _) (Syl.det_ne hi hv Dp hv' hnd)
  (Syl.degree_V ..) (Syl.degree_U hu hu' Dp) (Syl.degree_Z heP heQ)
  Dp Dp hsol
 clear * - hE hs hb; omega
end Pressure.Tiny
end
end Quartz72
end
section
set_option maxHeartbeats 3200000
/- IrisLineReady -/
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz72 Finset MvPolynomial
open scoped Classical
variable{H F J:Law}{i:Fin 4}{a b:XField}{n:ℕ}
variable{T:Type} [Field T]{ρ:Law →+* T}{c d:T}
theorem nl1V(hx:jetDegree H=5)(hy:degreeOf 1 H=2)
  (ht:jetDegree F≤9)(hu:degreeOf 1 F=9):¬ H∣F:=by
 have hn:F≠0:=by rintro rfl;simp at hu
 rintro ⟨Q,rfl⟩
 have hh:=left_ne_zero_of_mul hn
 have hq:=right_ne_zero_of_mul hn
 have he:jetDegree (H*Q)=jetDegree H+jetDegree Q:=
  weightedTotalDegree_mul _ H Q hh hq
 rw[degreeOf_mul_eq hh hq] at hu
 have hs:=slope_le_jet Q
 omega
/-- Multiplying the quadratic by the slope variable gives the cubic used by
the existing line test. Divisibility is excluded using the original law. -/
theorem ng3b(hi:H≠0)(hx:jetDegree H=5)(hy:degreeOf 1 H=2)
  (hh:degreeOf 2 H≤11000):
  ∃R:Law, ¬H∣R∧degreeOf 1 R≤20∧degreeOf 2 R≤1000000 ∧
   ∀{T:Type} [Field T] (ρ:Law →+* T),OnLine H ρ→ρ R=0:=by
 let G:Law:=H*MvPolynomial.X 1
 have hg:G≠0:=mul_ne_zero hi (X_ne_zero _)
 have h₁:degreeOf 1 G=3:=by
  rw[show G=H*MvPolynomial.X 1 by rfl,degreeOf_mul_eq hi (X_ne_zero _),
   degreeOf_X_self,hy]
 have h₂:degreeOf 2 G≤11000:=by
  rw[show G=H*MvPolynomial.X 1 by rfl,degreeOf_mul_eq hi (X_ne_zero _),
   degreeOf_X_of_ne Dp,add_zero]
  exact hh
 obtain⟨a,b,hab,ha,hb⟩:=two_sites hg h₁
 have hc:=det_cap (block_cap h₂ a b)
 rw[show Fintype.card Pair=9 by simp[Pair]] at hc
 have hd:=block_degree h₂ ha hb hab
 refine⟨_,nl1V hx hy hc.jet hd,hd.trans_le Dp,hc.tag.trans Dp,?_⟩
 intro T _ ρ h
 apply vanish h₁ a b
 obtain⟨c,d,he,hc'⟩:=h
 refine⟨c,d,he,?_⟩
 intro u
 rw[show G=H*MvPolynomial.X 1 by rfl,map_mul,hc' u,zero_mul]
end Iris71.Line
end
end
/- QuartzTinyObstruct -/
section
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable{P Q:Panel}{A:I→Frame}{q:I→ℕ}{d y B w m u S E:ℕ}
 {f:K→ Polynomial L}{Γ:Finset K}
variable{a b l r x z h k c e n lo hi:ℕ}
namespace Line
variable{H G:Law}{J:Switch}{n:ℕ}
variable{u v c b:FieldL}
theorem nr67(hi:Irreducible H)
  (hx:jetDegree H=5)(hv:degreeOf 1 H=2)(ha:degreeOf 2 H≤11000)
  (hh:∀u,seedAt u (c*u+b) H=0):False:=by
 obtain⟨R,hR,hvR,haR,hG⟩:=Iris71.Line.ng3b hi.ne_zero hx hv ha
 obtain⟨D,hn,hd,he,hf⟩:=eliminated hi hv Dp ha hR hvR haR
 let ρ:=seedAt (symbol 0) (c*symbol 0+b)
 exact seed_ne _ hn hd (he.trans_lt Dp) (hf ρ
  (hh (symbol 0)) (hG ρ (along hh)))
theorem nr2X(hi:Irreducible H)
  (hx:jetDegree H=5)(hv:degreeOf 1 H=2)(ha:degreeOf 2 H≤11000)
  {b:XField}(hb:b≠0)(he:embed P=MvPolynomial.C b*pack H)
  (hj:J.Base)(hn:P≠0)(hk:jdeg P+degreeOf 1 P≤n):
  legal (J.map2.lift n P):=by
 intro Q hq hu hv'
 let U:=J.rev.map2.lift (jdeg Q+degreeOf 1 Q) Q
 have hd:=hj.lift_ne hn hk
 obtain⟨W,hW⟩:=hq
 have hq':Q*W≠0:=hW ▸ hd
 have hm:=hj.base_linear
 have hc:jdeg (Q*W)+degreeOf 1 (Q*W)≤n:=by
  rw[←hW]
  exact(Nat.add_le_add (hm.jet _ _) (hm.slope _ _)).trans hk
 have h₁:U∣J.F^n*(J.B^n*P):=by
  rw[←recover hj hk,hW]
  exact product hj.revBase (left_ne_zero_of_mul hq') (right_ne_zero_of_mul hq') hc
 have h₂:degreeOf 1 U=1:=
  (exact_slope hj.revBase (left_ne_zero_of_mul hq') le_rfl).trans hv'
 obtain⟨c,t,hct⟩:=line_root ((hj.revBase.base_linear.jet _ _).trans hu) h₂
 apply nr67 (c:=c) (b:=t) hi hx hv ha
 intro u
 apply raw_vanish hb he hj (n:=n)
 have hm:=map_dvd (panelAt u (c*u+t)) h₁
 rwa[hct u,zero_dvd_iff] at hm
end Line
theorem ns9S(hg:FieldData A f Γ)(hn:P≠0)(hf:Solves f Γ P)
  (hv:degreeOf 1 P=2)(hu:jdeg P≤5)(hl:Line.legal P):
  Γ.card≤1800000*weight P+826400000000000:=by
 obtain⟨Q,⟨R,rfl⟩,hi,hQ⟩:=find_slope (show 0<degreeOf 1 P by omega)
 have hR:=right_ne_zero_of_mul hn
 have hm:=degree1 Q
 have hk:=degree1 R
 rw[degreeOf_mul_eq hi.ne_zero hR] at hv
 rw[show jdeg (Q*R)=jdeg Q+jdeg R from weightedTotalDegree_mul _ _ _ hi.ne_zero hR] at hu
 obtain⟨Δ,hΔ,Ω,hΩ,h₁,h₂,hΓ⟩:=split_solves hf
 rw[weight_mul hi.ne_zero hR,mul_add]
 by_cases hz:degreeOf 1 Q=2
 · have hc:Δ.card≤1800000*weight Q:=by
    by_cases h5:jdeg Q=5
    · exact pair52 (hg.mono hΔ).grid hi h5 hz (by unfold weight;clear * - hv hz; omega) (by unfold weight;omega) h₁
    by_cases h:jdeg Q=4
    · have h4:=pair42 (E:=weight Q) (hg.mono hΔ).grid hi h hz
       (by unfold weight;omega) (by unfold weight;omega) h₁
      clear * - hΓ h4; omega
    exact strong (hg.mono hΔ) hi h₁ (by unfold Small;clear * - hv hu hm hz h5 h; omega) Dp (by omega) (by omega)
   have hd:=scalar (hg.mono hΩ) hR h₂ (by omega) (by omega) (show 14356≤1800000 by decide)
   clear * - hΓ hc hd; omega
 have hl₁:¬(jdeg Q≤1∧degreeOf 1 Q=1):=fun he=>hl Q (dvd_mul_right ..) he.1 he.2
 have hl₂:¬(jdeg R≤1∧degreeOf 1 R=1):=fun he=>hl R (dvd_mul_left ..) he.1 he.2
 have hc:=near_pair (hg.mono hΔ) hi.ne_zero h₁ (by omega) (by clear * - hv hu hQ hz hl₁ hl₂; omega)
 have hd:=near_pair (hg.mono hΩ) hR h₂ (by omega) (by clear * - hv hu hQ hm hl₁ hl₂; omega)
 split at hc<;>split at hd<;>omega
end Tiny
end Pressure
end Quartz72
end
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
open Sheet
variable{P Q:Panel}{H:Law}{J:Switch}
variable{r:I→K}{g F f:Decoders}{t Γ Δ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{E z d y n b e:ℕ}
theorem nh0r(ht:Transfer J f g t)(hΓ:Γ⊆t)
  (hi:Irreducible H)(hx:jetDegree H=5)(hy:degreeOf 1 H=2)
  (ha:degreeOf 2 H≤11000)(hc:Counts g Γ H):
  ∃Q:Panel,Q≠0∧Solves (raw f) Γ Q∧degreeOf 1 Q=degreeOf 1 H ∧
   jdeg Q≤jetDegree H∧degreeOf 3 Q≤ seedDegree H+10∧Line.legal Q:=by
 have hm:degreeOf 2 H<p:=ha.trans_lt Dp
 obtain⟨P,b,hb,h₀,h₁,h₂,h₃⟩:=clear_exists (pack H) (pack_degree2 H)
 have hp:P≠0:=by
  intro hz
  rw[hz,map_zero] at h₀
  exact mul_ne_zero (C_ne_zero.mpr hb) (pack_ne hm hi.ne_zero) h₀.symm
 have hv:=Line.lifted_slope hb h₀ hm hi.ne_zero h₂
 have hu:=h₁.trans (pack_jdeg H)
 have hjet:jdeg P+degreeOf 1 P≤10:=by omega
 have hr:=ht.toBase.revBase
 let Q:=J.rev.map2.lift 10 P
 have he:degreeOf 3 Q≤degreeOf 3 P+10:=
  ht.toBase.in_seed ht.degreeB ht.degreeF ht.degreeG hjet
 refine⟨Q,hr.lift_ne hp hjet,?_,(exact_slope hr hp hjet).trans hv,
  (hr.base_linear.jet _ _).trans hu,
  he.trans (Nat.add_le_add_right (h₃.trans (pack_degree3 H)) _),
  Line.nr2X hi hx hy ha hb h₀ hr hp hjet⟩
 intro z hz
 have hh:=ht.toBase.fit_rev (ht.fit z (hΓ hz))
 apply(hr.fit_spec hh).zero hjet
 apply RatFunc.algebraMap_injective L
 rw[raw,←embed_eval,map_zero,h₀,map_mul,lifted,pack_eval]
 exact mul_eq_zero_of_right _ (hc z hz)
theorem nv38(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hi:Irreducible H)(hx:jetDegree H=5)(hy:degreeOf 1 H=2)
  (ha:degreeOf 2 H≤11000)(he:degreeOf 3 H≤b)
  (hc:Counts g Γ H):Γ.card≤1800000*(2130706433*b+4011010)+826400000000000:=by
 obtain⟨f,ho⟩:=output_exists h
 obtain⟨Q,hq,hf,hv,hu,hd,hl⟩:=nh0r (bank_transfer h ho) hΓ hi hx hy ha hc
 have hg:=(field_data ho h).mono hΓ
 have hw:=ns9S hg hq hf (hv.trans hy) (hu.trans hx.le) hl
 unfold seedDegree Soft.Twist.p at hd
 unfold weight at hw
 clear * - hy ha he hv hd hw; omega
end Tiny
end Pressure
end Quartz72
end
end
end
end
section
section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Dual (Family)
open scoped Classical
variable{P:Ideal R}{F:R}{d:ℕ}
theorem PlaneLaw.peak_z(p:PlaneLaw P F d)
  (ok:2≤planeY F∨1≤planeY F∧4≤planeX F∨11≤planeX F):
  34265/10000≤ intrinsic F:=by
 rw[p.intrinsic_eq,Dual.V]
 have ax:(0:ℚ)≤planeX F:=by positivity
 have ay:(0:ℚ)≤planeY F:=by positivity
 rcases ok with hy | ⟨hy,hx⟩ | hx
 · have y:(2:ℚ)≤planeY F:=by exact_mod_cast hy
   linarith only[ax,y]
 · have y:(1:ℚ)≤planeY F:=by exact_mod_cast hy
   have x:(4:ℚ)≤planeX F:=by exact_mod_cast hx
   linarith only[x,y]
 have x:(11:ℚ)≤planeX F:=by exact_mod_cast hx
 linarith only[x,ay]
end Iris71.Geo
namespace Iris71.Certificate.Corridor.Auction.Port.Peak
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable{P:Ideal R}{F:R}{N:ℚ}
variable{g:Decoders}{w:K}{t Γ:Finset K}{h m:ℕ}{H:Raw}
theorem coverage{x y a b:ℕ}(ok:Radial.Site x y a b):
  ∃i<desk0.book.size,(offer i).covers x y a b:=by
 have h:=voted0
 simp only[Panel.ok,Bool.and_eq_true] at h
 obtain⟨i,hi,hc⟩:=Book.cover h.1.1 ok
 exact⟨i,hi,hc⟩
theorem site(pk:naf3 g w t h)(lo:1108≤h)(hi:h≤1293)
  (hs:801≤ m)(hm:m≤h)
  (lf:∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→ Atlas71.Lift.HasMixedLift g w t h τ C):
  @Sea.Site mode g w t h:=by
 refine⟨pk,by change 1108≤h+0;omega,by change h+0≤5566;omega,lo,by change 2*(h+0)≤3*h;omega,?_⟩
 change Atlas71.Lift.HasMixedLift g w t (h+0) (45624+h) (3*h)
 exact lf _ _ (by omega) (by omega) (by omega)
theorem price {j : ℕ} (hj : j < desk0.book.size)
    (st : @Sea.Site mode g w t h) (hi : h ≤ 1293)
    (hs : 801 ≤ m) (p5 : Quintic.Catalog.Coast5 g w t h m) (p6 : Sextic.Uniform.Catalog.Coast6 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : (offer j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (ha0 : 0 < planeA F) (ha1 : planeA F ≤ 11000) (hb0 : 0 < planeB F)
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (q₄ : planeX F = 4 → planeY F = 1 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₃ : 3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost 1108 (planeX F) (planeY F) (planeB F)) :
    N ≤ Dual.val (offer j).rate := by
  letI : Sea.Mode := mode
  obtain ⟨hx,hy,ha,ha',hb,hb'⟩ := cov
  have byRow : N ≤ val (offer j).rate := by
    have ok := allN_eq.mp paid j hj
    rw [inspect,Bool.or_eq_true] at ok
    rcases ok with ok|ok
    · rw [splitCheck] at ok
      have complete := (Bool.and_eq_true_iff.mp ok).2
      let k := planeB F - (offer j).bl
      have hk : k < (offer j).bh+1-(offer j).bl := by unfold k; clear * - hb hb'; omega
      have eq : (offer j).bl + k = planeB F := Nat.add_sub_of_le hb
      have payment := allN_eq.mp complete k hk
      have use (c : (sliceOffer j k).validSea mode.start 1293) : N ≤ val (offer j).rate :=
        c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' (Nat.le_of_eq eq) (Nat.le_of_eq eq.symm) hn hu hc
          (fun x y _ => q₄ x y) q₃
      simp only [segmentCheck] at payment
      split at payment
      · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
          (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
      exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
    simp only [Sea.verify,Bool.or_eq_true] at ok
    have use (c : (offer j).validSea mode.start 1293) : N ≤ val (offer j).rate :=
      c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' hb hb' hn hu hc (fun x y _ => q₄ x y) q₃
    rcases ok with hq | ((ok | ok) | ok)
    · obtain ⟨px,py,pr⟩ := of_decide_eq_true hq
      exact Sea.easy_scale hc ((q₄ (hx.trans px) (hy.trans py)).trans
        ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb') _)).trans pr))
    · exact use (Sea.easy_valid ok)
    · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := of_decide_eq_true ok
      have c := p5 sub (hx.trans h₁) (hy.trans h₂) ha0 ha1 hb0 (hb'.trans h₆) hon p v lt
      rw [show Quintic.Catalog.coastBand h m = true by
        unfold Quintic.Catalog.coastBand; exact decide_eq_true ⟨by omega,hs⟩] at c
      have mono : Quintic.Catalog.charge true (planeA F) (planeB F) ≤
          Quintic.Catalog.charge true (offer j).ah (offer j).bh := by
        unfold Quintic.Catalog.charge
        split_ifs <;> omega
      have hr := (Nat.mul_le_mul_right 10000000 mono).trans h₇
      apply Sea.easy_scale hc
      exact c.le.trans (by rw [show 100000000000000 = 10000000*10000000 by decide,← mul_assoc]
                           exact Nat.mul_le_mul_right _ hr)
    split at ok
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
  exact byRow
end Iris71.Certificate.Corridor.Auction.Port.Peak
end
end
section
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Port.Peak
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable{P:Ideal R}{F:R}{N:ℚ}
variable{g:Decoders}{w:K}{t Γ:Finset K}{h m:ℕ}{H:Raw}
theorem round_bound(m:ℕ):m≤(m+9999999)/10000000*10000000:=by
 have a:=Nat.div_add_mod (m+9999999) 10000000
 have b:=Nat.mod_lt (m+9999999) (by decide:0<10000000)
 rw[Nat.mul_comm]
 omega
theorem cash{n k:ℕ}(h:N*Census.scale≤k)(hu:k≤n*10000000):
  N≤Dual.val n:=by
 have ht:=Nat.cast_le (α:=ℚ) |>.mpr hu
 norm_num[Census.scale,Dual.val,Dual.unit,rat] at h ht ⊢
 linarith only[h,ht]
theorem cap_price{r:Ticket}(hi:h≤1293)(hs:801≤ m)
  (p5:Quintic.Catalog.Coast5 g w t h m)(p6:Sextic.Uniform.Catalog.Coast6 g w t h m)
  (sub:Γ⊆t)(hon:On g w P Γ)
  (p:PlaneLaw P F 1)(v:InGraph P F H)(lt:TwoLight P)
  (cov:r.covers (planeX F) (planeY F) (planeA F) (planeB F))
  (ha0:0<planeA F)(ha1:planeA F≤11000)(hb0:0<planeB F)
  (hc:N*Census.scale≤Γ.card)
  (q₄:planeX F=4→planeY F=1 →
    Γ.card≤392000*(2130706433*planeB F+30100))
  (q₄₂:planeX F=4→planeY F=2→ ∀b:ℕ,planeB F≤b→Γ.card≤100000*(2130706433*b+4011010)+826400000000000)
  (q₅₂:planeX F=5→planeY F=2→ ∀b:ℕ,planeB F≤b→Γ.card≤1800000*(2130706433*b+4011010)+826400000000000)
  (base:N≤Dual.val r.rate):N≤Dual.val (discount r):=by
 obtain⟨hx,hy,ha,ha',hb,hb'⟩:=cov
 have cheap (n:ℕ) (q:Γ.card≤n*10000000):N≤Dual.val (min r.rate n):=by
  rcases le_total r.rate n with l|l
  · rwa[min_eq_left l]
  rw[min_eq_right l]
  exact cash hc q
 unfold discount
 split
 · rename_i h
   refine cheap _ ?_
   have cost:=q₄ (hx.trans h.1) (hy.trans h.2)
   exact cost.trans ((Nat.mul_le_mul_left 392000
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2130706433 hb') 30100)).trans (round_bound _))
 split
 · rename_i u
   obtain⟨px,py,pb⟩:=u
   have cap:=p5 sub (hx.trans px) (hy.trans py) ha0 ha1 hb0 (by omega) hon p v lt
   rw[show Quintic.Catalog.coastBand h m=true by
     unfold Quintic.Catalog.coastBand;exact decide_eq_true ⟨by omega,hs⟩] at cap
   have mono:Quintic.Catalog.charge true (planeA F) (planeB F)≤Quintic.Catalog.charge true r.ah r.bh:=by
    unfold Quintic.Catalog.charge
    split_ifs<;>omega
   apply cheap
   rw[mul_assoc]
   exact cap.le.trans (Nat.mul_le_mul_right _ mono)
 split
 · rename_i u
   obtain⟨px,py,pa,pb⟩:=u
   have cap:=p6 sub (hx.trans px) (hy.trans py) ha0 (ha'.trans pa) hb0 (hb'.trans pb) hon p v lt
   have mono:Sextic.Catalog.charge (planeA F)≤Sextic.Catalog.charge r.ah:=by
    unfold Sextic.Catalog.charge
    split_ifs<;>omega
   apply cheap
   rw[mul_assoc]
   exact cap.le.trans (Nat.mul_le_mul_right _ mono)
 split
 · rename_i u
   exact cheap _ ((q₄₂ (hx.trans u.1) (hy.trans u.2) r.bh hb').trans (round_bound _))
 split
 · rename_i u
   exact cheap _ ((q₅₂ (hx.trans u.1) (hy.trans u.2) r.bh hb').trans (round_bound _))
 exact base
theorem to_forest{j:ℕ}(hj:j<desk0.book.size)
  (st: @Sea.Site mode g w t h)(hi:h≤1293)
  (hs:801≤ m)(p5:Quintic.Catalog.Coast5 g w t h m)(p6:Sextic.Uniform.Catalog.Coast6 g w t h m)
  (sub:Γ⊆t)(hon:On g w P Γ)
  (p:PlaneLaw P F 1)(v:InGraph P F H)(lt:TwoLight P)
  (cov:(offer j).covers (planeX F) (planeY F) (planeA F) (planeB F))
  (ha0:0<planeA F)(ha1:planeA F≤11000)(hb0:0<planeB F)
  (hn:0≤N)(hu:N≤265)(hc:N*Census.scale≤Γ.card)
  (q₄:planeX F=4→planeY F=1 →
    Γ.card≤392000*(2130706433*planeB F+30100))
  (q₄₂:planeX F=4→planeY F=2→ ∀b:ℕ,planeB F≤b→Γ.card≤100000*(2130706433*b+4011010)+826400000000000)
  (q₅₂:planeX F=5→planeY F=2→ ∀b:ℕ,planeB F≤b→Γ.card≤1800000*(2130706433*b+4011010)+826400000000000)
  (q₃:3≤planeY F→0<tinyFee (planeX F) (planeY F) →
    Γ.card≤ smallCost 1108 (planeX F) (planeY F) (planeB F)):
  CoveredPeak (planeX F) (planeY F) (planeA F) (planeB F) N:=by
 have paid:=price hj st hi hs p5 p6 sub hon p v lt cov ha0 ha1 hb0 hn hu hc q₄ q₃
 apply transport hj cov
 intro r hr he
 exact cap_price hi hs p5 p6 sub hon p v lt hr ha0 ha1 hb0 hc q₄ q₄₂ q₅₂ (he.symm ▸ paid)
end Iris71.Certificate.Corridor.Auction.Port.Peak
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{E:ℚ}
variable{g:Decoders}{w:K}{t Γ:Finset K}{h:ℕ}{H:Raw}
theorem Live72.ns9Q(q:Live72 g w t Γ h P r)(p:PlaneLaw P F d)(v:InGraph P F H)
  (ha:planeA F≤11000)(hx:planeX F=4)(hy:planeY F=2)
  (b:ℕ)(hb:planeB F≤b):Γ.card≤100000*(2130706433*b+4011010)+826400000000000:=by
 obtain⟨G,l⟩:=Slope.represent v.lift v.proportional p q.cover
 obtain⟨_,_,_,_,_,u⟩:=q.na63
 exact Quartz72.Pressure.Tiny.nd7Z u q.subset l.irred (l.width.trans hx) (l.slope.trans hy)
  (l.first.trans_le ha) (l.second.trans_le hb) l.samples
theorem Live72.ns9R(q:Live72 g w t Γ h P r)(p:PlaneLaw P F d)(v:InGraph P F H)
  (ha:planeA F≤11000)(hx:planeX F=5)(hy:planeY F=2)
  (b:ℕ)(hb:planeB F≤b):Γ.card≤1800000*(2130706433*b+4011010)+826400000000000:=by
 obtain⟨G,l⟩:=Slope.represent v.lift v.proportional p q.cover
 obtain⟨_,_,_,_,_,u⟩:=q.na63
 exact Quartz72.Pressure.Tiny.nv38 u q.subset l.irred (l.width.trans hx) (l.slope.trans hy)
  (l.first.trans_le ha) (l.second.trans_le hb) l.samples
end Iris71.Certificate.Corridor.Section
end
end
end

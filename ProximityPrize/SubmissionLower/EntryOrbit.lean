import ProximityPrize.SubmissionLower.TrialChoice
import ProximityPrize.SubmissionLower.Arc005
import ProximityPrize.SubmissionLower.Arc021
import ProximityPrize.SubmissionLower.SurfaceSection
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
-- Arc178
noncomputable section
namespace Aster71
section
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
namespace Family.MidBasis
variable{f:Family}(b:f.MidBasis){z:K}
structure Locator(z:K) where
 L:Polynomial K
 M:Polynomial K
 smallL:Small b.a 215995 L
 smallM:Small b.b 215995 M
 numerator:f.g z*f.missLoc z=L*b.P+M*b.R
 denominator:f.missLoc z=L*b.Q+M*b.S
theorem exists_locator(hz:z∈f.labels):Nonempty (b.Locator z):=by
 obtain⟨L,M,hL,hM,hp,hq⟩:=
  b.solve P1.node.injective (f.fits_matches z) (f.midFits b.capDegree hz)
 exact⟨⟨L,M,hL,hM,hp,hq⟩⟩
namespace Locator
variable{b}(h:b.Locator z)
theorem at_miss{i:I}(hi:i∈f.misses z):
  eval (P1.node i) h.L≠0∨eval (P1.node i) h.M≠0:=by
 by_contra! hn
 have hl:=dvd_iff_isRoot.mpr (show IsRoot h.L (P1.node i) from hn.1)
 have hm:=dvd_iff_isRoot.mpr (show IsRoot h.M (P1.node i) from hn.2)
 have hb (P Q:Polynomial K) (hv:Matches P1.node f.r univ P Q):
   (Polynomial.X-C (P1.node i))∣P-C (f.r i)*Q:=by
  rw[dvd_iff_isRoot,IsRoot,eval_sub,eval_mul,eval_C,hv i (mem_univ _),sub_self]
 apply f.simple_defect hi
 rw[h.numerator,h.denominator,show h.L*b.P+h.M*b.R -
   C (f.r i)*(h.L*b.Q+h.M*b.S) =
   h.L*(b.P-C (f.r i)*b.Q)+h.M*(b.R-C (f.r i)*b.S) by ring]
 exact dvd_add (mul_dvd_mul hl (hb _ _ b.left)) (mul_dvd_mul hm (hb _ _ b.right))
end Locator
end Family.MidBasis
end
section
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable{E:Type} [Field E]{f:Family}{z:K}{b:f.MidBasis}
variable(ρ:K →+* E)(u:E)(P Q:Polynomial K)
namespace Family
namespace MidBasis.Locator
variable(l:b.Locator z)
theorem splitL:b.P-f.g z*b.Q=f.hitLoc z*l.M:=by
 apply mul_left_cancel₀ (f.miss_ne z)
 rw[←mul_assoc,f.cover,←b.det]
 linear_combination b.P*l.denominator-b.Q*l.numerator
theorem splitR:b.R-f.g z*b.S=f.hitLoc z*(-l.L):=by
 apply mul_left_cancel₀ (f.miss_ne z)
 rw[←mul_assoc,f.cover,←b.det]
 linear_combination b.R*l.denominator-b.S*l.numerator
theorem heightM:l.M.natDegree+b.d≤18850:=by
 have:=b.rightSize
 rcases l.smallM with h|h
 · rw[h,natDegree_zero,zero_add]
   exact b.range
 omega
theorem heightL:l.L.natDegree≤18850+b.d:=by
 have:=b.leftSize
 rcases l.smallL with h|h
 · rw[h,natDegree_zero]
   omega
 omega
theorem miss_proportional{i:I}(hi:i∈f.misses z):
  ∃c:K,c≠0∧eval (P1.node i) l.M=c*eval (P1.node i) b.Q ∧
   -eval (P1.node i) l.L=c*eval (P1.node i) b.S:=by
 let a:=P1.node i
 have hid:eval a l.L*eval a b.Q+eval a l.M*eval a b.S=0:=by
  have h:=(f.miss_eval z i).mpr hi
  rw[l.denominator,eval_add,eval_mul,eval_mul] at h
  exact h
 have hne:=l.at_miss hi
 rcases b.clean P1.node.injective (mem_univ i) with h|h
 · have hm:eval a l.M≠0:=by
    intro h0
    rw[h0,zero_mul,add_zero] at hid
    exact hne.elim (fun h'=>h' ((mul_eq_zero.mp hid).resolve_right h)) (fun h'=>h' h0)
   refine⟨eval a l.M/eval a b.Q,div_ne_zero hm h,(div_mul_cancel₀ _ h).symm,?_⟩
   rw[div_mul_eq_mul_div,eq_div_iff h]
   rw[neg_mul]
   exact(eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)).symm
 · have hl:eval a l.L≠0:=by
    intro h0
    rw[h0,zero_mul,zero_add] at hid
    exact hne.elim (fun h'=>h' h0) (fun h'=>h' ((mul_eq_zero.mp hid).resolve_right h))
   refine⟨-eval a l.L/eval a b.S,div_ne_zero (neg_ne_zero.mpr hl) h,?_,
    (div_mul_cancel₀ _ h).symm⟩
   rw[div_mul_eq_mul_div,eq_div_iff h,neg_mul]
   exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)
end MidBasis.Locator
end Family
end
end Aster71
end
-- Arc002
noncomputable section
namespace Aster71
section
open Matrix Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]
 {f:Family}{b:f.MidBasis}{z:K}{ι:K →+* E}{u:E}
 {ρ:E →+* F}{s:Finset I}{g:Duo P1.node f.r s 132146}
 {D:MvPolynomial σ E}{V W:Polynomial (MvPolynomial σ E)}
 {j:σ→E}{A B:Polynomial F}{n t y a k m:ℕ}
namespace Family.MidBasis
def Sample(b:f.MidBasis)(ι:K →+* E)(u:E)(D:MvPolynomial σ E)
  (V W:Polynomial (MvPolynomial σ E))(n:ℕ)(z:K)(j:σ→E):Prop:=
 Presents (MvPolynomial.eval j) D V W
  (translate ι u (b.P-f.g z*b.Q)) (translate ι u (b.R-f.g z*b.S)) n
theorem Sample.present(h:b.Sample ι u D V W n z j)(l:b.Locator z):
  Presents (MvPolynomial.eval j) D V W
   (translate ι u (f.hitLoc z)*translate ι u l.M)
   (translate ι u (f.hitLoc z)*translate ι u (-l.L)) n:=by
 rw[←translate_mul,←translate_mul,←l.splitL,←l.splitR]
 exact h
theorem Locator.short(l:b.Locator z)(ι:K →+* E)(u:E)(hy:b.d≤y):
  Short (translate ι u l.M) (translate ι u (-l.L)) (y+b.d) (y-b.d) (y+18850):=by
 constructor
 · rw[translate_degree]
   have:=l.heightM
   omega
 rw[translate_degree,natDegree_neg]
 have:=l.heightL
 omega
theorem Sample.square(h:b.Sample ι u D V W n z j)(hz:z∈f.labels)
  {δ:ℕ}(hδ:18850=δ)(hy:δ≤y)(hn:2*y≤n):
  (Aster71.square V W (y+b.d) (y-b.d)).det∈thick j (y-δ):=by
 let l:b.Locator z:=Classical.choice (b.exists_locator hz)
 have hb:b.d≤δ:=b.range.trans_eq hδ
 have hd:=hb.trans hy
 have hs:=l.short ι u hd
 rw[hδ] at hs
 exact basic_order (Sample.present h l) hn hb hy hs
theorem Locator.matched(l:b.Locator z)
  (r:(b.shift ι u).Residual (g.shift ι u) ρ A B t)
  {i:I}(hi:i∈s)(hm:i∈f.misses z):
  ∃c:E,c≠0 ∧
   eval (ρ (nodeAt ι u i)) ((translate ι u l.M).map ρ*A+(translate ι u (-l.L)).map ρ*B) =
    ρ c*eval (ρ (nodeAt ι u i)) (r.scalar i):=by
 obtain⟨c,hc,hM,hL⟩:=l.miss_proportional hm
 have hne:eval (nodeAt ι u i) (locator (nodeAt ι u) sᶜ)≠0:=by
  intro he
  exact(mem_compl.mp ((locator_eval _ _ (nodeAt_inj ι u) _).mp he)) hi
 refine⟨ι c*eval (nodeAt ι u i) (locator (nodeAt ι u) sᶜ),
  mul_ne_zero ((map_ne_zero_iff ι ι.injective).mpr hc) hne,?_⟩
 rw[map_mul,mul_assoc]
 refine Eq.trans ?_ (congrArg (ρ (ι c) * ·) (r.at_site i))
 change _=ρ (ι c)*eval (ρ (nodeAt ι u i))
  ((translate ι u b.Q).map ρ*A+(translate ι u b.S).map ρ*B)
 simp only[eval_add,eval_mul,eval_map_apply,nodeAt,translate_eval,eval_neg,hM,hL,map_mul]
 ring
end Family.MidBasis
end
section
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.MidBasis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}
structure MidGeneric(b:f.MidBasis) (ι:K →+* E) (u:E)
  (φ:MvPolynomial σ E →+* F)(ρ:E →+* F)
  (D:MvPolynomial σ E)(P Q:Polynomial (MvPolynomial σ E))
  (V W:Polynomial F)(v:F)(n:ℕ):Prop where
 coeff:∀y,φ (MvPolynomial.C y)=ρ y
 fresh:∀i,nodeAt ι u i≠0
 moving:∀c,v≠ρ c
 presents:Presents φ D P Q V W n
 left:eval 0 V=eval 0 ((b.shift ι u).P.map ρ)-v*eval 0 ((b.shift ι u).Q.map ρ)
 right:eval 0 W=eval 0 ((b.shift ι u).R.map ρ)-v*eval 0 ((b.shift ι u).S.map ρ)
namespace MidGeneric
variable(h:MidGeneric b ι u φ ρ D P Q V W v n)
include h in
theorem liveL:¬ Polynomial.X∣V:=by
 refine moving_first h.moving ?_ h.left
 intro hq hp
 have H:=(b.shift ι u).unit_at_zero h.fresh
 apply H
 rw[hp,hq,zero_mul,zero_mul,sub_zero]
include h in
theorem liveR:¬ Polynomial.X∣W:=by
 refine moving_first h.moving ?_ h.right
 intro hs hr
 have H:=(b.shift ι u).unit_at_zero h.fresh
 apply H
 rw[hs,hr,mul_zero,mul_zero,sub_zero]
end MidGeneric
end
section
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]
 {f:Family}{b:f.MidBasis}{z:K}{ι:K →+* E}{u:E}
 {ρ:E →+* F}{s:Finset I}{g:Duo P1.node f.r s 132146}
 {D:MvPolynomial σ E}{V W:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{A B:Polynomial F}{n t y x:ℕ}
namespace Family.MidBasis
/-- Extra hits lower the degree of the two locator coefficients. We only
need a bounded fraction of the improvement in the rectangular minor. -/
def saving(b:f.MidBasis)(z:K):ℕ:=
 min (18850-b.d) (min 5000 ((f.hits z).card-178295))
def heightDiscount(b:f.MidBasis)(z:K):=18850-b.saving z
theorem smallLocator(b:f.MidBasis)(hz:z∈f.labels)(ι:K →+* E)(u:E)
  (hy:b.d≤y):
  ∃l:b.Locator z,Short (translate ι u l.M) (translate ι u (-l.L))
   (y+b.d) (y-b.d) (y+b.heightDiscount z):=by
 have hmass:178295≤(f.hits z).card:=f.mass z hz
 have hmiss:(f.missLoc z).natDegree+(f.hits z).card=262144:=by
  rw[Family.missLoc,locator_degree,Family.misses,card_compl,IRSProfile.card_index]
  have h:(f.hits z).card≤262144:=by rw[←IRSProfile.card_index];exact card_le_univ _
  omega
 have hfit:Fit 132146 (215995-b.saving z) (f.g z*f.missLoc z) (f.missLoc z):=by
  have hd:=b.capDegree hz
  unfold saving
  exact⟨natDegree_mul_le.trans (by omega),.inr (by omega)⟩
 obtain⟨L,M,hL,hM,hp,hq⟩:=b.solve P1.node.injective (f.fits_matches z) hfit
 have hL':Small b.a 215995 L:=hL.imp_right (fun h=>h.trans (Nat.sub_le ..))
 have hM':Small b.b 215995 M:=hM.imp_right (fun h=>h.trans (Nat.sub_le ..))
 let l:b.Locator z:=⟨L,M,hL',hM',hp,hq⟩
 refine⟨l,?_,?_⟩
 · rw[translate_degree]
   dsimp only[l,heightDiscount]
   have:=b.rightSize
   have hr:=b.range
   unfold Small at hM
   have hs:b.saving z≤18850-b.d:=min_le_left ..
   generalize b.saving z=k at hs hM ⊢
   rcases hM with e|e
   · rw[e,natDegree_zero];omega
   omega
 · rw[translate_degree,natDegree_neg]
   dsimp only[l,heightDiscount]
   have:=b.leftSize
   unfold Small at hL
   have hs:b.saving z≤18850-b.d:=min_le_left ..
   generalize b.saving z=k at hs hL ⊢
   rcases hL with e|e
   · rw[e,natDegree_zero];omega
   omega
theorem rectangular_witness
  (r:(b.shift ι u).Residual (g.shift ι u) ρ A B t)
  (hnz:∀i,nodeAt ι u i≠0)
  (hx:b.d≤x)(hxy:x<y)(hy:18850≤y)(hn:2*y≤n)
  (e:(Fin (x+y) ⊕ Fin (y-x)) ≃ Col (y+b.d) (y-b.d))
  (h:Common φ ρ e D V W A B){i:I}(hi:i∈s):
  ∃P,φ P≠0∧Cost D V W n (x*x-b.d*b.d+2*x+(y-x)*(t+1)) P ∧
   ∀z∈f.labels, ∀j,b.Sample ι u D V W n z j →
    Near φ j (if i∈f.hits z then x-b.heightDiscount z else y-b.heightDiscount z) P:=by
 obtain⟨L,M,hLM⟩:=r.make hnz i (t+(y-x))
 let v:=nodeAt ι u i
 have hd:b.d≤y:=hx.trans hxy.le
 refine⟨witness e D V W t L M v,h.proper _ _ _ _ (r.scalar_cap i) (r.live hi) hLM,
  ?_,fun z hz j hj=> ?_⟩
 · intro w c hD hB
   have hw:=hB.witness hD e L M v (d:=b.d) (x:=x) (t:=t)
    (by omega) (by omega) (by omega) hx (by omega)
   rw[←add_mul] at hw
   have he:tariff b.d x (y-x) t+(x+y)=x*x-b.d*b.d+2*x+(y-x)*(t+1):=by
    rw[tariff,mul_add (y-x) t 1,mul_one]
    omega
   rwa[he] at hw
 obtain⟨l,ht⟩:=b.smallLocator hz ι u hd
 have hy0:b.heightDiscount z≤y:=(Nat.sub_le ..).trans hy
 have hh:=hj.present l
 generalize hδ:b.heightDiscount z=δ at ht hy0 ⊢
 split_ifs with hm
 · apply Ideal.mem_sup_right
   by_cases hl:δ≤x
   · exact witness_at_hit L M v hh (by omega) ht (by omega)
   rw[show x-δ=0 by omega]
   exact in_thick.mpr fun _ h'=>(Nat.not_lt_zero _ h').elim
 have hm':i∈f.misses z:=mem_compl.mpr hm
 obtain⟨c,hc,hvalue⟩:=l.matched r hi hm'
 exact h.at_miss L M _ _ _ v _ (r.scalar_cap i) hLM hh (by omega) ht (by omega) hc hvalue
end Family.MidBasis
end
end Aster71
end
-- Arc003
noncomputable section
namespace Aster71
section
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.MidBasis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {φ:MvPolynomial σ E →+* F}{n c:ℕ}{w:σ→ℕ}
namespace Family.MidBasis
def sourceL(b:f.MidBasis)(ι:K →+* E)(u:E)
  (D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)(n:ℕ):=
 defect D G n (translate ι u b.P) (translate ι u b.Q)
def sourceR(b:f.MidBasis)(ι:K →+* E)(u:E)
  (D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)(n:ℕ):=
 defect D G n (translate ι u b.R) (translate ι u b.S)
theorem source_budget(b:f.MidBasis)(ι:K →+* E)(u:E)
  (hD:WeightCap w c D)(hG:∀i<n,WeightCap w (i*c+c) (G i)):
  Budget w c c n (b.sourceL ι u D G n) (b.sourceR ι u D G n):=
 ⟨defect_cap hD hG _ _,defect_cap hD hG _ _⟩
theorem source_sample(b:f.MidBasis)(ι:K →+* E)(u:E)(z:K){j:σ→E}
  (hD:MvPolynomial.eval j D≠0)
  (hG:∀i<n,MvPolynomial.eval j (G i) =
   (MvPolynomial.eval j D)^i*(translate ι u (f.g z)).coeff i):
  b.Sample ι u D (b.sourceL ι u D G n) (b.sourceR ι u D G n) n z j:=by
 have H (P Q:Polynomial K) (i:ℕ) (hi:i<n):
   MvPolynomial.eval j ((defect D G n (translate ι u P) (translate ι u Q)).coeff i) =
   (MvPolynomial.eval j D)^i*(translate ι u (P-f.g z*Q)).coeff i:=by
  have hh:=defect_eval (ρ:=RingHom.id E) (φ:=MvPolynomial.eval j) (fun c=>MvPolynomial.eval_C c) hG
   (translate ι u P) (translate ι u Q) i hi
  rw[Polynomial.map_id,Polynomial.map_id,mul_comm (translate ι u Q),
   ←translate_mul,←translate_sub] at hh
  exact hh
 exact⟨hD,H _ _,H _ _⟩
end Family.MidBasis
end
section
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
namespace Distribution
variable{f:Family}(p:Distribution f){s:Finset I}
/-- At large minimum hit probability, the pair-intersection bound controls
the contribution of each individual label, even after truncating the saving. -/
theorem mid_hit_cap(b:f.MidBasis)(hd:b.d≤13500){i:I}
  (hmin:∀j∈s,p.hit i≤p.hit j)(hi:1-p.hit i≤1/3)
  (z:K)(hz:z∈p.support):
  (s ∩ f.hits z).card≤178295+4*b.saving z:=by
 have hs: ∑j∈s ∩ f.hits z,p.hit j≤132167:=by
  rw[p.sum_hit]
  have hh:=p.except (fun y=>((s ∩ f.hits z) ∩ f.hits y).card) 132162 z
   (by rw[←IRSProfile.card_index];exact card_le_univ _) (by
     intro y hy hne
     have hd:=f.pair_hits (p.inside hz) (p.inside hy) hne.symm
     rw[inter_assoc]
     exact(card_le_card (inter_subset_right (s₁:=s))).trans (hd.trans (by decide)))
  exact hh.trans_eq (by norm_num)
 have hf:∀j∈s ∩ f.hits z,(2:ℝ)/3≤p.hit j:=by
  intro j hj
  exact le_trans (by linarith only[hi]) (hmin j (mem_inter.mp hj).1)
 have hconst:=(sum_le_sum hf).trans hs
 rw[sum_const,nsmul_eq_mul] at hconst
 have hu:(s ∩ f.hits z).card≤198295:=by
  exact_mod_cast (show((s ∩ f.hits z).card:ℝ)≤198295 by linarith only[hconst])
 have ht:(s ∩ f.hits z).card≤(f.hits z).card:=card_le_card inter_subset_right
 unfold Family.MidBasis.saving
 omega
def mid_credit(b:f.MidBasis):= ∑z∈p.support,p.weight z*(b.saving z:ℝ)
theorem mid_bulk(b:f.MidBasis)(hd:b.d≤13500){i:I}
  (hmin:∀j∈s,p.hit i≤p.hit j)(hi:1-p.hit i≤1/3):
  (s.card:ℝ)*(1-(1-p.hit i))≤178295+4*p.mid_credit b:=by
 rw[sub_sub_cancel]
 have h:=sum_le_sum hmin
 rw[sum_const,nsmul_eq_mul,p.sum_hit] at h
 refine h.trans ?_
 calc
  _≤ ∑z∈p.support,(p.weight z*178295+4*(p.weight z*(b.saving z:ℝ))):=by
   apply sum_le_sum
   intro z hz
   have hc:((s ∩ f.hits z).card:ℝ)≤178295+4*(b.saving z:ℝ):=by
    exact_mod_cast (p.mid_hit_cap b hd hmin hi z hz).trans (Nat.add_le_add_right (by decide:178295≤178295) _)
   exact(mul_le_mul_of_nonneg_left hc (p.pos z hz)).trans_eq (by ring)
  _=_:=by rw[sum_add_distrib, ←sum_mul, ←mul_sum,p.total,one_mul];rfl
theorem mid_reduced(hdeg:∀{z},z∈f.labels→(f.g z).natDegree≤132145)
  (b:Duo P1.node f.r s 132146)(hsz:s.card≤b.a+83849):
  ∑i∈s,p.hit i≤(b.a:ℝ)+2:=by
 let v (y:K):=(s ∩ f.hits y).card
 rw[p.sum_hit]
 have singled:∃z:K, ∀y,y∈p.support→y≠z→ b.P≠f.g y*b.Q:=by
  by_cases he:∃z∈p.support,b.P=f.g z*b.Q
  · obtain⟨z,hz,hp⟩:=he
    refine⟨z,fun y hy hne H=> ?_⟩
    have hq:b.Q≠0:=by
     intro h
     apply b.det_ne
     simp[hp,h]
    exact f.distinct (p.inside hy) (p.inside hz) hne
     (mul_right_cancel₀ hq (H.symm.trans hp))
  · exact⟨0,fun y hy _ hp=>he ⟨y,hy,hp⟩⟩
 obtain⟨z,hz⟩:=singled
 apply p.except_restricted v b.a z
 · exact(card_le_card (inter_subset_left (s₁:=s) (s₂:=f.hits z))).trans hsz
 intro y hy hne
 have ht:v y≤(b.P-f.g y*b.Q).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (sub_ne_zero.mpr (hz y hy hne)) P1.node.injective.injOn
  intro i hi
  obtain⟨hi,hj⟩:=mem_inter.mp hi
  rw[eval_sub,eval_mul,f.mem_hits.mp hj,b.left i hi,sub_self]
 apply ht.trans
 apply(natDegree_sub_le ..).trans
 refine max_le b.fitL.num ?_
 rcases b.fitL.den with hq|hq
 · simp[hq]
 apply natDegree_mul_le.trans
 have:=hdeg (p.inside hy)
 omega
theorem mid_find_site(hdeg:∀{z},z∈f.labels→(f.g z).natDegree≤132145)
  (b:Duo P1.node f.r s 132146)(hs:s.Nonempty)
  (hsz:s.card≤b.a+83849):
  ∃i∈s,0≤1-p.hit i ∧
   (s.card:ℝ)-b.a-2≤ s.card*(1-p.hit i)∧(∀j∈s,p.hit i≤p.hit j):=by
 obtain⟨i,hi,hmin⟩:=exists_min_image s p.hit hs
 refine⟨i,hi,sub_nonneg.mpr (p.hit_le i),?_,hmin⟩
 · have hx:=(sum_le_sum hmin).trans (p.mid_reduced hdeg b hsz)
   rw[sum_const,nsmul_eq_mul] at hx
   linarith only[hx]
/-- A rectangular minor of order at least x₀−Δ on the hits and β−Δ on
misses contradicts the distribution inequality. The use of natural truncated
subtraction at the hits includes the case x₀<Δ. -/
theorem mid_minor_false(b:f.MidBasis){r:MidRate}(hr:r.Valid b.d)
  (g:Duo P1.node f.r s 132146)(hs:s.Nonempty){x₀ A:ℕ}
  (hx₁:b.d≤x₀)(hx₂:x₀≤r.alpha)
  (ha:A+g.a+64999≤x₀+s.card)
  (hm:∀i∈s,(r.c:ℝ) *
    ∑z∈p.support,p.weight z*(if i∈f.hits z then ((x₀-b.heightDiscount z:ℕ):ℝ)
     else ((r.beta-b.heightDiscount z:ℕ):ℝ)) ≤
    ((x₀*x₀-b.d*b.d+2*x₀+(r.beta-x₀)*(A+1):ℕ):ℝ)):False:=by
 have bound:=b.restrict_bound P1.node.injective g (subset_univ _)
 have hsize:s.card≤64999+b.d+g.a:=by
  have:=b.leftSize
  have:=b.rightSize
  have:=g.sum
  omega
 have hsz:s.card≤g.a+83849:=by have:=b.range;omega
 obtain⟨i,hi,hμ,hfloor,hmin⟩:=p.mid_find_site b.capDegree g hs hsz
 have hu:(s.card:ℝ)-g.a≤64999+b.d:=by
  rw[sub_le_iff_le_add]
  exact_mod_cast hsize
 have hn:(s.card:ℝ)≤262144:=by
  exact_mod_cast (show s.card≤262144 by rw[←IRSProfile.card_index];exact card_le_univ _)
 have hδ:0≤p.mid_credit b:=
  sum_nonneg (fun z hz=>mul_nonneg (p.pos z hz) (Nat.cast_nonneg _))
 have hcross:=hr.adjusted_cross hu hn hμ
  (by linarith only[p.hit_nonneg i]) hδ hfloor (fun hd=>p.mid_bulk b hd hmin)
 apply hr.impossible (s:=(x₀:ℝ)) (by exact_mod_cast hx₂) hu hcross
 obtain⟨_,_,_,_,hwidth,_,_,hα,hβ,_,_,he⟩:=hr.bounds
 have hbx:x₀≤r.beta:=hx₂.trans hβ.le
 have hbx':(x₀:ℝ)≤r.beta:=by exact_mod_cast hbx
 have hA:(A:ℝ)+g.a+64999≤x₀+(s.card:ℝ):=by exact_mod_cast ha
 have hA':=mul_le_mul_of_nonneg_left
  (show(A:ℝ)+1≤x₀+((s.card:ℝ)-g.a)-64998 by linarith only[hA])
  (sub_nonneg.mpr hbx')
 have hc:=hm i hi
 have hupper:(r.beta:ℝ)≤120000:=by
  exact_mod_cast (show r.beta≤120000 by omega)
 have hgap:(r.beta:ℝ)-x₀≤120000:=by
  linarith only[hupper,Nat.cast_nonneg (α:=ℝ) x₀]
 have hgain:(x₀:ℝ)-18850+(r.beta-x₀)*(1-p.hit i+p.mid_credit b/120000) ≤
   ∑z∈p.support,p.weight z*(if i∈f.hits z then ((x₀-b.heightDiscount z:ℕ):ℝ)
     else ((r.beta-b.heightDiscount z:ℕ):ℝ)):=by
  calc
   _≤(x₀:ℝ)-18850+(r.beta-x₀)*(1-p.hit i)+p.mid_credit b:=by
    linarith only[mul_le_mul_of_nonneg_right hgap hδ]
   _=(∑z∈p.support,p.weight z*(if i∈f.hits z then (x₀:ℝ)-18850
     else (r.beta:ℝ)-18850))+p.mid_credit b:=by rw[p.sum_base];ring
   _≤_:=by
    unfold mid_credit
    rw[←sum_add_distrib]
    apply sum_le_sum
    intro z hz
    rw[←mul_add]
    apply mul_le_mul_of_nonneg_left _ (p.pos z hz)
    have hbase (w:ℕ):(w:ℝ)-18850+b.saving z≤((w-b.heightDiscount z:ℕ):ℝ):=by
     have h:w+b.saving z≤w-b.heightDiscount z+18850:=by
      unfold Family.MidBasis.heightDiscount
      have hh:b.saving z≤18850:=(min_le_left ..).trans (Nat.sub_le ..)
      omega
     have h':=(Nat.cast_le (α:=ℝ)).mpr h
     rw[Nat.cast_add,Nat.cast_add,Nat.cast_ofNat] at h'
     linarith only[h']
    split_ifs<;>exact hbase _
 have hw:=(mul_le_mul_of_nonneg_left hgain (Nat.cast_nonneg (α:=ℝ) r.c)).trans hc
 rw[Nat.cast_add,Nat.cast_add,Nat.cast_sub (Nat.mul_le_mul hx₁ hx₁)] at hw
 push_cast at hw
 rw[Nat.cast_sub hbx] at hw
 linarith only[hw,hA']
end Distribution
end
section
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.MidBasis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}
section
namespace MidGeneric
variable(h:MidGeneric b ι u φ ρ D P Q V W v n)
include h in
theorem proper_mix(p:Primitive V W b.d x t)(ht:0<t):
  (b.shift ι u).mixQ ρ p.A p.B≠0:=by
 let d:=b.shift ι u
 exact p.mix_nonzero d ρ v h.fresh ht h.left h.right
end MidGeneric
end
section
theorem mid_size_bound{k:ℕ}(hk:k=262144)(hx:x≤64999):
  197145+x<k+132146:=by omega
theorem mid_price_bound{s:Finset I}{a t:ℕ}(h:t+a+sᶜ.card=197145+x):
  t+a+64999≤x+s.card:=by
 have hs:=card_add_card_compl s
 rw[IRSProfile.card_index] at hs
 omega
namespace MidGeneric
variable(h:MidGeneric b ι u φ ρ D P Q V W v n)
include h in
theorem residual(p:Primitive V W b.d x t)(ht:0<t)(hx:x≤64999):
  ∃(s:Finset I) (g:Duo P1.node f.r s 132146) (A:ℕ),
   s.Nonempty∧A+g.a+64999≤x+s.card ∧
   Nonempty ((b.shift ι u).Residual (g.shift ι u) ρ p.A p.B A):=by
 let d:=b.shift ι u
 have hq:=h.proper_mix p ht
 have ha:d.a+p.A.natDegree≤197145+x:=by
  change b.a+p.A.natDegree≤_
  have:=b.leftSize
  have:=p.capA
  omega
 have hb:d.b+p.B.natDegree≤197145+x:=by
  change b.b+p.B.natDegree≤_
  have:=b.rightSize
  have:=p.capB
  omega
 have hn:=mid_size_bound (k:=Fintype.card I) IRSProfile.card_index hx
 obtain⟨s,g,A,hs,hA,hG⟩:=d.retain (n:=197145+x) ha hb hq hn
 exact⟨s,g,A,hs,mid_price_bound hA,hG⟩
end MidGeneric
end
end
section
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
section
variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.MidBasis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}{r:MidRate}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}
structure MidCurve(b:f.MidBasis) (ι:K →+* E) (u:E)
  (φ:MvPolynomial σ E →+* F)(D:MvPolynomial σ E)(P Q:Polynomial (MvPolynomial σ E))
  (n:ℕ)(r:MidRate) where
 valid:r.Valid b.d
 enough:2*r.beta≤n
 p:Distribution f
 j:K→σ→E
 samples:∀z∈p.support,b.Sample ι u D P Q n z (j z)
 cut:∀(R:MvPolynomial σ E) (height:ℕ) (order:K→ℕ),
  φ R≠0→ Cost D P Q n height R→(∀z∈p.support,order z≤262144) →
  (∀z∈p.support,Near φ (j z) (order z) R) →
  (r.c:ℝ)*(∑z∈p.support,p.weight z*(order z:ℝ))≤(height:ℝ)
namespace MidCurve
variable(C:MidCurve b ι u φ D P Q n r)
 (h:MidGeneric b ι u φ ρ D P Q V W v n)
include C in
theorem singular(h₁:r.alpha≤y)(h₂:y≤r.beta):
  φ (square P Q (y+b.d) (y-b.d)).det=0:=by
 by_contra hne
 obtain⟨hd,_,_,_,_,_,_,ha,_,hbeta,_,_⟩:=C.valid.bounds
 have hy:18850≤y:=ha.le.trans h₁
 have hn:2*y≤n:=(Nat.mul_le_mul_left _ h₂).trans C.enough
 generalize hδ:(18850:ℕ)=δ at hd hy
 have hs (z:K) (hz:z∈C.p.support):=
  Family.MidBasis.Sample.square (C.samples z hz) (C.p.inside hz) hδ hy hn
 have hk:=C.cut _ _ (fun _=>y-δ) hne (square_cost (hd.trans hy) hn)
  (fun _ _=>by omega) (fun z hz=>Ideal.mem_sup_right (hs z hz))
 rw[←hδ,←sum_mul,C.p.total,one_mul] at hk
 have hx:r.c*(y-18850)≤y*y-b.d*b.d+2*y:=by exact_mod_cast hk
 have hdy:=Nat.mul_le_mul (hd.trans hy) (hd.trans hy)
 have he:=C.valid.determinant h₁ h₂
 omega
include C h in
theorem primitive:∃x,b.d≤x∧x<r.alpha ∧
  Nonempty (Primitive V W b.d x (r.beta+x)):=by
 obtain⟨hd,_,_,_,_,_,_,ha,hb,_,_,_⟩:=C.valid.bounds
 refine jet_of_square_run (hd.trans_lt ha) hb.le h.liveL h.liveR ?_
 intro y h₁ h₂
 have hn:2*y≤n:=(Nat.mul_le_mul_left _ h₂).trans C.enough
 exact(h.presents.square_zero (by omega:y+b.d+(y-b.d)≤n)).mp (C.singular h₁ h₂)
include C h in
theorem impossible : False := by
  obtain ⟨hd,_,_,_,_,_,_,ha,hb,hbeta,halpha,_⟩ := C.valid.bounds
  obtain ⟨x,hx,hx',p⟩ := C.primitive h
  let p' := Classical.choice p
  obtain ⟨s,g,T,hs,hT,H⟩ := h.residual p' (by omega) (by omega)
  let e : (Fin (x+r.beta) ⊕ Fin (r.beta-x)) ≃ Col (r.beta+b.d) (r.beta-b.d) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hm : x+r.beta ≤ n := (show x+r.beta ≤ 2*r.beta by omega).trans C.enough
  let c := Classical.choice (p'.common h.coeff h.presents h.liveL
    (by omega) (by omega) (by omega) (by omega) hm (by omega) e)
  apply C.p.mid_minor_false b C.valid g hs hx hx'.le hT
  intro i hi
  obtain ⟨R,hne,hw,ho⟩ := Family.MidBasis.rectangular_witness (Classical.choice H)
    h.fresh hx (hx'.trans hb) (ha.trans hb).le C.enough e c hi
  have hc := C.cut R _ (fun z => if i ∈ f.hits z then x-b.heightDiscount z else r.beta-b.heightDiscount z) hne hw
    (fun z _ => by split_ifs <;> omega) (fun z hz => ho z (C.p.inside hz) _ (C.samples z hz))
  simpa only [Nat.cast_ite] using hc
end MidCurve
end
section
variable{E F σ τ:Type} [Field E][Field F][Finite τ]
 {f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t l h c:ℕ}
 {T:Finset K}{S:Ideal (MvPolynomial τ E)}{r:MidRate}{j:K→τ→E}
namespace MidGeneric
variable(H:MidGeneric b ι u φ ρ D P Q V W v n)
include H in
theorem moving_polynomial(hn:0<n):
  ∃G,Cost D P Q n 1 G∧ ∀c,φ G≠ρ c:=by
 have hL:=H.presents.left 0 hn
 have hR:=H.presents.right 0 hn
 rw[pow_zero,one_mul] at hL hR
 let d:=b.shift ι u
 by_cases hq:eval 0 d.Q≠0
 · refine⟨P.coeff 0,fun w c _ hB=> ?_,?_⟩
   · simpa only[zero_mul,zero_add,one_mul] using hB.left 0 hn
   rw[hL]
   exact moving_base H.moving hq H.left
 have hs:eval 0 d.S≠0:=by
  intro hs
  apply d.unit_at_zero H.fresh
  rw[not_not.mp hq,hs,mul_zero,zero_mul,sub_zero]
 refine⟨Q.coeff 0,fun w c _ hB=> ?_,?_⟩
 · simpa only[zero_mul,zero_add,one_mul] using hB.right 0 hn
 rw[hR]
 exact moving_base H.moving hs H.right
include H in
theorem separator(hn:0<n)(x:σ→E):
  ∃G,φ G≠0∧Cost D P Q n 1 G∧Near φ x 1 G:=by
 obtain⟨G,hG,hc⟩:=H.moving_polynomial hn
 refine⟨G-MvPolynomial.C (MvPolynomial.eval x G),?_,fun w c hD hB=> ?_,?_⟩
 · rw[map_sub,H.coeff,sub_ne_zero]
   exact hc _
 · exact(hG w c hD hB).sub ((WeightCap.const _).mono (Nat.zero_le _))
 apply Ideal.mem_sup_right
 rw[thick_one,MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_C,sub_self]
end MidGeneric
namespace Chart
variable(C:Chart φ S D P Q n l)
 (hl:CurveLevel S T j l r.c 262144 t)
 (H:MidGeneric b ι u φ ρ D P Q V W v n)
include C H hl in
theorem mid_atom(hr:r.Valid b.d)(hn:0<n){z:K}(hz:z∈T):
  262144*CurveLevel.weight S T j t z≤5:=by
 let ord:=fun y:K=>if z=y then 1 else (0:ℕ)
 obtain⟨G,hG,hc,he⟩:=H.separator hn (C.point (j z))
 have hh:=C.counted hl (ord:=ord) hG hc
  (fun _ _=>by unfold ord;split_ifs<;>decide) (by
   intro y hy
   unfold ord
   split_ifs with h
   · subst y
     exact he
   apply Ideal.mem_sup_right
   exact in_thick.mpr fun _ h'=>(Nat.not_lt_zero _ h').elim)
 have hh':(r.c:ℝ)*CurveLevel.weight S T j t z≤1:=by
  simpa[ord,mul_ite,hz] using hh
 have hc:(95000:ℝ)≤r.c:=by exact_mod_cast hr.bounds.2.2.2.1
 have hp:0≤CurveLevel.weight S T j t z:=by unfold CurveLevel.weight;positivity
 linarith only[hh',mul_le_mul_of_nonneg_right hc hp,hp]
include C H in
theorem mid_curve(hr:r.Valid b.d)(hn:2*r.beta≤n)
  (ht:T⊆f.labels)(hu:Set.InjOn j (T:Set K))(hs:S.IsPrime)(hd:dim S=1)
  (hj:∀z∈T,b.Sample ι u D P Q n z (C.point (j z))):
  Cap (volume S (T.image j)) 1 (curveRate S l r.c):=by
 by_contra heavy
 obtain⟨m,hm⟩:=not_linear_bound heavy (262144*l)
 rw[Nat.cast_mul,Nat.cast_ofNat] at hm
 have h₀:CurveLevel S T j l r.c 262144 m:=⟨hs,hd,hu,C.scale,hm⟩
 have hp:0<n:=by
  obtain⟨_,_,_,_,_,_,_,ha,hb,_⟩:=hr.bounds
  omega
 let p:Distribution f:=⟨T,ht,CurveLevel.weight S T j m,
  fun z _=>by unfold CurveLevel.weight;positivity,h₀.total,
  fun z hz=>C.mid_atom h₀ H hr hp hz⟩
 let mid_curve:MidCurve b ι u φ D P Q n r:=
  ⟨hr,hn,p,fun z=>C.point (j z),hj,fun R h order hne hc ho hv=>
   C.counted h₀ hne hc ho hv⟩
 exact mid_curve.impossible H
end Chart
end
section
variable{E F σ τ:Type} [Field E][Field F][Finite τ]
 {f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {φ:MvPolynomial σ E →+* F}{n c l:ℕ}{w:σ→ℕ}
namespace Family.MidBasis
theorem source_generic(b:f.MidBasis)(ι:K →+* E)(u:E)
  (hf:∀i,nodeAt ι u i≠0)
  (hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  (hD:φ D≠0)(hm:∀c,φ (G 0)≠ρ c)(hn:0<n):
  MidGeneric b ι u φ ρ D (b.sourceL ι u D G n) (b.sourceR ι u D G n)
   ((translate ι u b.P).map ρ-(translate ι u b.Q).map ρ*unwind φ D G n)
   ((translate ι u b.R).map ρ-(translate ι u b.S).map ρ*unwind φ D G n)
   (φ (G 0)) n:=by
 refine⟨hφ,hf,hm,⟨hD,defect_eval hφ (unwind_coeff hD G) _ _,
  defect_eval hφ (unwind_coeff hD G) _ _⟩,?_,?_⟩
 · rw[eval_sub,eval_mul,unwind_value φ D G hn,mul_comm _ (φ (G 0))]
   rfl
 rw[eval_sub,eval_mul,unwind_value φ D G hn,mul_comm _ (φ (G 0))]
 rfl
end Family.MidBasis
end
end
section
open MvPolynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable{E F σ τ:Type} [Field E][Field F]
 {f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{n c l:ℕ}{w:σ→ℕ}
namespace Embedding
variable(B:Embedding E σ τ)
variable[Finite τ]{r:MidRate}{T:Finset K}{j:K→σ→E}
theorem mid_curve(hr:r.Valid b.d)(hn:2*r.beta≤n)(hl:0<l)
  (hf:∀i,nodeAt ι u i≠0)(hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  (hD:φ D≠0)(hm:∀c,φ (G 0)≠ρ c)
  (h:B.Realizes D (b.sourceL ι u D G n) (b.sourceR ι u D G n) n l)
  (hd:dim (B.pull (RingHom.ker φ))=1)
  (ht:T⊆f.labels)(hj:Set.InjOn j (T:Set K))
  (hu:∀z∈T,eval (j z) D≠0)
  (hG:∀z∈T, ∀i<n,eval (j z) (G i) =
   (eval (j z) D)^i*(translate ι u (f.g z)).coeff i):
  Cap (volume (B.pull (RingHom.ker φ)) (T.image (B.image ∘ j))) 1
   (curveRate (B.pull (RingHom.ker φ)) l r.c):=by
 have hi:0<n:=by
  obtain⟨_,_,_,_,_,_,_,ha,hb,_⟩:=hr.bounds
  omega
 have H:=b.source_generic ι u hf hφ hD hm hi
 have hp:(B.pull (RingHom.ker φ)).IsPrime:=
  (RingHom.ker_isPrime φ).comap B.tile
 have hji:Set.InjOn (B.image ∘ j) (T:Set K):=
  fun _ hx _ hy he=>hj hx hy (B.image_inj he)
 refine(B.chart φ hl h).mid_curve H hr hn ht hji hp hd (fun z hz=> ?_)
 rw[Function.comp_apply,B.chart_point]
 exact b.source_sample ι u z (hu z hz) (hG z hz)
end Embedding
end
end Aster71
end
-- Arc004
noncomputable section
namespace Aster71
section
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable{E σ:Type} [Field E][Fintype σ]{n a b c l:ℕ}
namespace Box
variable(p:Box σ)
theorem mid_realizes{f:Family}(B:f.MidBasis)(ι:Koala73.Protocol.K →+* E)
  (u:E){D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
  (ha:l*a≤p.a)(hb:l*b≤p.b)
  (h₁:WeightCap p.S a D)(h₂:WeightCap p.T b D)
  (h₃:∀i<n,WeightCap p.S (i*a+a) (G i))
  (h₄:∀i<n,WeightCap p.T (i*b+b) (G i)):
  (p.chart E).Realizes D (B.sourceL ι u D G n) (B.sourceR ι u D G n) n l:=by
 intro R h hR
 exact p.power (hR _ _ h₁ (B.source_budget ι u h₁ h₃))
  (hR _ _ h₂ (B.source_budget ι u h₂ h₄)) ha hb
end Box
end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F][Fintype σ]
 {f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {φ:MvPolynomial σ E →+* F}{n a c l:ℕ}{r:MidRate}
 {T:Finset K}{j:K→σ→E}{B:Box σ}
attribute [-instance] Fintype.decidablePiFintype in
theorem OnCurve.mid_cap(h:OnCurve f ι u j T B l n D G)
  (hr:r.Valid b.d)(hn:2*r.beta≤n)
  (hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  (hD:φ D≠0)(hm:∀c,φ (G 0)≠ρ c)
  (hd:dim (RingHom.ker φ)=1):
  Cap (volume (RingHom.ker φ) (T.image j)) 1
   (((r.c:ℚ)*leading B (RingHom.ker φ))/l):=by
 obtain⟨a,ha,h₁,h₃⟩:=h.first
 obtain⟨c,hc,h₂,h₄⟩:=h.second
 have H:(B.chart E).Realizes D (b.sourceL ι u D G n) (b.sourceR ι u D G n) n l:=
  B.mid_realizes b ι u ha hc h₁ h₂ h₃ h₄
 have he:=(B.chart E).mid_curve hr hn h.scale h.fresh hφ hD hm H
  (((B.chart E).dimension _).trans hd) h.inside h.inj h.unit h.motion
 rw[←Finset.image_image,(B.chart E).volume_eq] at he
 exact he
end
end Aster71
end
-- Arc005
noncomputable section
namespace Aster71
section
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable{E σ τ J:Type} [Field E][Fintype σ]
 {P I:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}
open Koala73.Protocol
variable{f:Family}{basis:f.MidBasis}{ι:K →+* E}{X₀:E}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}{n:ℕ}{r:MidRate}
 {U S:Finset K}{j:K→σ→E}{B:Box σ}
attribute [-instance] Fintype.decidablePiFintype in
theorem OnCurve.mid_onPrime (h : OnCurve f ι X₀ j U B l n D G)
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c)
    (hv : Set.InjOn (fun z => eval (j z) (G 0)) (U : Set K))
    (hp : P.IsPrime) (hd : dim P = 1) (hs : ∀ z ∈ U, j z ∈ zeroLocus E P) :
    Cap (load P U j (fun _ => 1)) 1 (((r.c:ℚ)/l)*coeff (B.chart E) P 1) := by
  by_cases hu : U.card ≤ 1
  · refine load_unit hd ?_
    rw [le_div_iff₀ (Nat.cast_pos.mpr h.scale)]
    exact_mod_cast (Nat.mul_le_mul_right l hu).trans (by simpa using hl)
  obtain ⟨z,hz,z',hz',hne⟩ := Finset.one_lt_card.mp (lt_of_not_ge hu)
  obtain ⟨F,inst,φ,rfl⟩ := prime_map hp
  let ρ : E →+* F := φ.comp MvPolynomial.C
  have he {p : MvPolynomial σ E} (a : K) (ha : a ∈ U) (h₀ : φ p = 0) :
      eval (j a) p = 0 := by
    rw [←aeval_eq_eval]
    exact hs a ha p h₀
  have hD : φ D ≠ 0 := fun h₀ => h.unit z hz (he z hz h₀)
  have hm (c : E) : φ (G 0) ≠ ρ c := by
    intro h₀
    have h₁ : φ (G 0 - MvPolynomial.C c) = 0 := by rw [map_sub];exact sub_eq_zero.mpr h₀
    have h₂ (a : K) (ha : a ∈ U) : eval (j a) (G 0) = c := by
      have h₃ := he a ha h₁
      rwa [eval_sub,eval_C,sub_eq_zero] at h₃
    exact hne (hv hz hz' ((h₂ z hz).trans (h₂ z' hz').symm))
  have hh := h.mid_cap hr hn (ρ:=ρ) (fun _ => rfl) hD hm hd
  have hq : leading B (RingHom.ker φ) = coeff (B.chart E) (RingHom.ker φ) 1 := by
    rw [leading,Polynomial.leadingCoeff,coeff]
    exact congrArg _ (((B.chart E).dimension _).trans hd)
  rw [load_one h.inj,div_mul_eq_mul_div,←hq]
  exact hh
theorem OnCurve.mid_all (h : OnCurve f ι X₀ j U B l n D G)
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c)
    (hv : Set.InjOn (fun z => eval (j z) (G 0)) (U : Set K)) :
    RateCap (B.chart E) I U j (fun _ => 1) 1 ((r.c:ℚ)/l) := by
  intro P _ hp hd
  rw [←load_incident]
  exact (h.sub incident_sub).mid_onPrime hr hn hl (hv.mono incident_sub) hp hd
    (fun _ hz => (mem_incident.mp hz).2)
end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:MidRate}{basis:f.MidBasis}
 {P:Ideal (MvPolynomial Coord E)}
theorem JetData.mid_onPrime(h:JetData f ι u d j T i n)
  (hQ:Law Q i b w)(hc:Speeds B l s v)(hb:2*(b-1)≤ s)
  (hw:2*(w-i.val)+1≤v)(hr:r.Valid basis.d)(hn:2*r.beta≤n)(hl:l≤r.c)
  (hp:P.IsPrime)(hd:dim P=1)
  (hs:∀z∈T,j z∈zeroLocus E P)(hq:Q∈P)(ha:pderiv i Q∉P):
  Cap (load P T j (fun _=>1)) 1 (((r.c+1:ℚ)/l)*coeff (B.chart E) P 1):=by
 rw[add_div]
 apply discard_one h.inj hp hd ha (hQ.allowed hc hb hw)
 let S:=T.filter fun z=>eval (j z) (pderiv i Q)≠0
 have hs':S⊆T:=filter_subset _ _
 have H:=h.sub hs' (le_refl i)
 have hv (z:K) (hz:z∈S):eval (j z) Q=0:=by
  rw[←aeval_eq_eval]
  exact hs _ (hs' hz) Q hq
 have hon:=H.onCurve hQ hc hb hw hv (fun z hz=>(mem_filter.mp hz).2)
 refine hon.mid_onPrime hr hn hl ?_ hp hd (fun z hz=>hs z (hs' hz))
 simpa only[Motion.flow,eval_X,Implicit.motion] using H.values
theorem JetData.mid_curve[CharP E p](h:JetData f ι u d j T i n)
  (hQ:Law Q i b w)(hi:i∈Q.vars)(hchar:b<p)
  (hc:Speeds B l s v)(hb:2*(b-1)≤ s)(hw:2*(w-i.val)+1≤v)
  (hr:r.Valid basis.d)(hn:2*r.beta≤n)(hl:l≤r.c):
  RateCap (B.chart E) (Ideal.span {Q}) T j (fun _=>1) 1 ((r.c+1:ℚ)/l):=by
 intro P hP hp hd
 obtain⟨F,k,a,H,hk,ha,h₁,h₂⟩:=hQ.descend hi hchar hp.ne_top
  (hP (Ideal.mem_span_singleton_self Q))
 rw[←load_incident]
 exact(h.sub incident_sub hk).mid_onPrime H hc hb (by omega) hr hn hl hp hd
  (fun _ hz=>(mem_incident.mp hz).2) h₁ h₂
theorem JetData.mid_surface[CharP E p](h:JetData f ι u d j T i n)
  (hQ:Law Q i b w)(hi:i∈Q.vars)(hchar:b<p)
  (hc:Speeds B l s v)(hb:2*(b-1)≤ s)(hw:2*(w-i.val)+1≤v)
  (hr:r.Valid basis.d)(hn:2*r.beta≤n)(hl:l≤r.c):
  RateCap (B.chart E) (Ideal.span {Q}) T j (fun _=>1) 2 (((117879:ℚ)/l)^2):=by
 have h₁:RateCap (B.chart E) (Ideal.span {Q}) T j (fun _=>1) 1 (↑(r.c+1:ℕ)/(l:ℚ)):=
  by simpa using h.mid_curve hQ hi hchar hc hb hw hr hn hl
 refine(h₁.surface (by omega) hc.pos).mono ?_
 have h₂:=hr.bounds
 have h₃:(r.c:ℚ)+1≤117879:=by exact_mod_cast h₂.2.2.2.2.1
 rw[Nat.cast_add,Nat.cast_one,pow_two,div_mul_div_comm,div_mul_div_comm]
 apply div_le_div_of_nonneg_right _ (by positivity)
 have h₄:(r.c:ℚ)+2≤117879:=by
  exact_mod_cast hr.tight
 exact mul_le_mul h₃ (by linarith) (by positivity) (by positivity)
end
end Aster71
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
-- Arc018
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Census
open MvPolynomial
variable{b₀ u₀:ℕ}{w₀:K→ℕ}{a₀:ℚ}
 [CharP E 2130706433]
namespace Band
variable(h:Band B₀ R b₀ u₀ s v₀ l)
section
include h
theorem mid_curve(hr:r.Valid b.d)(hn:1074472≤n)
  (hj:JetData f ι u d j₀ T 3 n):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 1 (117879/(l:ℚ)):=by
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hc:=hr.bounds.2.2.2.1
 have hb:=h.small
 have hl:=h.scale
 refine(hj.mid_curve h.law h.active (p:=2130706433) (by omega) h.speed h.deg
  h.indexSpeed hr (by omega) (by omega)).mono ?_
 exact div_le_div_of_nonneg_right (by exact_mod_cast hr.bounds.2.2.2.2.1) (by positivity)
theorem mid_scene(hr:r.Valid b.d)(hn:1074472≤n)
  (hj:JetData f ι u d j₀ T 3 n)
  (ho:∀z∈T,R∈thick (j₀ z) (w₀ z))(hw:0 < ∑z∈T,w₀ z)
  (ha:0≤a₀)
  (hh:RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (a₀/(l:ℚ)^2)):
  B₀.Scene R T j₀ w₀ (a₀/(l:ℚ)^2) (117879/(l:ℚ)):=
 ⟨h.prime,h.room.toStandard,ho,hw,hh,h.mid_curve hr hn hj,by positivity,by positivity⟩
theorem mid_ordinary(hr:r.Valid b.d)(hn:1074472≤n)
  (hj:JetData f ι u d j₀ T 3 n):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (117879^2/(l:ℚ)^2):=by
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hc:=hr.bounds.2.2.2.1
 have hb:=h.small
 have hl:=h.scale
 exact(hj.mid_surface h.law h.active (p:=2130706433) (by omega) h.speed h.deg h.indexSpeed
  hr (by omega) (by omega)).mono (by rw[div_pow])
end
section
include h
theorem mid_unit(hr:r.Valid b.d)(hn:1074472≤n)
  (hj:JetData f ι u d j₀ T 3 n)
  (hv:∀z∈T,eval (j₀ z) R=0)(ht:T.Nonempty):
  B₀.Scene R T j₀ (fun _=>1) (117879^2/(l:ℚ)^2) (117879/(l:ℚ)):=by
 apply h.mid_scene hr hn hj _ _ (by norm_num) (h.mid_ordinary hr hn hj)
 · intro z hz
   rw[thick_one,aeval_eq_eval]
   exact hv z hz
 simpa using card_pos.mpr ht
end
end Band
end Census
end Aster71
end
-- Arc020
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
section
namespace Full
variable(h:Full f y H b u T)
include h
theorem mid_unit(g:MidSetup f y)(hg:Gauge B b u l s):
  B.Scene H T y (fun _=>1) (117879^2/(l:ℚ)^2) (117879/(l:ℚ)):=
 (hg.band h.toTypeCap h.active).mid_unit g.rates (by decide)
  (g.jets.sub h.inside le_rfl) h.vanishes h.nonempty
end Full
end
section
def mid_slice(b u a w:ℕ):ℚ:=
 (117879^2/720)*costM b u (originRate b u) a w
def mid_discard(b u:ℕ):ℚ:=mid_slice b u b u
theorem Gauge.mid_convert(h:Gauge B b u l (originRate b u))(a w:ℕ):
  (117879^2/(l:ℚ)^2)*mixed B.a B.b b u a w=mid_slice b u a w:=by
 rw[mid_slice,←h.mixed_eq,←renormalize h.speed.pos]
 ring
theorem mid_slice_pos(hu:3≤u)(hb:b≤251)(a w:ℕ):0≤ mid_slice b u a w:=by
 obtain⟨B,l,hg⟩:=origin_gauge hu hb
 rw[mid_slice,←hg.mixed_eq]
 exact mul_nonneg (by positivity) (charge_nonneg hg.toRoom ..)
namespace Full
variable(h:Full f y H b u T)
include h
theorem mid_singular(g:MidSetup f y):
  ((T.filter (fun z=>eval (y z) (pderiv 3 H)=0)).card:ℚ)≤ mid_discard b u:=by
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 exact((h.model hg.toRoom).derivative_bound (h.mid_unit g hg) h.derivative).trans_eq
  (hg.mid_convert ..)
theorem mid_intersection(g:MidSetup f y)(hG:G∈flat.frame E a w)(hn:¬H∣G)
  (hh:∀z∈T,eval (y z) G=0):
  (T.card:ℚ)≤ mid_slice b u a w:=by
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 rw[←cap_eq hg.toStandard] at hG
 have he:=(h.model hg.toRoom).portion_bound (h.mid_unit g hg)
  (fun h'=>hn (Ideal.mem_span_singleton.mp h')) hG
 rw[filter_true_of_mem hh,hg.mid_convert] at he
 exact he
end Full
end
end Aster71.Layers
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
section
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:MidRate}{basis:f.MidBasis}
 {P:Ideal (MvPolynomial Coord E)}
section
variable{M:Motion E Coord}{c:ℚ}
def Motion.mid_check(M:Motion E Coord)(d:Derivation ℤ E E)
  {f:Family}(basis:f.MidBasis)(ι:K →+* E)(u:E)(n y:ℕ):=
 (square (basis.sourceL ι u M.D (M.flow d) n) (basis.sourceR ι u M.D (M.flow d) n)
  (y+basis.d) (y-basis.d)).det
theorem Motion.Small.mid_check{W:Coord→ℕ}(h:M.Small W s)(d:Derivation ℤ E E)
  (basis:f.MidBasis)(ι:K →+* E)(u:E){y:ℕ}
  (hy:basis.d≤y)(hn:2*y≤n):
  WeightCap W ((y*y+2*y-basis.d*basis.d)*s) (M.mid_check d basis ι u n y):=by
 have hh:=(basis.source_budget (G:=M.flow d) (n:=n) ι u h.denom
  (fun _ _=>h.flow d _)).square hy hn
 have he:y*y+2*y-basis.d*basis.d=y*y-basis.d*basis.d+2*y:=by
  have:=Nat.mul_le_mul hy hy
  omega
 rw[he,add_mul]
 exact hh
theorem JetData.mid_check(h:JetData f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (basis:f.MidBasis){y δ:ℕ}(hδ:18850=δ)(hy:δ≤y)(hn:2*y≤n):
  ∀z∈T,M.mid_check d basis ι u n y∈thick (j z) (y-δ):=by
 intro z hz
 have hc:∀a∈T,j a M.value=(translate ι u (f.g a)).coeff 0:=
  by rw[h₀];exact h.init
 have hh:=M.sample_stream hm hc h.constant h.unit h.char z hz
 exact(basis.source_sample ι u z (hm _ hz).unit hh).square (h.inside hz) hδ hy hn
theorem Heavy.mid_singular(h:Heavy B P T j s v l c r.surface)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)
  (hJ:JetData f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (hs:M.Small B.S s)(hv:M.Small B.T v):
  M.mid_check d basis ι u n r.x∈P:=by
 obtain⟨hd,hx,_⟩:=hr.bounds
 have h':basis.d≤r.x:=hd.trans (le_trans (by decide) hx)
 have hfee:Tariff B s v (M.mid_check d basis ι u n r.x) (r.wt basis.d):=
  ⟨hs.mid_check _ _ _ _ h' hn,hv.mid_check _ _ _ _ h' hn⟩
 have ht:=hr.charges.1
 have hw:18850<r.x:=by omega
 generalize hδ:(18850:ℕ)=δ at hw ht
 exact h.contains hfee (t:=r.x-δ) (by omega)
  (ht.le.trans_eq (mul_comm _ _)) (hJ.mid_check hm h₀ basis hδ hw.le hn)
theorem Heavy.mid_singular_graph(h:Heavy B P T j s v l c r.graph)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)
  (hJ:JetData f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (hs:M.Small B.S s)(hv:M.Small B.T v):
  Still (M.differential d) P 1600000 (M.mid_check d basis ι u n r.x):=by
 obtain⟨hd,hx,_⟩:=hr.bounds
 have h':basis.d≤r.x:=hd.trans (le_trans (by decide) hx)
 have hfee:Tariff B s v (M.mid_check d basis ι u n r.x) (r.wt basis.d):=
  ⟨hs.mid_check _ _ _ _ h' hn,hv.mid_check _ _ _ _ h' hn⟩
 have ht:=hr.charges.2.1
 have hw:18850<r.x:=by omega
 generalize hδ:(18850:ℕ)=δ at hw ht
 exact h.still hfee (t:=r.x-δ) (by omega)
  (by rw[mul_comm _ r.graph];omega)
  (hJ.mid_check hm h₀ basis hδ hw.le hn)
  (fun z hz=>Tangent.thickened (hm z hz).velocity _) (Motion.controlled hs hv hm).deriv
end
section
variable{R:MvPolynomial Coord E}{c:ℚ}
structure MidInvariant(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.MidBasis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:MidRate)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 heavy:Heavy B P S j s v l ((r.c+1:ℚ)/l) r.surface
 jets:JetData f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(scalarMotion d Q).Regular d (j z)
 speed₁:(scalarMotion d Q).Small B.S s
 speed₂:(scalarMotion d Q).Small B.T v
 tangent:Tangent ((scalarMotion d Q).differential d) P
 singular:(scalarMotion d Q).mid_check d basis ι u n r.x∈P
end
section
theorem MidRate.Valid.scalar_end{m:ℕ}(h:r.Valid m):
  ((r.c+1:ℚ)/l)*(r.surface/l)+((r.c+1:ℚ)/l)*(1/l) ≤
   7745500000/(l:ℚ)^2:=by
 rw[div_mul_div_comm,div_mul_div_comm,←add_div,pow_two]
 apply div_le_div_of_nonneg_right _ (by positivity)
 have hh:=h.charges.2.2.1
 have hk:=h.tight
 have ht:(r.c+1)*r.surface+(r.c+1)*1≤7745500000:=by omega
 exact_mod_cast ht
end
end
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 4)}
 {n a b k x:ℕ}{u:E}{ι:K →+* E}
variable{f:Family}{b:f.MidBasis}
abbrev MidProjectivePair(φ:MvPolynomial (Fin 4) E →+* F) (b:f.MidBasis)
  (ι:K →+* E)(u:E)(G:Polynomial F)(x n:ℕ):=
 Primitive (row φ ι u G b.P b.Q) (row φ ι u G b.R b.S) b.d x n
namespace Orbit
variable(h:Orbit φ M d δ)
include h
theorem mid_pair (hc : ∀ a, d (ι a) = 0) (hu : d u = 1)
    (hchar : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (hf : ∀ i, nodeAt ι u i ≠ 0)
    (hm : ∀ c, φ (MvPolynomial.X M.value) ≠ baseMap φ c)
    (hx : b.d < x) (hn : 2*x ≤ n) (hs : φ (M.mid_check d b ι u n x) = 0) :
    ∃ y, b.d ≤ y ∧ y < x ∧
      ∃ q : MidProjectivePair φ b ι u (unwind φ M.D (M.flow d) n) y n,
        sweep δ q.A = 0 ∧ sweep δ q.B = 0 := by
  have hh := b.source_generic ι u hf (φ:=φ) (ρ:=baseMap φ) (G:=M.flow d)
    (fun _ => rfl) h.denom (by rw [Motion.flow];exact hm) (by omega : 0<n)
  have hv := (hh.presents.square_zero (by omega : x+b.d+(x-b.d) ≤ n)).mp hs
  have hc' (i : ℕ) (hi : i+1 < n) : (i+1:F) ≠ 0 := by
    simpa only [map_add,map_natCast,map_one] using
      (map_ne_zero_iff (baseMap φ) (baseMap φ).injective).mpr (hchar i hi)
  have hm₁ := h.horizontal_row hc hu hchar b.P b.Q
  have hm₂ := h.horizontal_row hc hu hchar b.R b.S
  exact continue_n (d:=δ) (E:=F) (k:=b.d) (x:=x) hn hc' hh.liveL hh.liveR hm₁ hm₂ hx hv
end Orbit
end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:MidRate}{basis:f.MidBasis}
 {P:Ideal (MvPolynomial Coord E)}
variable{F:Type} [Field F]{φ:MvPolynomial Coord E →+* F}{c:ℚ}{m:ℕ}
structure MidReconstruction(φ:MvPolynomial Coord E →+* F) (basis:f.MidBasis)
  (ι:K →+* E)(u:E)(M:Motion E Coord)(d:Derivation ℤ E E)
  (n x:ℕ) where
 deriv:Derivation ℤ F F
 orbit:Orbit φ M d deriv
 moving:∀a,φ (MvPolynomial.X M.value)≠baseMap φ a
 clear:Fractions φ
 size:ℕ
 lower:basis.d≤ size
 upper:size<x
 pair:MidProjectivePair φ basis ι u (unwind φ M.D (M.flow d) n) size n
 left:sweep deriv pair.A=0
 right:sweep deriv pair.B=0
theorem MidInvariant.reconstruct(h:MidInvariant P T basis ι u d j n r B l s v Q)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤r.surface):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (MidReconstruction φ basis ι u (scalarMotion d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point P h.heavy.prime
 have hD:φ (scalarMotion d Q).D≠0:=by
  have h₀:φ (pderiv 3 Q)≠0:=h.sep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh h.tangent hD (by rw[scalar_rate,map_mul])
 have hl':=h.heavy.scale
 have h₁:1≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤r.c+1 by omega)
 have h₂:1≤(r.surface:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.mid_pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.fresh hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:MidRate}{u:E}{ι:K →+* E}
variable{f:Family}{b:f.MidBasis}
theorem MidRate.Valid.block(h:r.Valid a)(hk:k=1000000)
  (hd:a≤x)(hx:x<r.x)(s:ℕ):
  tariff a x k (x+a)*s+(2*x+k)*s≤k*(51000*s):=by
 rw[←add_mul,←mul_assoc]
 apply Nat.mul_le_mul_right
 obtain⟨_,_,_,_,hh⟩:=h.charges
 have h1:=Nat.mul_le_mul hd hd
 have h2:=Nat.mul_le_mul hx.le hx.le
 unfold MidRate.wt at hh
 unfold tariff
 rw[←hk] at hh
 have he:k*51000=51000000000:=by rw[hk]
 rw[he]
 have h3:=Nat.mul_le_mul_right k (Nat.add_le_add_right hx.le a)
 rw[mul_comm k (x+a)]
 rw[show r.x+a+2=(r.x+a)+2 from rfl,add_mul] at hh
 omega
namespace MidReconstruction
variable(h:MidReconstruction φ b ι u M d n x)
def A:=back (baseMap φ) u h.pair.A.leadingCoeff⁻¹ h.pair.A
def B:=back (baseMap φ) u h.pair.A.leadingCoeff⁻¹ h.pair.B
include h in
theorem center(hu:d u=1):h.deriv (baseMap φ u)=1:=by
 have he:h.deriv (baseMap φ u)=baseMap φ (d u):=h.orbit.base _
 rw[he,hu,map_one]
include h in
theorem fixed(hu:d u=1):coeffDer h.deriv h.A=0∧coeffDer h.deriv h.B=0:=
 let hf:=back_scale_fixed (h.center hu) h.left
 ⟨back_fixed (h.center hu) h.left hf,back_fixed (h.center hu) h.right hf⟩
include h in
theorem normalized:h.A.coeff h.pair.A.natDegree=1:=
 back_unit _ _ h.pair.nonzeroA
end MidReconstruction
end
end
section
section
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:MidRate}{u:E}{ι:K →+* E}
variable{f:Family}{b:f.MidBasis}
variable{χ:K →+* F}{z v:F}{P Q A B:Polynomial F}
section
theorem mid_mix_unit(b:f.MidBasis)(h:IsCoprime A B)
  (hf:∀i,χ (P1.node i)≠v)
  (hv:eval v (b.mixP χ A B)=z*eval v (b.mixQ χ A B)):
  eval v (b.mixQ χ A B)≠0:=by
 have hh:eval v (b.P.map χ)*eval v (b.S.map χ) -
   eval v (b.Q.map χ)*eval v (b.R.map χ)≠0:=by
  rw[←eval_mul,←eval_mul,←eval_sub,←Polynomial.map_mul,←Polynomial.map_mul,
   ←Polynomial.map_sub,b.det,locator,Polynomial.map_prod,eval_prod]
  exact prod_ne_zero_iff.mpr fun i _=>by
   rw[Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C]
   exact sub_ne_zero.mpr (hf i).symm
 intro hq
 rw[hq,mul_zero] at hv
 simp only[Duo.mixP,Duo.mixQ,eval_add,eval_mul] at hv hq
 have ha:eval v A=0:=by
  apply mul_left_cancel₀ hh
  rw[mul_zero]
  linear_combination eval v (b.S.map χ)*hv-eval v (b.R.map χ)*hq
 have hb:eval v B=0:=by
  apply mul_left_cancel₀ hh
  rw[mul_zero]
  linear_combination eval v (b.P.map χ)*hq-eval v (b.Q.map χ)*hv
 obtain⟨x,y,he⟩:=h
 have he':=congrArg (eval v) he
 rw[eval_add,eval_mul,eval_mul,ha,hb,mul_zero,mul_zero,zero_add,eval_one] at he'
 exact zero_ne_one he'
end
namespace MidReconstruction
variable(h:MidReconstruction φ b ι u M d n x)
section
def num:=b.mixP ((baseMap φ).comp ι) h.A h.B
def den:=b.mixQ ((baseMap φ).comp ι) h.A h.B
theorem normalizer:h.pair.A.leadingCoeff⁻¹≠0:=
 inv_ne_zero (leadingCoeff_ne_zero.mpr h.pair.nonzeroA)
theorem coprime:IsCoprime h.A h.B:=
 back_coprime h.pair.gcd _ _ h.normalizer
theorem neA:h.A≠0:=back_ne _ _ h.normalizer h.pair.nonzeroA
theorem neB:h.B≠0:=back_ne _ _ h.normalizer h.pair.nonzeroB
theorem value(hf:∀i,nodeAt ι u i≠0)(hn:0<n):
  eval (baseMap φ u) h.num=φ (MvPolynomial.X M.value)*eval (baseMap φ u) h.den:=by
 have hh:=b.source_generic ι u hf (φ:=φ)
  (ρ:=baseMap φ) (G:=M.flow d) (fun _=>rfl) h.orbit.denom
  (by rw[Motion.flow];exact h.moving) hn
 obtain⟨G,hG⟩:=h.pair.contact
 have hc:=congrArg (eval (0:F)) hG
 unfold row at hc
 rw[eval_add,eval_mul,eval_mul,eval_mul,eval_pow,eval_X,zero_pow hn.ne',zero_mul,
  hh.left,hh.right] at hc
 change (eval 0 ((translate ι u b.P).map (baseMap φ)) -
  φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.Q).map (baseMap φ)))*eval 0 h.pair.A +
  (eval 0 ((translate ι u b.R).map (baseMap φ)) -
  φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.S).map (baseMap φ)))*eval 0 h.pair.B=0 at hc
 simp only[shifted_value] at hc
 simp only[num,den,Duo.mixP,Duo.mixQ,eval_add,eval_mul,A,B,back_value]
 linear_combination h.pair.A.leadingCoeff⁻¹*hc
theorem unit(hf:∀i,nodeAt ι u i≠0)(hn:0<n):
  eval (baseMap φ u) h.den≠0:=by
 apply mid_mix_unit _ h.coprime _ (h.value hf hn)
 intro i he
 apply hf i
 exact sub_eq_zero.mpr ((baseMap φ).injective he)
theorem constMap(hc:∀a,d (ι a)=0):
  ∀a,h.deriv (((baseMap φ).comp ι) a)=0:=by
 intro a
 have he:h.deriv (baseMap φ (ι a))=baseMap φ (d (ι a)):=h.orbit.base _
 rw[RingHom.comp_apply,he,hc,map_zero]
theorem constants(hc:∀a,d (ι a)=0)(hu:d u=1):
  coeffDer h.deriv h.num=0∧coeffDer h.deriv h.den=0:=by
 obtain⟨ha,hb⟩:=h.fixed hu
 constructor<;>simp only[num,den,Duo.mixP,Duo.mixQ,map_add,Derivation.leibniz,ha,hb,
  coeffDer_map _ (h.constMap hc),smul_zero,zero_add]
end
section
theorem pair_deg:
  h.A.natDegree=h.pair.A.natDegree∧h.B.natDegree=h.pair.B.natDegree:=
 ⟨back_degree _ _ h.normalizer _,back_degree _ _ h.normalizer _⟩
theorem fit(hx:x≤37223):Fit 132146 234368 h.num h.den:=by
 let g:=b.lift ((baseMap φ).comp ι)
 apply g.fitL.combine g.fitR h.A h.B
 · change b.a+h.A.natDegree≤_
   rw[h.pair_deg.1]
   have:=b.leftSize
   have:=h.pair.capA
   have:=h.upper
   omega
 · change b.b+h.B.natDegree≤_
   rw[h.pair_deg.2]
   have:=b.rightSize
   have:=h.pair.capB
   have:=h.upper
   omega
theorem physical(hc:∀a,d (ι a)=0)(hu:d u=1)
  (hf:∀i,nodeAt ι u i≠0)(hn:0<n)(hx:x≤37223):
  Physical h.deriv (baseMap φ u) (φ (MvPolynomial.X M.value)) h.num h.den:=by
 obtain⟨ha,hb⟩:=h.constants hc hu
 have hq:=h.unit hf hn
 have hz:h.den≠0:=fun he=>hq (by rw[he,eval_zero])
 have hh:=(h.fit hx).den.resolve_left hz
 exact⟨h.center hu,ha,hb,hq,h.value hf hn,(h.fit hx).num,by omega⟩
end
end MidReconstruction
end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s:ℕ}
variable{R:MvPolynomial Coord E}
variable[Algebra k F][Algebra E H]
theorem MidReconstruction.old(h:MidReconstruction φ b ι (ν Polynomial.X)
  (scalarMotion d R) d n s)(he:NaturalDeriv k d)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hc':∀a,d (ι a)=0)(hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hn:0<n)(hs:s≤37223):
  OldPoint k φ h.deriv h.num h.den:=by
 refine⟨h.physical hc' he.var hf hn hs,hc,?_,h.orbit.lower⟩
 intro c
 have hd:h.deriv (baseMap φ (lifted E c)) =
   baseMap φ (d (lifted E c)):=h.orbit.base _
 rw[←hc,hd,he.constant,map_zero]
end
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
section
structure MidFixedPair(δ:Derivation ℤ H H) (b:f.MidBasis) (A B:Polynomial H) (y:ℕ):Prop where
 neA:A≠0
 neB:B≠0
 coprime:IsCoprime A B
 capA:A.natDegree≤y+b.d
 capB:B.natDegree+b.d≤y
 full:A.natDegree=y+b.d∨B.natDegree+b.d=y
 left:coeffDer δ A=0
 right:coeffDer δ B=0
theorem MidReconstruction.mapped_pair(h:MidReconstruction φ b ι u M d n s)
  (hd:NaturalDeriv F δ):
  MidFixedPair δ b (h.A.map (lifted H)) (h.B.map (lifted H)) h.size:=by
 let ρ:Polynomial F →+* Polynomial H:=mapRingHom (lifted H)
 have ha:(h.A.map (lifted H)).natDegree=h.pair.A.natDegree:=
  (natDegree_map_eq_of_injective (lifted H (F:=F)).injective h.A).trans h.pair_deg.1
 have hb:(h.B.map (lifted H)).natDegree=h.pair.B.natDegree:=
  (natDegree_map_eq_of_injective (lifted H (F:=F)).injective h.B).trans h.pair_deg.2
 exact⟨(Polynomial.map_ne_zero h.neA),(Polynomial.map_ne_zero h.neB),
  h.coprime.map ρ,ha.trans_le h.pair.capA,by rw[hb];exact h.pair.capB,
  by rw[ha,hb];exact h.pair.full,
  coeffDer_map _ hd.constant _,coeffDer_map _ hd.constant _⟩
theorem MidFixedPair.candidate(h:MidFixedPair δ b A B y)
  (r:Orbit ψ M d δ)
  (hc:∀a,d (ι a)=0)(hu:d u=1)
  (hchar:∀i,i+1<n→(i+1:E)≠0)
  (hf:∀i,nodeAt ι u i≠0)
  (hm:∀a,ψ (MvPolynomial.X M.value)≠baseMap ψ a)
  (hn:0<n)
  (he:eval (baseMap ψ u) (b.mixP ((baseMap ψ).comp ι) A B) =
   ψ (MvPolynomial.X M.value)*eval (baseMap ψ u) (b.mixQ ((baseMap ψ).comp ι) A B)):
  ∃p:MidProjectivePair ψ b ι u (unwind ψ M.D (M.flow d) n) y n,
   p.A=taylor (baseMap ψ u) A∧p.B=taylor (baseMap ψ u) B:=by
 let T:=taylorAlgHom (baseMap ψ u)
 have hd:δ (baseMap ψ u)=1:=by
  have h':δ (baseMap ψ u)=baseMap ψ (d u):=r.base _
  rw[h',hu,map_one]
 have hi:Function.Injective T:=(taylorEquiv _).injective
 have hT (P:Polynomial H):(T P).natDegree=P.natDegree:=natDegree_taylor ..
 refine⟨⟨T A,T B,(map_ne_zero_iff _ hi).mpr h.neA,(map_ne_zero_iff _ hi).mpr h.neB,
  h.coprime.map T.toRingHom,(hT _).trans_le h.capA,
  by rw[hT];exact h.capB,by rw[hT,hT];exact h.full,?_⟩,rfl,rfl⟩
 have horizontal (P:Polynomial H) (hP:coeffDer δ P=0):
   Horizontal δ (n-1) (T P):=by
  apply Horizontal.of_zero
  change sweep δ (taylor _ P)=0
  rw[translate_sweep hd,hP,map_zero]
 have hh:=((r.horizontal_row hc hu hchar b.P b.Q).mul (horizontal _ h.left)).add
  ((r.horizontal_row hc hu hchar b.R b.S).mul (horizontal _ h.right))
 have hl:∀i<n-1,(i+1:H)≠0:=by
  intro i hi
  simpa only[map_add,map_natCast,map_one] using
   (map_ne_zero_iff (baseMap ψ) (baseMap ψ).injective).mpr (hchar i (by omega))
 have h₀:=b.source_generic ι u hf (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
  (fun _=>rfl) r.denom (by rw[Motion.flow];exact hm) hn
 have hc':=hh.extend_order
 rw[Nat.sub_add_cancel hn] at hc'
 refine hc' ?_ hl
 unfold row
 rw[coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_mul,h₀.left,h₀.right]
 have ht (P:Polynomial H):eval 0 (T P)=eval (baseMap ψ u) P:=by
  change eval _ (taylor _ _)=_
  rw[taylor_eval,zero_add]
 have hP:eval 0 ((b.shift ι u).P.map (baseMap ψ)) =
   eval (baseMap ψ u) (b.P.map ((baseMap ψ).comp ι)):=shifted_value (baseMap ψ) ι u b.P
 have hQ:eval 0 ((b.shift ι u).Q.map (baseMap ψ)) =
   eval (baseMap ψ u) (b.Q.map ((baseMap ψ).comp ι)):=shifted_value (baseMap ψ) ι u b.Q
 have hR:eval 0 ((b.shift ι u).R.map (baseMap ψ)) =
   eval (baseMap ψ u) (b.R.map ((baseMap ψ).comp ι)):=shifted_value (baseMap ψ) ι u b.R
 have hS:eval 0 ((b.shift ι u).S.map (baseMap ψ)) =
   eval (baseMap ψ u) (b.S.map ((baseMap ψ).comp ι)):=shifted_value (baseMap ψ) ι u b.S
 simp only[ht,Motion.flow,hP,hQ,hR,hS]
 simp only[Duo.mixP,Duo.mixQ,eval_add,eval_mul] at he
 linear_combination he
end
section
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
section
structure MidContinued(ψ:MvPolynomial Coord E →+* H) (b:f.MidBasis)
  (ι:K →+* E)(u:E)(M:Motion E Coord)(d:Derivation ℤ E E)
  (A B:Polynomial H)(y n:ℕ):Prop where
 denom:ψ M.D≠0
 moving:∀a,ψ (MvPolynomial.X M.value)≠baseMap ψ a
 fresh:∀i,nodeAt ι u i≠0
 pair:∃p:MidProjectivePair ψ b ι u (unwind ψ M.D (M.flow d) n) y n,
   p.A=taylor (baseMap ψ u) A∧p.B=taylor (baseMap ψ u) B
theorem MidContinued.block [Infinite E] (g : MidContinued ψ b ι u M d A B y n)
    (hr : r.Valid b.d) (hk : l = 1000000)
    (hx : y < r.x) (hn : 2*r.x+l ≤ n) (hs : M.Small W s) :
    ∃ v : H, v ≠ 0 ∧ ∀ (a : Fin l → Bool) (j : Fin l → ℕ),
      Fits ψ W (l*(51000*s)) (v * ∏ i,(if a i then A else B).coeff (j i)) := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd : b.d ≤ y := (Nat.le_add_left ..).trans p.capB
  have hk' : 0 < l := by omega
  have hm : 2*y+l ≤ n := by omega
  let e : (Fin (2*y+l) ⊕ Fin l) ≃ Col (y+b.d+l) (y-b.d+l) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hh := b.source_generic ι u g.fresh (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [Motion.flow];exact g.moving) (by omega : 0<n)
  let J := Classical.choice (p.common hh.coeff hh.presents hh.liveL
    rfl (by omega) rfl hm hm hk' e)
  have hc := b.source_budget (G:=M.flow d) (n:=n) ι u hs.denom (fun _ _ => hs.flow d _)
  obtain ⟨v,hv,he⟩ := J.back hc hs.denom rfl (by omega) rfl hd hm u one_ne_zero
  refine ⟨v,hv,fun a j => ?_⟩
  obtain ⟨Q,hQ,hq⟩ := he a j
  simp only [hA,hB,back,taylor_taylor,neg_add_cancel,taylor_zero,map_one,one_mul] at hq
  exact ⟨Q,hQ.mono (hr.block hk hd hx _),hq⟩
end
section
theorem MidContinued.singular (g : MidContinued ψ b ι u M d A B y n)
    (hy : y < s) (hn : 2*s ≤ n) :
    ψ (M.mid_check d b ι u n s) = 0 := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd := p.capB
  have hh := b.source_generic ι u g.fresh (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [Motion.flow];exact g.moving) (by omega : 0<n)
  exact (hh.presents.square_zero (by omega : s+b.d+(s-b.d) ≤ n)).mpr (p.singular hy hn)
end
section
variable[Algebra E H][Algebra k F]
 {θ:MvPolynomial Coord E →ₐ[E] H}{κ₀:K →+* k}
theorem MidReconstruction.fresh_value
  (g:MidReconstruction φ b ι (ν Polynomial.X) M d n s)
  (h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den):
  eval (baseMap θ.toRingHom (ν Polynomial.X))
   (b.mixP ((baseMap θ.toRingHom).comp ι) (g.A.map (lifted H)) (g.B.map (lifted H))) =
  θ.toRingHom (MvPolynomial.X M.value) *
   eval (baseMap θ.toRingHom (ν Polynomial.X))
   (b.mixQ ((baseMap θ.toRingHom).comp ι) (g.A.map (lifted H)) (g.B.map (lifted H))):=by
 rw[base_is,Duo.mixP,Duo.mixQ,h.mix _ (h.const_map hc hi),h.mix _ (h.const_map hc hi)]
 exact(div_mul_cancel₀ _ hQ).symm.trans (congrArg (· * κ g.den) hθ.symm)
theorem MidReconstruction.continued
  (g:MidReconstruction φ b ι (ν Polynomial.X) M d n s)
  (h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)
  (he:NaturalDeriv k d)(hd:NaturalDeriv F δ)
  (hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)(hn:0<n)
  (hchar:∀i,i+1<n→(i+1:E)≠0)
  (hor:Orbit θ.toRingHom M d δ)
  (hker:RingHom.ker θ.toRingHom≤RingHom.ker φ)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den):
  MidContinued θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n:=by
 have hm (a:E):θ.toRingHom (MvPolynomial.X M.value)≠baseMap θ.toRingHom a:=by
  intro hh
  apply g.moving a
  have hr:MvPolynomial.X M.value-MvPolynomial.C a∈RingHom.ker θ.toRingHom:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr hh
  have hh':=RingHom.mem_ker.mp (hker hr)
  rw[map_sub] at hh'
  exact sub_eq_zero.mp hh'
 have hQ:κ g.den≠0:=
  (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hn (by rw[h',eval_zero])
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,he.constant]
 exact⟨hor.denom,hm,hf,(g.mapped_pair hd).candidate hor hι he.var hchar hf hm hn
  (g.fresh_value h hc hi hQ hθ)⟩
end
end
end
end
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable[Algebra E H][Algebra k F]
 {θ:MvPolynomial Coord E →ₐ[E] H}{κ₀:K →+* k}
section
local notation "β₀" => algebraMap E H
theorem MidReconstruction.ratio(g:MidReconstruction φ b ι (ν Polynomial.X) M d n s)
  (h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den)
  (hg:MidContinued θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n):
  ∃x y:H,Aff E (θ (MvPolynomial.X M.value)) x∧Aff E (θ (MvPolynomial.X M.value)) y ∧
   y*(κ g.A/κ g.B)=x∧y≠0:=by
 have hh:κ g.num=θ (MvPolynomial.X M.value)*κ g.den:=by
  rw[hθ,div_mul_cancel₀ _ hQ]
 have hm:=hg.moving
 rw[base_is] at hm
 unfold num den Duo.mixP Duo.mixQ at hh
 simp only[map_add,map_mul,h.lift_entry _ (h.const_map hc hi)] at hh
 exact aff_ratio _ _ _ _ _ _ _ hm
  ((b.shift ι (ν Polynomial.X)).unit_at_zero hg.fresh)
  ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB) hh
end
section
variable{e a:ℚ}
theorem MidReconstruction.rank[Infinite E](g:MidReconstruction φ b ι (ν Polynomial.X) M d n r.x)
  (h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den)
  (hg:MidContinued θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n)
  (hr:r.Valid b.d)(hk:l=1000000)(hn:2*r.x+l≤n)
  (hW:M.Small W s)(hw:∀j,j≠M.value→1≤W j)(hs:0<s)
  (hp:RingHom.ker θ.toRingHom=RingHom.ker φ)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (coeffRank k g.A g.B) (m+1) a:=by
 obtain⟨x,y,hx,hy,hxy,hy'⟩:=g.ratio h hc hi hQ hθ hg
 have hu:κ g.B*(κ g.A/κ g.B)=κ g.A:=
  mul_div_cancel₀ _ ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB)
 have h1:1∈tableSpace k g.A g.B:=
  Submodule.subset_span (Or.inl ⟨_,g.normalized⟩)
 have hi':=h.upper (φ:=θ) h1 g.coprime g.neA g.neB hu hx hy hxy hy' hw
  (show 0<l by omega) (hg.block hr hk g.upper hn hW)
 rw[hp] at hi'
 have hh:Cap (MvPolynomial.affineHilbertFunction (RingHom.ker φ)) (m+1)
   (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff:=by
  rw[←hm]
  exact⟨_,le_rfl,le_rfl,(MvPolynomial.eventually_eval_affineHilbertPolynomial _).mono
   fun _ h=>h.ge⟩
 exact cap_from_increment (k:=l) (D:=51000*s) (by positivity) hi' hh he ha
end
end
section
section
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
section
variable{E σ:Type} [Field E]
 {P J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{f:Family}{T:Finset K}{u:K→σ→E}
 {V U:Submodule E (MvPolynomial σ E)}{z y:K}{F:I→MvPolynomial σ E}
variable{p q:Polynomial (MvPolynomial σ E)}{w:Polynomial E}
 {i:ℕ}{c:E}{φ:MvPolynomial σ E →+* E}{m:ℕ}
variable{L:MvPolynomial σ E}{H:ℕ→MvPolynomial σ E}
variable{ρ:K →+* E}{v:E}
variable[Fintype σ]{G:Type} [Field G]{π:MvPolynomial σ E →+* G}
 {M:Motion E σ}{d:Derivation ℤ E E}
theorem mid_at_regular(hM:M.Regular d x)(hd:π M.D≠0)
  (hw:∀i<n,MvPolynomial.eval x (M.flow d i) =
   (MvPolynomial.eval x M.D)^i*w.coeff i)
  (hc:CoveredRows (RingHom.ker π) x M d w n)
  (h:∀i<n,π (p.coeff i)=((q.map π)*unwind π M.D (M.flow d) n).coeff i)
  (hp:p.natDegree≤234368)(hq:q.natDegree≤102332)(hw':w.natDegree≤132145)
  (hn:234500<n):
  LocalData (RingHom.ker π) x p q w (M.D^n) (rawError M d w n) n:=by
 refine⟨hq,?_,by omega,?_,rawError_zero hw,hc.enough,fun i hi=>
  cleared_convolution hd w i hi (h i hi)⟩
 · have h':(w.map (MvPolynomial.C (σ:=σ))).natDegree≤132145:=(natDegree_map_le ..).trans hw'
   exact(natDegree_sub_le ..).trans_lt (max_lt (hp.trans_lt (by omega))
    ((natDegree_mul_le ..).trans_lt (by omega)))
 · rw[map_pow]
   exact pow_ne_zero _ hM.unit
end
section
variable{E:Type} [Field E]
 {P J D A:Ideal (MvPolynomial (Fin 4) E)}{g:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{q t n d:ℕ}{a b:ℚ}
variable{f:Family}{T:Finset K}{u:K→Fin 4→E}
 {V U:Submodule E (MvPolynomial (Fin 4) E)}{z y:K}{F:I→MvPolynomial (Fin 4) E}
variable{p q:Polynomial (MvPolynomial (Fin 4) E)}{w:Polynomial E}
 {i:ℕ}{c:E}  {m:ℕ}
variable{L:MvPolynomial (Fin 4) E}{H:ℕ→MvPolynomial (Fin 4) E}
variable{G:Type} [Field G]{π:MvPolynomial (Fin 4) E →+* G}
 {M:Motion E (Fin 4)}{d:Derivation ℤ E E}{ρ:K →+* E}{v:E}
variable{A₀ B₀:Polynomial G}{s:ℕ}{b:f.MidBasis}{c₀:G}
section
namespace MidReconstruction
variable(r:MidReconstruction π b ρ v M d n s)
def tp:=taylor (baseMap π v) r.num
def tq:=taylor (baseMap π v) r.den
theorem shifted_contact:
  Polynomial.X^n∣r.tp-r.tq*unwind π M.D (M.flow d) n:=by
 let U:=unwind π M.D (M.flow d) n
 have hh:r.tp-r.tq*U=C r.pair.A.leadingCoeff⁻¹ *
   (row π ρ v U b.P b.Q*r.pair.A+row π ρ v U b.R b.S*r.pair.B):=by
  simp only[tp,tq,num,den,Duo.mixP,Duo.mixQ,row,translate,A,B,back,
   map_add,taylor_mul,taylor_C,taylor_taylor,add_neg_cancel,taylor_zero,map_taylor,
   Polynomial.map_map]
  ring
 exact hh.symm ▸ dvd_mul_of_dvd_right r.pair.contact _
theorem shifted_grid(i:I):
  eval (baseMap π (nodeAt ρ v i)) r.tp =
   eval (baseMap π (nodeAt ρ v i)) r.tq*baseMap π (ρ (f.r i)):=by
 simp only[tp,tq,taylor_eval,nodeAt,map_sub,sub_add_cancel]
 change eval (((baseMap π).comp ρ) (P1.node i)) _ =
  eval (((baseMap π).comp ρ) (P1.node i)) _*((baseMap π).comp ρ) (f.r i)
 simp only[num,den,Duo.mixP,Duo.mixQ,eval_add,eval_mul,eval_map_apply,
  b.left i (mem_univ _),b.right i (mem_univ _),map_mul]
 ring
theorem lifted_contact(h:LiftsPair π p q r.tp r.tq c₀)(i:ℕ)(hi:i<n):
  π (p.coeff i)=((q.map π)*unwind π M.D (M.flow d) n).coeff i:=by
 have he:=Polynomial.X_pow_dvd_iff.mp r.shifted_contact i hi
 rw[coeff_sub,sub_eq_zero] at he
 rw[←coeff_map,h.left,h.right,mul_assoc,coeff_C_mul,coeff_C_mul,he]
theorem lifted_grid(h:LiftsPair π p q r.tp r.tq c₀)(i:I):
  gridValue ρ v p i-gridValue ρ v q i*MvPolynomial.C (ρ (f.r i))∈RingHom.ker π:=by
 rw[RingHom.mem_ker,map_sub,map_mul,gridValue,gridValue,←eval_map_apply,←eval_map_apply,
  h.left,h.right,eval_mul,eval_mul,eval_C]
 change c₀*eval (baseMap π (nodeAt ρ v i)) r.tp -
  c₀*eval (baseMap π (nodeAt ρ v i)) r.tq*baseMap π (ρ (f.r i))=0
 rw[r.shifted_grid,mul_assoc,sub_self]
theorem sites{a₀:Fin 4}(h:LiftsPair π p q r.tp r.tq c₀)
  (hjet:JetData f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,Sees π M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker π))
  (hs:s≤37223)(hn:234500<n):
  Sites f (RingHom.ker π) (pool p q) T u (gridValue ρ v q):=by
 have hphy:=r.physical hjet.constant hjet.unit hjet.fresh (by omega:0<n) hs
 have hp:p.natDegree≤234368:=h.psize.trans (by rw[tp,natDegree_taylor];exact hphy.num)
 have hq:q.natDegree≤102332:=h.qsize.trans (by rw[tq,natDegree_taylor];exact hphy.den)
 apply local_sites (n:=n) hjet.inside _ (r.lifted_grid h)
 intro z hz
 have hw:=(hreg z hz).run (fun i=>(translate ρ v (f.g z)).coeff i)
  (by rw[hval];exact hjet.init _ hz)
  (translated_derivative hjet.constant hjet.unit (f.g z)) hjet.char
 have ho:=r.orbit.covers hjet.char (by omega:4≤n) (hx _ hz)
  (hreg z hz).unit hw (hsee _ hz)
 have hw':(translate ρ v (f.g z)).natDegree≤132145:=by
  rw[translate,natDegree_taylor]
  exact(natDegree_map_le ..).trans (b.capDegree (hjet.inside hz))
 exact⟨_,_,mid_at_regular (hreg z hz) r.orbit.denom hw ho (r.lifted_contact h) hp hq hw' hn⟩
end MidReconstruction
end
section
section
variable{k:Type} [Field k][Algebra k E][Algebra k G][Algebra E G]
 [IsScalarTower k E G]{θ:MvPolynomial (Fin 4) E →ₐ[E] G}
 {a₀:Fin 4}
namespace MidReconstruction
variable(r:MidReconstruction θ.toRingHom b ρ v M d n s)
theorem lifted_span(h:LiftsPair θ.toRingHom p q r.tp r.tq c₀):
  ∀g∈pool p q,c₀⁻¹*θ g∈tableSpace E r.A r.B:=by
 let L:=(LinearMap.mul E G c₀⁻¹).comp θ.toLinearMap
 change pool p q≤(tableSpace E r.A r.B).comap L
 apply Submodule.span_le.mpr
 rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
 · change c₀⁻¹*θ.toRingHom (p.coeff i)∈tableSpace E r.A r.B
   rw[←coeff_map,h.left,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
   rw[tp,num,Duo.mixP,base_is]
   exact mix_in_table _ _ _ _ _ _ _
 · change c₀⁻¹*θ.toRingHom (q.coeff i)∈tableSpace E r.A r.B
   rw[←coeff_map,h.right,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
   rw[tq,den,Duo.mixQ,base_is]
   exact mix_in_table _ _ _ _ _ _ _
theorem cover_theta(hjet:JetData f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,Sees θ.toRingHom M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker θ.toRingHom))
  (hs:s≤37223)(hn:234500<n):
  Covered (RingHom.ker θ.toRingHom) T u (coeffRank k r.A r.B):=by
 obtain⟨p,q,c,h⟩:=r.clear.lifts_pair r.tp r.tq
 apply(r.sites h hjet hval hreg hsee hx hs hn).cover _ (inv_ne_zero h.unit) (r.lifted_span h)
 refine⟨q.coeff 0,pool_right p q 0,?_⟩
 change θ.toRingHom (q.coeff 0)≠0
 rw[←coeff_map,h.right,coeff_C_mul,tq,taylor_coeff_zero]
 exact mul_ne_zero h.unit (r.unit hjet.fresh (by omega))
end MidReconstruction
end
section
variable{a₀:Fin 4}
variable{k₀:Type} [Field k₀][Algebra k₀ G]
theorem MidReconstruction.covered(r:MidReconstruction π b ρ v M d n s)
  (κ:k₀ →+* E)
  (hκ:∀c:k₀,baseMap π (κ c)=algebraMap k₀ G c)
  (hjet:JetData f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,Sees π M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker π))
  (hs:s≤37223)(hn:234500<n):
  Covered (RingHom.ker π) T u (coeffRank k₀ r.A r.B):=by
 letI:=κ.toAlgebra
 letI:=(baseMap π).toAlgebra
 letI:IsScalarTower k₀ E G:=IsScalarTower.of_algebraMap_eq fun a=>(hκ a).symm
 let θ₀:MvPolynomial (Fin 4) E →ₐ[E] G:={π with commutes':=fun _=>rfl}
 exact MidReconstruction.cover_theta (θ:=θ₀) (k:=k₀) r hjet hval hreg hsee hx hs hn
end
end
end
end
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable[Algebra k F][Infinite E]
theorem MidReconstruction.scalar_rank
  (g:MidReconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(scalarMotion d R).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hR:R∈RingHom.ker φ)(hR':ShortEq k R)
  (hcut:ChartBound k (RingHom.ker φ)
   ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) m)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (coeffRank k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(freshMap k E F H).toAlgebra
 have h:Fresh k F E H:=fun p=>freshMap_apply p
 obtain⟨δ,hδ⟩:=natural_exists F H
 let θ:=newPoint E H g.num g.den
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.old hd hc hι hf hp hr.bounds.2.2.1
 have hker:=ho.specialize h
 have hgen:∀S∈RingHom.ker φ,ShortEq k S→ S∈RingHom.ker θ.toRingHom:=
  fun _=>ho.extend h hchar
 have hsep:φ (MvPolynomial.pderiv 3 R)≠0:=by
  have h0:φ (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0:=g.orbit.denom
  rw[map_mul] at h0
  exact left_ne_zero_of_mul h0
 have hor:=ho.orbit h hd hδ (hgen _ hR hR') hsep
 have hθ:θ (MvPolynomial.X (scalarMotion d R).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change newPoint E H _ _ (MvPolynomial.X 0)=_
  rw[newPoint_var]
  change newJet H g.num g.den 0=_
  rw[newJet,rawJet,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.continued h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 exact hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))
end
end
end Aster71
end
end

import ProximityPrize.SubmissionBinaryLower.OuterForce72
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.uiU
open Polynomial ubi uck ucK
open scoped BigOperators Classical
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" => Polynomial K
local notation "B" => Polynomial (Polynomial K)
local notation "P" => Jf9 (Polynomial K)
local notation (priority:=high) "X" => Polynomial.X
open ubw uf8
structure Gate (f:P) (h:B) (H:ℕ):Prop where
 hn:h≠0
 ht:peak h H
 all:∀ y,h∣cf f 1 y
 top:h=1\/head f≠0
def kHU (a:B) (z:K):=a.map (evalRingHom z)
structure Clear {I:Type*} (x:I->K) (f:P) (h:B) (z:K):Prop where
 hn:kHU h z≠0
 degree:(kHU h z).natDegree=h.natDegree
 lead:IsCoprime (kHU h z) (kHU (head f) z)
 grid:∀ i,IsCoprime (kHU h z) (X-C (x i))
def qNq (z:K) (p:A):P→+*A:=
 (evalRingHom p.derivative).comp ((mapRingHom (evalRingHom p)).comp
  (mapRingHom (mapRingHom (mapRingHom (evalRingHom z)))))
theorem qNv (z:K) (p:A) (a:B):qNq z p (C (C a))=kHU a z:=by
 simp[qNq,kHU]
def qNu (w W s q T:ℕ): (YMX w W s q T->K)→ₗ[K]P where
 toFun:=source q T
 map_add':=source_add
 map_smul' b u:=by rw[kGV,Algebra.smul_def];rfl
def qNt (f:P) (n:ℕ):P→ₗ[K]P:=by
 classical
 exact if hf:Five f then Kbh f hf n else 0
def kHW (f:P) (h:B) (w W s q T H b M N J:ℕ):
 (YMX w W s q T->K)→ₗ[K]Batch h s b M N H:=
 (batch h s b M N H).comp ((qNt f (J-4)).comp (qNu w W s q T))
theorem at_message {f g:P} {h:B} {b n:ℕ} (z:K) (p:A)
 (dv:∀r y,h^(2*b)∣cf (reduce f n g) r y)
 (hl:IsCoprime (kHU h z) (kHU (head f) z)) (root:Jsy (ubu f z) p=0):
 kHU h z^(2*b)∣Jsy (ubu g z) p:=by
 let l:=qNq z p
 have e:l f=0:=root
 have d:C (C (h^(2*b)))∣reduce f n g:=by
  rw[C_dvd_iff_dvd_coeff];intro r;rw[C_dvd_iff_dvd_coeff];exact dv r
 obtain ⟨u,hu⟩:=reduce_dvd f g n
 have t:=congrArg l hu
 rw[map_add,map_mul,map_pow,map_mul,e,zero_mul] at t
 have du:=map_dvd l d
 rw[show l (C (C (h^(2*b))))=kHU _ _ from qNv ..,kHU,Polynomial.map_pow] at du
 rw[show l (C (C (head f)))=kHU _ _ from qNv ..] at t
 apply (hl.pow (m:=2*b) (n:=n)).dvd_of_dvd_mul_left
 exact (dvd_add_right du).mp (t.symm ▸ dvd_zero _)
theorem kIc {I:Type*} [Fintype I] (x:I↪K) (p:A) (n:I->ℕ)
  (root: ∀ i,(X-C (x i))^(n i)∣p) {f:P} {h:B} {z:K} {b:ℕ}
  (safe:Clear x f h z) (div:kHU h z^(2*b)∣p)
  (load:p.natDegree<2*b*h.natDegree+∑ i,n i):p=0:=by
 obtain ⟨g,rfl⟩:=div
 by_cases e:g=0
 ·rw[e,mul_zero]
 rw[natDegree_mul (pow_ne_zero _ safe.hn) e,natDegree_pow,safe.degree] at load
 have hg:g=0:=ueP.YPO x _ n
  (fun i=>((safe.grid i).symm.pow).dvd_of_dvd_mul_left (root i)) (by omega)
 exact (e hg).elim
open udH
structure Paid (f g:P) (h:B) (b:ℕ):Prop where
 lift:∀ z:K,IsCoprime (kHU h z) (kHU (head f) z)->∀ p:A,Jsy (ubu f z) p=0 →
   kHU h z^(2*b) ∣ Jsy (ubu g z) p
theorem paid {f:P} {h:B} {w W s q T H b M N J D:ℕ}
 (hw:0<w) (hj:5<=J)
 (hs:f.natDegree=1) (hi:JfU f=0) (cap:∀i,(f.coeff i).natDegree<=5)
 (hc:(f.coeff 1).natDegree=4) (ht:mixed q f<=H)
 (a7:wdeg w f<=D+5*w) (gate:Gate f h H)
 (lm:W+(J-4)*D<2*M) (ln:T+(J-4)*H<N)
 (u:YMX w W s q T->K) (ut:JXy (source q T u)<=J)
 (eu:kHW f h w W s q T H b M N J u=0):
 Paid f (source q T u) h b:=by
 constructor;intro z hl p hr
 rcases gate.top with e|e
 ·simp[e,kHU]
 have hf:Five f:=⟨hi,hs.le,e,fun i j hj=>coeff_eq_zero_of_natDegree_lt ((cap i).trans_lt hj),hc.le⟩
 have hg:Cap (source q T u) (J-4+4):=by
  intro r y hy
  exact (upw.mp ut) r y (by omega)
 have hit:batch h s b M N H (reduce f (J-4) (source q T u))=0:=by
  unfold kHW qNt at eu
  rw[dif_pos hf] at eu
  exact eu
 obtain ⟨inv,sl,fw,fm⟩:=unI hw u
 exact at_message z p (force_all hf (fits_of a7 ht) (fits_of fw fm) gate.ht gate.all sl hg inv lm ln hit) hl hr
end
end ProximityPrize.SubmissionBinaryLower.uiU

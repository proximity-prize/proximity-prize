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
local notation "P" => Wa (Polynomial K)
local notation (priority:=high) "X" => Polynomial.X
open ubw uf8
structure Gate (f:P) (h:B) (H:ℕ):Prop where
 hn:h≠0
 ht:AY9 h H
 all:∀ y,h∣cf f 1 y
 top:h=1\/head f≠0
def BG3 (a:B) (z:K):=a.map (evalRingHom z)
structure Clear {I:Type*} (x:I->K) (f:P) (h:B) (z:K):Prop where
 hn:BG3 h z≠0
 degree:(BG3 h z).natDegree=h.natDegree
 ADK:IsCoprime (BG3 h z) (BG3 (head f) z)
 oD:∀ i,IsCoprime (BG3 h z) (X-C (x i))
def Icl (z:K) (p:A):P→+*A:=
 (evalRingHom p.derivative).comp ((mapRingHom (evalRingHom p)).comp
  (mapRingHom (mapRingHom (mapRingHom (evalRingHom z)))))
theorem MtX (z:K) (p:A) (a:B):Icl z p (C (C a))=BG3 a z:=by
 simp[Icl,BG3]
def OkA (w W s q T:ℕ):(Bmd w W s q T->K)→ₗ[K]P where
 toFun:=source q T
 map_add':=FEP
 map_smul' b u:=by rw[GAj,Algebra.smul_def];rfl
def filterMap (f:P) (n:ℕ):P→ₗ[K]P:=by
 classical
 exact if hf:DQt f then O3v f hf n else 0
def Flz (f:P) (h:B) (w W s q T H b M N J:ℕ):
 (Bmd w W s q T->K)→ₗ[K]Batch h s b M N H:=
 (batch h s b M N H).comp ((filterMap f (J-4)).comp (OkA w W s q T))
theorem LG5 {f g:P} {h:B} {b n:ℕ} (z:K) (p:A)
 (dv:∀r y,h^(2*b)∣cf (reduce f n g) r y)
 (hl:IsCoprime (BG3 h z) (BG3 (head f) z)) (root:ABm (ZG f z) p=0):
 BG3 h z^(2*b)∣ABm (ZG g z) p:=by
 let l:=Icl z p
 have e:l f=0:=root
 have d:C (C (h^(2*b)))∣reduce f n g:=by
  rw[C_dvd_iff_dvd_coeff];intro r;rw[C_dvd_iff_dvd_coeff];exact dv r
 obtain ⟨u,hu⟩:=LHm f g n
 have t:=congrArg l hu
 rw[map_add,map_mul,map_pow,map_mul,e,zero_mul] at t
 have du:=map_dvd l d
 rw[show l (C (C (h^(2*b))))=BG3 _ _ from MtX ..,BG3,Polynomial.map_pow] at du
 rw[show l (C (C (head f)))=BG3 _ _ from MtX ..] at t
 apply (hl.pow (m:=2*b) (n:=n)).dvd_of_dvd_mul_left
 exact (dvd_add_right du).mp (t.symm ▸ dvd_zero _)
theorem SfK {I:Type*} [Fintype I] (x:I↪K) (p:A) (n:I->ℕ)
  (root:∀ i,(X-C (x i))^(n i)∣p) {f:P} {h:B} {z:K} {b:ℕ}
  (safe:Clear x f h z) (div:BG3 h z^(2*b)∣p)
  (load:p.natDegree<2*b*h.natDegree+∑ i,n i):p=0:=by
 obtain ⟨g,rfl⟩:=div
 by_cases e:g=0
 .rw[e,mul_zero]
 rw[natDegree_mul (pow_ne_zero _ safe.hn) e,natDegree_pow,safe.degree] at load
 have hg:g=0:=ueP.HC1 x _ n
  (fun i=>((safe.oD i).symm.pow).dvd_of_dvd_mul_left (root i)) (by omega)
 exact (e hg).elim
open udH
structure B1n (f g:P) (h:B) (b:ℕ):Prop where
 lift:∀ z:K,IsCoprime (BG3 h z) (BG3 (head f) z)->∀ p:A,ABm (ZG f z) p=0 ->
   BG3 h z^(2*b)∣ABm (ZG g z) p
theorem RA {f:P} {h:B} {w W s q T H b M N J D:ℕ}
 (hw:0<w) (hj:5<=J)
 (hs:f.natDegree=1) (hi:ADM f=0) (Kw:∀i,(f.coeff i).natDegree<=5)
 (hc:(f.coeff 1).natDegree=4) (ht:UT q f<=H)
 (hwf:AAE w f<=D+5*w) (gate:Gate f h H)
 (lm:W+(J-4)*D<2*M) (ln:T+(J-4)*H<N)
 (u:Bmd w W s q T->K) (ut:totalDegree (source q T u)<=J)
 (eu:Flz f h w W s q T H b M N J u=0):
 B1n f (source q T u) h b:=by
 constructor;intro z hl p hr
 rcases gate.top with e|e
 .simp[e,BG3]
 have hf:DQt f:=⟨hi,hs.le,e,fun i j hj=>coeff_eq_zero_of_natDegree_lt ((Kw i).trans_lt hj),hc.le⟩
 have hg:Cap (source q T u) (J-4+4):=by
  intro r y hy
  exact (upw.mp ut) r y (by omega)
 have UZ:batch h s b M N H (reduce f (J-4) (source q T u))=0:=by
  unfold Flz filterMap at eu
  rw[dif_pos hf] at eu
  exact eu
 obtain ⟨inv,sl,fw,fm⟩:=unI hw u
 exact LG5 z p (LIf hf (HW4 hwf ht) (HW4 fw fm) gate.ht gate.all sl hg inv lm ln UZ) hl hr
end
end ProximityPrize.SubmissionBinaryLower.uiU

import ProximityPrize.SubmissionBinaryLower.PartRank71
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4800000
set_option maxRecDepth 7400
namespace ProximityPrize.SubmissionBinaryLower.ucG.u57
open Polynomial ucw
open scoped Classical BigOperators
noncomputable section
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
variable {S:Source K} {p:K[X]}
private theorem JnG (u:ℕ) (lo:512<u) (hi:u<3200)
 (dv:256∣u) (nh:u≠1024) (ne:u≠2048):
 Function.Injective (fun z:Fin (1+1) × Fin (128+1) × Fin (0+1) × Fin (255+1)=>
   z.1.val*8192+z.2.1.val*u+z.2.2.1.val*0+z.2.2.2.val):=by
 have aux (i j i' j' x x':ℕ) (li:i<=1) (lxx:x<=255) (lx:x'<=255)
     (h:i*8192+j*u+x=i'*8192+j'*u+x') (li':i'<=1):j<=j':=by
   by_contra! neq
   obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le neq.le
   rw [hv,add_mul] at h
   have sm:v<=11:=by
     by_contra! KG
     have bound:12*768<=v*u:=Nat.mul_le_mul KG (by omega)
     omega
   have Qm:1<=v:=by omega
   interval_cases v<;>omega
 rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
 simp only [Nat.mul_zero,add_zero] at eq
 have jj:=aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq (by omega)
 have jj':=aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq.symm (by omega)
 rw [le_antisymm jj jj'] at eq
 ext<;>dsimp only<;>omega
private def IC7:uk4.CiG 6 2 AAZ:=
 ⟨[HE 16159883573197050522,HE 2523204786373641144],
  [HE 2822645208414217044,HE 15326909119535608888],by decide,by decide,by decide+kernel,by decide+kernel⟩
local notation "emb" => (algebraMap BF64 K)
local notation "Hi" => linear emb AAZ
local notation "Lo" => linear emb ABx
theorem SQn (f:Frame S 256 8192 Hi Lo p) (sep:S.U.Separable) (hi:S.U.natDegree<=2304):
 ∃ M:ℕ,Witness S M/\ (2*M<=S.U.natDegree+8 \/
   (768<=S.U.natDegree/\ S.e.natDegree=0/\ 256*M<=8768+129*S.U.natDegree)):=by
 have hd:(Hi).natDegree=8192:=udv emb AAZ 13 unA.1 unA.2
 have top:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 by_cases ep:0<S.e.natDegree
 .by_cases sm:S.U.natDegree<512
  .let M:=(24639+67*S.U.natDegree)/256
   have MG:Cut S M:=Frame.uv6 emb IC7 f hd ep 3 63 1 67 256 _
    (by decide) (by decide) (by omega) (by decide) (by decide) (by unfold M;omega) (by decide)
   exact ⟨M,f.witness MG,Or.inl (by unfold M;omega)⟩
  by_cases mid:S.U.natDegree<768
  .let M:=(24639+70*S.U.natDegree)/256
   have MG:Cut S M:=Frame.uv6 emb IC7 f hd ep 3 63 2 70 256 _
    (by decide) (by decide) (by omega) (by decide) (by decide) (by unfold M;omega) (by decide)
   exact ⟨M,f.witness MG,Or.inl (by unfold M;omega)⟩
  let M:=(24639+91*S.U.natDegree)/256
  have MG:Cut S M:=Frame.uv6 emb IC7 f hd ep 3 63 9 91 256 _
    (by decide) (by decide) (by omega) (by decide) (by decide) (by unfold M;omega) (by decide)
  exact ⟨M,f.witness MG,Or.inl (by unfold M;omega)⟩
 have ed:S.e.natDegree=0:=by omega
 by_cases h:S.U.natDegree=128
 .exact ⟨64,f.witness (ShF f ed h),Or.inl (by omega)⟩
 by_cases h2:S.U.natDegree=256
 .exact ⟨128,f.witness (ShG f ed h2),Or.inl (by omega)⟩
 by_cases h3:S.U.natDegree=512
 .exact ⟨256,f.witness (ShJ f ed h3),Or.inl (by omega)⟩
 have lo:768<=S.U.natDegree:=by omega
 let c:=S.U.natDegree/256
 have cc:max S.e.natDegree p.natDegree<=c:=by unfold c;omega
 have start:∃ M:ℕ,Witness S M/\M+64*c<S.U.natDegree:=by
  by_cases UZ:S.U.natDegree=2048
  .exact ⟨1112,f.witness (uAYm.X7 emb f ed UZ),by unfold c;omega⟩
  by_cases FRn:S.U.natDegree=1024
  .have w:=f.witness (uAYn.X7 emb f ed FRn)
   have step:=f.ujm sep hd w 4 171 130 256 553 (by omega) (by omega) (by decide)
    (by decide) (by decide) (by omega) (by decide)
   exact ⟨553,step,by unfold c;omega⟩
  have AQr:0+max 0 p.natDegree<=12:=by omega
  obtain ⟨u,v⟩:=f.Ag5 ed (T:=S.U.natDegree) (by omega) AQr
  have MG:Cut S ((8447+128*S.U.natDegree)/246):=by
   apply oD u v (flat S) 1 128 0 255 246 _ (by decide) (by rw[f.len];decide)
   .exact JnG _ (by omega) (by omega) (by omega) FRn UZ
   .omega
   .decide
  exact ⟨_,f.witness MG,by unfold c;omega⟩
 obtain ⟨M,u,vK⟩:=start
 let T:=(8768+129*S.U.natDegree)/256
 have v:=f.ujm sep hd u c (64*c) 129 256 T cc vK (by unfold T c;omega)
    (by decide) (by decide) (by unfold T c;omega) (by omega)
 exact ⟨T,v,Or.inr ⟨lo,ed,by unfold T;omega⟩⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.u57

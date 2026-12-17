import ProximityPrize.SubmissionBinaryLower.JointPeel51
import ProximityPrize.SubmissionBinaryLower.JointRank51
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6401Params B6444Field ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open Peel51
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "emb" => (algebraMap BF64 K)
variable {S:Source K} {p:K[X]}
noncomputable section

private theorem tail51 {r:K[X]} {k n:ℕ} (u:Head p n r) (e:n=2^k)
    (bad:¬Sparse p):¬Sparse r:=by
  intro sp
  apply bad
  intro i hi nz
  by_cases b:i=n
  · exact ⟨k,b.trans e⟩
  rw [←u.coeff _ b] at nz
  exact sp _ hi nz

private theorem small51 {r:K[X]} (bad:¬Sparse r):3≤r.natDegree:=by
  by_contra! t
  exact bad (sparse_small (by omega))

private theorem pow51 {v:K[X]} (pk:Packed S 0 0 0 v) (i:ℕ):
    Packed S 0 0 0 (v^i):=by simpa using pk.pow i

private theorem cubic7 (t:Frame S 512 4096 (linear emb high7) (linear emb low7) p)
    (ed:S.e.natDegree=0) (ys:S.U.natDegree=2048) (bad:¬Sparse p):
    Cut S ((S.U.natDegree+200)/2):=by
  have top:=t.top
  have jd:=t.jd
  obtain ⟨r,u,dr⟩:=peel (f:=p) (n:=4) (by omega) (by decide)
  have br:=small51 (tail51 (k:=2) u rfl bad)
  obtain ⟨v,b,dv,_⟩:=lower (j:=9) t ed (linear_degree_le emb low7 8 (by decide)) u (by omega)
  obtain ⟨w,_,a,dw,_,_⟩:=upper (n:=1024) (m:=10) t ed (sparse_linear emb high7)
    (by omega) (by decide) rfl rfl
  obtain ⟨pj,pu⟩:=setup t ed (by omega)
  obtain ⟨c,nc,pk⟩:=cancel a (b.twist 1) (by omega) (by rw [natDegree_pow];omega)
    (by rw [natDegree_pow];omega) pj (pow51 pu _)
  have deg:=larger (r:=w) (s:=v^(2^1)) (nc (by omega)) (by rw [natDegree_pow];omega)
  rw [natDegree_pow] at deg
  exact pay t (by decide) pk pu (by omega) (by omega)

private theorem cubic6 (t:Frame S 256 8192 (linear emb high6) (linear emb low6) p)
    (ed:S.e.natDegree=0) (ys:S.U.natDegree=1024) (bad:¬Sparse p):
    Cut S ((S.U.natDegree+400)/2):=by
  have top:=t.top
  have jd:=t.jd
  obtain ⟨r,u,dr⟩:=peel (f:=p) (n:=4) (by omega) (by decide)
  have br:=small51 (tail51 (k:=2) u rfl bad)
  obtain ⟨v,b,dv,nxt⟩:=lower (j:=8) t ed (linear_degree_le emb low6 7 (by decide)) u (by omega)
  obtain ⟨w,_,a,dw,_,_⟩:=upper (n:=2048) (m:=11) t ed (sparse_linear emb high6)
    (by omega) (by decide) rfl rfl
  obtain ⟨pj,pu⟩:=setup t ed (by omega)
  obtain ⟨c,nc,pk⟩:=cancel a (b.twist 3) (by omega) (by rw [natDegree_pow];omega)
    (by rw [natDegree_pow];omega) pj (pow51 pu _)
  have deg:=larger (r:=w) (s:=v^(2^3)) (nc (by omega)) (by rw [natDegree_pow];omega)
  rw [natDegree_pow] at deg
  obtain ⟨r',u',dr'⟩:=peel (f:=r) (n:=3) (by omega) (by decide)
  obtain ⟨v',b',dv',_⟩:=nxt 3 r' u'
  obtain ⟨q,fq,dq⟩:=b.cube ys (by omega) (by omega)
  have lo: (w+C c*v'^(2^3)).natDegree≤4096:=(natDegree_add_le _ _).trans
    (max_le (by omega) ((natDegree_C_mul_le _ _).trans (by rw [natDegree_pow];omega)))
  obtain ⟨d,nd,pay'⟩:=cancel ((Head.id w _).add ((b'.twist 3).scale c)) (fq.twist 1)
    (by omega) (by rw [natDegree_pow];omega) (by rw [natDegree_pow,natDegree_pow];omega)
    pk (pow51 (pow51 pu _) _)
  have cap:=larger (r:=w+C c*v'^(2^3)) (s:=q^(2^1)) (nd (by omega)) (by rw [natDegree_pow];omega)
  rw [natDegree_pow] at cap
  exact pay t (by decide) pay' pu (by omega) (by omega)

private theorem octic6 (t:Frame S 256 8192 (linear emb high6) (linear emb low6) p)
    (ed:S.e.natDegree=0) (ys:S.U.natDegree=2048) (bad:¬Sparse p):
    Cut S ((S.U.natDegree+400)/2):=by
  have top:=t.top
  have jd:=t.jd
  obtain ⟨r,u,dr⟩:=peel (f:=p) (n:=8) (by omega) (by decide)
  have ns:=tail51 (k:=3) u rfl bad
  have br:=small51 ns
  obtain ⟨v,b,dv,nxt⟩:=lower (j:=8) t ed (linear_degree_le emb low6 7 (by decide)) u (by omega)
  obtain ⟨w,w',a,dw,a',dw'⟩:=upper (n:=2048) (m:=11) t ed (sparse_linear emb high6)
    (by omega) (by decide) rfl rfl
  obtain ⟨pj,pu⟩:=setup t ed (by omega)
  obtain ⟨c,nc,pk⟩:=cancel a (b.twist 2) (by omega) (by rw [natDegree_pow];omega)
    (by rw [natDegree_pow];omega) pj (pow51 pu _)
  have cn:=nc (by omega)
  by_cases bot:r.natDegree≤4
  · obtain ⟨r',u',dr'⟩:=peel bot (by decide)
    have br':=small51 (tail51 (k:=2) u' rfl ns)
    obtain ⟨v',b',_,e'⟩:=nxt 4 r' u'
    have eq:=e' (by omega)
    have cap:=larger (r:=w') (s:=v'^(2^2)) cn (by rw [natDegree_pow];omega)
    rw [natDegree_pow] at cap
    obtain ⟨d,_,pay'⟩:=cancel (a'.add ((b'.twist 2).scale c)) (b.twist 1)
      (by omega) (by rw [natDegree_pow];omega) (by rw [natDegree_pow];omega) pk (pow51 pu _)
    have res:(w'+C c*v'^(2^2)+C d*v^(2^1)).natDegree=3072:=by
      rw [natDegree_add_eq_left_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt
        (by rw [natDegree_pow];omega))]
      omega
    exact pay t (by decide) pay' pu (by omega) (by omega)
  have deg:=larger (r:=w) (s:=v^(2^2)) cn (by rw [natDegree_pow];omega)
  rw [natDegree_pow] at deg
  by_cases six:r.natDegree=6
  · obtain ⟨r',u',dr'⟩:=peel (f:=r) (n:=6) six.le (by decide)
    obtain ⟨v',b',dv',_⟩:=nxt 6 r' u'
    obtain ⟨q,fq,dq⟩:=b.cube ys (by omega) (by omega)
    have lo: (w+C c*v'^(2^2)).natDegree≤5120:=(natDegree_add_le _ _).trans
      (max_le (by omega) ((natDegree_C_mul_le _ _).trans (by rw [natDegree_pow];omega)))
    obtain ⟨d,nd,pay'⟩:=cancel ((Head.id w _).add ((b'.twist 2).scale c)) fq
      (by omega) (by omega) (by rw [natDegree_pow];omega) pk (pow51 pu _)
    have cap:=larger (r:=w+C c*v'^(2^2)) (s:=q) (nd (by omega)) (by omega)
    exact pay t (by decide) pay' pu (by omega) (by omega)
  exact pay t (by decide) pk pu (by omega) (by omega)

theorem bot6 (f:Frame S 256 8192 (linear emb high6) (linear emb low6) p)
    (ed:S.e.natDegree=0) (ys:S.U.natDegree=512 ∨ S.U.natDegree=1024 ∨ S.U.natDegree=2048):
    Witness S ((S.U.natDegree+400)/2):=by
  by_cases sp:Sparse p
  · exact bot6sp f ed ys sp
  apply f.witness
  rcases ys with y|y|y
  · have:=f.top
    exact False.elim (sp (sparse_small (by omega)))
  · exact cubic6 f ed y sp
  exact octic6 f ed y sp

theorem bot7 (f:Frame S 512 4096 (linear emb high7) (linear emb low7) p)
    (ed:S.e.natDegree=0) (ys:S.U.natDegree=256 ∨ S.U.natDegree=512 ∨ S.U.natDegree=1024 ∨ S.U.natDegree=2048):
    Witness S ((S.U.natDegree+200)/2):=by
  by_cases sp:Sparse p
  · exact bot7sp f ed ys sp
  have:=f.top
  exact f.witness (cubic7 f ed (by have:=small51 sp;omega) sp)

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet

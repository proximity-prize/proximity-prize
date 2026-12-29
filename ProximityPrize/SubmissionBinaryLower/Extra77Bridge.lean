import ProximityPrize.SubmissionBinaryLower.G5PackedRows77
import ProximityPrize.SubmissionBinaryLower.G5Work77Bridge
import ProximityPrize.SubmissionBinaryLower.G5Gates77Bridge
import ProximityPrize.SubmissionBinaryLower.G2Ledger77
import ProximityPrize.SubmissionBinaryLower.G3Ledger77
import ProximityPrize.SubmissionBinaryLower.G4Ledger77
import ProximityPrize.SubmissionBinaryLower.G34JetRules77
import ProximityPrize.SubmissionBinaryLower.P6Gates77
import ProximityPrize.SubmissionBinaryLower.Work77Adapter
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
import ProximityPrize.SubmissionBinaryLower.LateTerminalMove71
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 15000000
set_option maxRecDepth 18000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Extra77Bridge
open uga uga.Frame FQ RationalRows ucl ube ube.ubf
open ucn ubl ubi ubY ubY.ubN uby ubQ ubQ.ub2
theorem mkExtra77 {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ}
 (gate:StableGuard63 x z)
 :
 Extra77 x z ee db dt du ix sl back boost where
 wall32:=fun _ _ _ b => b.joint32_g5 rfl
 wall64:=fun _ _ _ b => b.joint64_35 rfl
 G504:=g5NeedG504_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,0,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77
 G0:=g5NeedG0_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,z,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77
 G35:=by
  intro bad
  let q:wb9:=⟨0,0,0,0,0,db,dt,0,0,ix,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,0,(x 4),(x 5),(x 6),0,0,0⟩
  exact (uga.Frame.g3badspan q bad).2
 G38:=by
  intro j l g jn jt jo ln lm gn gm w77
  let q:wb9:=⟨0,back,boost,0,0,db,dt,du,g,ix,j,0,l,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,0,(x 4),(x 5),(x 6),0,0,0⟩
  exact g5ofW77_gG2center21 q w77
 G43:=by
  intro j l g jn jt jo ln lm gn gm w77
  let q:wb9:=⟨0,back,boost,0,0,db,dt,du,g,ix,j,0,l,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,z,(x 4),(x 5),(x 6),0,0,0⟩
  exact ⟨g5ofW77_gG2center18 q w77,⟨g5ofW77_gG2phi1410 q w77,g5ofG77_gG2tightgaterv10p0f1k24 q gate.g77⟩⟩
 G1329:=g5NeedG1329_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,0,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77
 G1393:=g5NeedG1393_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,z,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77
 G1399:=g5NeedG1399_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,0,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77
 G50:=by
  intro bad
  let q:wb9:=⟨0,0,0,0,0,db,dt,0,0,ix,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,z,(x 4),(x 5),(x 6),0,0,0⟩
  exact ⟨(uga.Frame.g3badspan q bad).2,g5ofG77_gG2sweep14d30 q gate.g77⟩
 G55:=by
  intro bad
  let q:wb9:=⟨0,0,0,0,0,db,dt,0,0,ix,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,z,(x 4),(x 5),(x 6),0,0,0⟩
  exact ⟨(uga.Frame.g3badspan q bad).2,⟨g5ofG77_gG2evolvev4p0f1k16 q gate.g77,g5ofG77_gG2tightgaterv10p0f1k24 q gate.g77⟩⟩
 G634:=g5NeedG634_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,z,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77
 G63:=by
  intro j l g jn jt jo ln lm gn gm w77
  let q:wb9:=⟨0,back,boost,0,0,db,dt,du,g,ix,j,0,l,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,0,(x 4),(x 5),(x 6),0,0,0⟩
  exact ⟨⟨g5ofW77_g5D82 q w77,g5ofW77_gG2center16 q w77⟩,⟨g5ofW77_gG2center18 q w77,g5ofW77_gG2center19 q w77⟩⟩
 G60:=by
  intro bad
  let q:wb9:=⟨0,0,0,0,0,db,dt,0,0,ix,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,0,(x 4),(x 5),(x 6),0,0,0⟩
  exact (uga.Frame.g3badspan q bad).2
 G761:=g5NeedG761_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,z,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77
 G789:=g5NeedG789_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,z,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77
 G1441:=g5NeedG1441_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,0,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77
 G165:=by
  intro j l g jn jt jo ln lm gn gm w77
  let q:wb9:=⟨0,back,boost,0,0,db,dt,du,g,ix,j,0,l,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,0,(x 4),(x 5),(x 6),0,0,0⟩
  exact ⟨g5ofW77_gG2phi1110 q w77,⟨g5ofW77_gG2phi1710 q w77,g5ofW77_gG2phi2010 q w77⟩⟩
 G829:=g5NeedG829_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,z,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77
 G212:=by
  intro joint cr xr sr mix band j l g jn jt jo ln lm gn gm w77 JB jf js pay sign
  let q:wb9:=⟨0,back,boost,0,0,db,dt,du,g,ix,j,0,l,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,0,(x 4),(x 5),(x 6),0,0,0⟩
  exact ⟨g5ofW77_gG2phi1410 q w77,⟨g5ofW77_gG2phi1710 q w77,g5ofW77_gG2phi2010 q w77⟩⟩
 G214:=by
  intro joint cr xr sr mix band j l g jn jt jo ln lm gn gm w77 JB jf js pay sign
  let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,0,l,0,0,sr,0,(x 1),(x 10),0,0,0,(x 14),(x 15),0,(x 17),(x 18),(x 19),0,0,0,(x 4),(x 5),(x 6),0,0,0⟩
  have hj4g128x0:holds (coords q) j4g128x0:=by
   have h:=G34JetRules77.j4g128x0_of_ule (x:=x) (z:=z) (db:=db) (dt:=dt) (du:=du) (back:=back) (boost:=boost) (joint:=joint) (cr:=cr) (xr:=xr) (sr:=sr) (mix:=mix) (JB:=JB) pay
   change (939206091392)+((-142592)*q.back+((-142592)*q.boost+((-104043)*q.cr+((2892288)*q.db+((8595968)*q.dt+((2872064)*q.du+((-107168)*q.sr+((80178)*q.x10+((-180580)*q.x14+((-160356)*q.x15+((-3032420)*q.x17+((895677)*q.x18+((-3607385)*q.x19+((-3157248)*q.x4))))))))))))))<=0
   dsimp only [q]
   linear_combination h
  exact ⟨⟨⟨⟨g5ofW77_g5D62 q w77,g5ofW77_g5D63 q w77⟩,⟨g5ofW77_g5D84 q w77,⟨g5ofW77_g5D85 q w77,g5ofW77_g5D87 q w77⟩⟩⟩,⟨⟨g5ofW77_g5D89 q w77,⟨g5ofW77_g5D94 q w77,g5ofW77_g5D96 q w77⟩⟩,⟨g5ofW77_gG2center13 q w77,⟨g5ofW77_gG2center14 q w77,g5ofW77_gG2center15 q w77⟩⟩⟩⟩,⟨⟨⟨g5ofW77_gG2center16 q w77,g5ofW77_gG2center20 q w77⟩,⟨g5ofW77_gG2center21 q w77,⟨g5ofW77_gG2center6 q w77,g5ofW77_gG2center9 q w77⟩⟩⟩,⟨⟨g5ofG77_any_gG2evolvev8p1f1k60 q gate.g77,⟨g5ofW77_gG2phi1110 q w77,g5ofW77_gG2phi1410 q w77⟩⟩,⟨g5ofW77_gG2phi1710 q w77,⟨g5ofG77_any_gG2sweep41d60 q gate.g77,hj4g128x0⟩⟩⟩⟩⟩
 G215:=by
  intro joint cr xr sr mix band j l g jn jt jo ln lm gn gm w77 JB jf js pay
  obtain ⟨cash,lo,hi,cap,je,_,mw,_,shape,c128⟩:=js
  norm_num at lo
  refine ⟨cash,lo,hi,?_,?_,?_,shape rfl,?_⟩
  ·linear_combination je rfl
  ·linear_combination cap
  ·linear_combination mw rfl
  intro sign
  have c:=c128 rfl
  let q:wb9:=⟨0,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,0,0,sr,0,(x 1),(x 10),0,0,0,(x 14),(x 15),0,(x 17),(x 18),(x 19),0,0,0,(x 4),(x 5),(x 6),0,0,0⟩
  have h65:seen (coords q) g5D65:=by
   rcases c.1 with h|h|h
   ·exact (Or.inl (by change (-5632)+(q.x15+((-2)*q.x18))<=0;dsimp only [q];linear_combination h))
   ·exact (Or.inr (Or.inl (by change (6656)+((-1)*q.x15+((2)*q.x18))<=0;dsimp only [q];linear_combination h)))
   ·exact (Or.inr (Or.inr (by change (1024)+((-1)*q.cash)<=0;dsimp only [q];linear_combination h)))
  have h66:seen (coords q) g5D66:=by
   rcases c.2 with h|h
   ·exact (Or.inl (by change (-256)+(q.x15+((-2)*q.x18))<=0;dsimp only [q];linear_combination h))
   ·exact (Or.inr (by change (512)+((-1)*q.cash)<=0;dsimp only [q];linear_combination h))
  have hg3joint128_0:holds (coords q) g3joint128_0:=by
   have h:=G34JetRules77.g3joint128_0_of_ule (x:=x) (z:=z) (db:=db) (dt:=dt) (du:=du) (back:=back) (boost:=boost) (joint:=joint) (cr:=cr) (xr:=xr) (sr:=sr) (mix:=mix) (JB:=JB) pay
   change (618152471808)+((-99514)*q.back+((-99514)*q.boost+((-78718)*q.cr+((1865890)*q.db+((5597670)*q.dt+((1865890)*q.du+((-71914)*q.sr+((67055)*q.x10+((-134110)*q.x14+((-2000000)*q.x15+((-2000000)*q.x17+((589504)*q.x18+((1410496)*q.x19+((-1865890)*q.x4))))))))))))))<=0
   dsimp only [q]
   linear_combination h
  have hg3smooth128_1:holds (coords q) g3smooth128_1:=by
   have h:=G34JetRules77.g3smooth128_1_of_ule (x:=x) (z:=z) (db:=db) (dt:=dt) (du:=du) (back:=back) (boost:=boost) (joint:=joint) (cr:=cr) (xr:=xr) (sr:=sr) (mix:=mix) (JB:=JB) pay
   change (-1048576)+(q.cr+((256)*q.joint+((-1)*q.x18+(q.x19))))<=0
   dsimp only [q]
   linear_combination h
  have hj4g128x0:holds (coords q) j4g128x0:=by
   have h:=G34JetRules77.j4g128x0_of_ule (x:=x) (z:=z) (db:=db) (dt:=dt) (du:=du) (back:=back) (boost:=boost) (joint:=joint) (cr:=cr) (xr:=xr) (sr:=sr) (mix:=mix) (JB:=JB) pay
   change (939206091392)+((-142592)*q.back+((-142592)*q.boost+((-104043)*q.cr+((2892288)*q.db+((8595968)*q.dt+((2872064)*q.du+((-107168)*q.sr+((80178)*q.x10+((-180580)*q.x14+((-160356)*q.x15+((-3032420)*q.x17+((895677)*q.x18+((-3607385)*q.x19+((-3157248)*q.x4))))))))))))))<=0
   dsimp only [q]
   linear_combination h
  exact ⟨⟨⟨⟨⟨g5ofW77_g5D55 q w77,g5ofW77_g5D56 q w77⟩,⟨g5ofW77_g5D57 q w77,⟨g5ofW77_g5D58 q w77,g5ofW77_g5D59 q w77⟩⟩⟩,⟨⟨g5ofW77_g5D60 q w77,g5ofW77_g5D61 q w77⟩,⟨h65,⟨h66,g5ofW77_g5D70 q w77⟩⟩⟩⟩,⟨⟨⟨g5ofW77_g5D71 q w77,g5ofW77_g5D72 q w77⟩,⟨g5ofW77_g5D73 q w77,⟨g5ofW77_g5D74 q w77,g5ofW77_g5D75 q w77⟩⟩⟩,⟨⟨g5ofW77_g5D86 q w77,g5ofW77_g5D87 q w77⟩,⟨g5ofW77_g5D88 q w77,⟨g5ofW77_g5D95 q w77,g5ofW77_g5D96 q w77⟩⟩⟩⟩⟩,⟨⟨⟨⟨g5ofW77_g5D97 q w77,g5ofW77_g5D101 q w77⟩,⟨hg3joint128_0,⟨hg3smooth128_1,g5ofW77_gG2center10 q w77⟩⟩⟩,⟨⟨g5ofW77_gG2center11 q w77,g5ofW77_gG2center13 q w77⟩,⟨g5ofW77_gG2center14 q w77,⟨g5ofW77_gG2center15 q w77,g5ofW77_gG2center16 q w77⟩⟩⟩⟩,⟨⟨⟨g5ofW77_gG2center17 q w77,g5ofW77_gG2center18 q w77⟩,⟨g5ofW77_gG2center19 q w77,⟨g5ofW77_gG2center21 q w77,g5ofW77_gG2center22 q w77⟩⟩⟩,⟨⟨g5ofW77_gG2center9 q w77,⟨g5ofG77_any_gG2evolvev8p1f1k60 q gate.g77,g5ofW77_gG2phi1110 q w77⟩⟩,⟨g5ofW77_gG2phi1410 q w77,⟨g5ofG77_any_gG2sweep41d60 q gate.g77,hj4g128x0⟩⟩⟩⟩⟩⟩
 G213:=by
  intro joint cr xr sr mix band j l g jn jt jo ln lm gn gm w77 JB jf js pay sign
  let q:wb9:=⟨0,back,boost,0,0,db,dt,du,g,ix,j,0,l,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,0,(x 4),(x 5),(x 6),0,0,0⟩
  exact ⟨⟨⟨g5ofW77_g5D86 q w77,g5ofW77_g5D107 q w77⟩,⟨g5ofW77_gG2center12 q w77,⟨g5ofW77_gG2center16 q w77,g5ofW77_gG2center17 q w77⟩⟩⟩,⟨⟨g5ofW77_gG2center19 q w77,⟨g5ofW77_gG2center20 q w77,g5ofW77_gG2center6 q w77⟩⟩,⟨g5ofW77_gG2phi1410 q w77,⟨g5ofW77_gG2phi1710 q w77,g5ofW77_gG2phi2010 q w77⟩⟩⟩⟩
 G941:=g5NeedG941_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,0,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77
 G955:=g5NeedG955_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,z,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77
 G1027:=g5NeedG1027_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,z,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77
 G1041:=g5NeedG1041_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,0,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77
 G298:=by
  intro j l g jn jt jo ln lm gn gm w77
  let q:wb9:=⟨0,back,boost,0,0,db,dt,du,g,ix,j,0,l,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,0,(x 4),(x 5),(x 6),0,0,0⟩
  exact ⟨⟨g5ofW77_g5D92 q w77,g5ofW77_gG2phi1410 q w77⟩,⟨g5ofW77_gG2phi1710 q w77,⟨g5ofW77_gG2phi2010 q w77,g5ofW77_gG2phi2210 q w77⟩⟩⟩
 G1112:=g5NeedG1112_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,z,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77
 G357:=by
  intro j l g jn jt jo ln lm gn gm w77
  let q:wb9:=⟨0,back,boost,0,0,db,dt,du,g,ix,j,0,l,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,0,(x 4),(x 5),(x 6),0,0,0⟩
  exact g5ofW77_gG2phi2210 q w77
 G373:=by
  intro j l g jn jt jo ln lm gn gm w77
  let q:wb9:=⟨0,back,boost,0,0,db,dt,du,g,ix,j,0,l,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,0,(x 4),(x 5),(x 6),0,0,0⟩
  exact g5ofW77_gG2phi1110 q w77
 G386:=by
  intro joint cr xr sr mix band j l g jn jt jo ln lm gn gm w77 JB jf js pay sign
  let q:wb9:=⟨JB,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,0,sr,0,(x 1),(x 10),0,0,0,(x 14),(x 15),0,(x 17),(x 18),(x 19),0,0,z,(x 4),(x 5),(x 6),(x 8),0,0⟩
  have hg3joint64_2:holds (coords q) g3joint64_2:=by
   have h:=G34JetRules77.g3joint64_2_of_ule (x:=x) (z:=z) (db:=db) (dt:=dt) (du:=du) (back:=back) (boost:=boost) (joint:=joint) (cr:=cr) (xr:=xr) (sr:=sr) (mix:=mix) (JB:=JB) pay
   change (13308643008)+((-1568)*q.back+((-1568)*q.boost+((-1405)*q.cr+((53824)*q.db+((116544)*q.dt+((42592)*q.du+((-11232)*q.joint+((-1322)*q.sr+((-2511)*q.x10+((-6210)*q.x14+((5022)*q.x15+((-37570)*q.x17+((12692)*q.x18+((-60306)*q.x19+((-11232)*q.x4)))))))))))))))<=0
   dsimp only [q]
   linear_combination h
  have hg3joint64_3:holds (coords q) g3joint64_3:=by
   have h:=G34JetRules77.g3joint64_3_of_ule (x:=x) (z:=z) (db:=db) (dt:=dt) (du:=du) (back:=back) (boost:=boost) (joint:=joint) (cr:=cr) (xr:=xr) (sr:=sr) (mix:=mix) (JB:=JB) pay
   change (138750797312)+((-392)*q.JB+((-44928)*q.back+((-44928)*q.boost+((-51306)*q.cr+((416256)*q.db+((1248768)*q.dt+((416256)*q.du+((-19662)*q.sr+((40708)*q.x10+((-81416)*q.x14+((-81416)*q.x15+((-497672)*q.x17+((132323)*q.x18+((-467163)*q.x19+((10560)*q.x27+((-10560)*q.x8))))))))))))))))<=0
   dsimp only [q]
   linear_combination h
  have hg3smooth64_6:holds (coords q) g3smooth64_6:=by
   have h:=G34JetRules77.g3smooth64_6_of_ule (x:=x) (z:=z) (db:=db) (dt:=dt) (du:=du) (back:=back) (boost:=boost) (joint:=joint) (cr:=cr) (xr:=xr) (sr:=sr) (mix:=mix) (JB:=JB) pay
   change (9451907648)+((-227)*q.JB+((-1387)*q.cr+((55744)*q.db+((69952)*q.dt+((31424)*q.du+((-62848)*q.joint+((-552)*q.sr+((-7446)*q.x10+((-9428)*q.x14+((14892)*q.x15+((-16532)*q.x17+((9014)*q.x18+((-55330)*q.x19+((-24320)*q.x4+((62848)*q.x6)))))))))))))))<=0
   dsimp only [q]
   linear_combination h
  have hj4g64x2:holds (coords q) j4g64x2:=by
   have h:=G34JetRules77.j4g64x2_of_ule (x:=x) (z:=z) (db:=db) (dt:=dt) (du:=du) (back:=back) (boost:=boost) (joint:=joint) (cr:=cr) (xr:=xr) (sr:=sr) (mix:=mix) (JB:=JB) pay
   change (50928646208)+((-2042)*q.JB+((-9600)*q.back+((-9600)*q.boost+((-14202)*q.cr+((150144)*q.db+((450432)*q.dt+((150144)*q.du+((-233088)*q.joint+((-5562)*q.sr+((8254)*q.x10+((-16508)*q.x14+((-16508)*q.x15+((-166652)*q.x17+((48569)*q.x18+((-182205)*q.x19+((-364800)*q.x4+((-364800)*q.x5)))))))))))))))))<=0
   dsimp only [q]
   linear_combination h
  exact ⟨⟨⟨⟨g5ofW77_g5D54 q w77,g5ofW77_g5D67 q w77⟩,⟨g5ofW77_g5D69 q w77,⟨g5ofW77_g5D83 q w77,g5ofW77_g5D98 q w77⟩⟩⟩,⟨⟨g5ofW77_g5D100 q w77,⟨g5ofW77_g5D104 q w77,hg3joint64_2⟩⟩,⟨hg3joint64_3,⟨hg3smooth64_6,g5ofW77_gG2center10 q w77⟩⟩⟩⟩,⟨⟨⟨g5ofW77_gG2center11 q w77,⟨g5ofW77_gG2center12 q w77,g5ofW77_gG2center13 q w77⟩⟩,⟨g5ofW77_gG2center14 q w77,⟨g5ofW77_gG2center5 q w77,g5ofW77_gG2center6 q w77⟩⟩⟩,⟨⟨g5ofG77_any_gG2evolvev1p1f1k50 q gate.g77,⟨g5ofW77_gG2phi1110 q w77,g5ofG77_gG2sweep34d85 q gate.g77⟩⟩,⟨g5ofG77_any_gG2sweep45d20 q gate.g77,⟨g5ofG77_gG2tightgater34d110 q gate.g77,hj4g64x2⟩⟩⟩⟩⟩
 G387:=by
  intro joint cr xr sr mix band j l g jn jt jo ln lm gn gm w77 JB jf js pay sign
  let q:wb9:=⟨JB,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,0,sr,0,(x 1),(x 10),0,0,0,(x 14),(x 15),0,(x 17),(x 18),(x 19),0,0,z,(x 4),(x 5),(x 6),(x 8),0,0⟩
  have hg3joint64_2:holds (coords q) g3joint64_2:=by
   have h:=G34JetRules77.g3joint64_2_of_ule (x:=x) (z:=z) (db:=db) (dt:=dt) (du:=du) (back:=back) (boost:=boost) (joint:=joint) (cr:=cr) (xr:=xr) (sr:=sr) (mix:=mix) (JB:=JB) pay
   change (13308643008)+((-1568)*q.back+((-1568)*q.boost+((-1405)*q.cr+((53824)*q.db+((116544)*q.dt+((42592)*q.du+((-11232)*q.joint+((-1322)*q.sr+((-2511)*q.x10+((-6210)*q.x14+((5022)*q.x15+((-37570)*q.x17+((12692)*q.x18+((-60306)*q.x19+((-11232)*q.x4)))))))))))))))<=0
   dsimp only [q]
   linear_combination h
  have hg3joint64_3:holds (coords q) g3joint64_3:=by
   have h:=G34JetRules77.g3joint64_3_of_ule (x:=x) (z:=z) (db:=db) (dt:=dt) (du:=du) (back:=back) (boost:=boost) (joint:=joint) (cr:=cr) (xr:=xr) (sr:=sr) (mix:=mix) (JB:=JB) pay
   change (138750797312)+((-392)*q.JB+((-44928)*q.back+((-44928)*q.boost+((-51306)*q.cr+((416256)*q.db+((1248768)*q.dt+((416256)*q.du+((-19662)*q.sr+((40708)*q.x10+((-81416)*q.x14+((-81416)*q.x15+((-497672)*q.x17+((132323)*q.x18+((-467163)*q.x19+((10560)*q.x27+((-10560)*q.x8))))))))))))))))<=0
   dsimp only [q]
   linear_combination h
  have hg3smooth64_6:holds (coords q) g3smooth64_6:=by
   have h:=G34JetRules77.g3smooth64_6_of_ule (x:=x) (z:=z) (db:=db) (dt:=dt) (du:=du) (back:=back) (boost:=boost) (joint:=joint) (cr:=cr) (xr:=xr) (sr:=sr) (mix:=mix) (JB:=JB) pay
   change (9451907648)+((-227)*q.JB+((-1387)*q.cr+((55744)*q.db+((69952)*q.dt+((31424)*q.du+((-62848)*q.joint+((-552)*q.sr+((-7446)*q.x10+((-9428)*q.x14+((14892)*q.x15+((-16532)*q.x17+((9014)*q.x18+((-55330)*q.x19+((-24320)*q.x4+((62848)*q.x6)))))))))))))))<=0
   dsimp only [q]
   linear_combination h
  have hj4g64x2:holds (coords q) j4g64x2:=by
   have h:=G34JetRules77.j4g64x2_of_ule (x:=x) (z:=z) (db:=db) (dt:=dt) (du:=du) (back:=back) (boost:=boost) (joint:=joint) (cr:=cr) (xr:=xr) (sr:=sr) (mix:=mix) (JB:=JB) pay
   change (50928646208)+((-2042)*q.JB+((-9600)*q.back+((-9600)*q.boost+((-14202)*q.cr+((150144)*q.db+((450432)*q.dt+((150144)*q.du+((-233088)*q.joint+((-5562)*q.sr+((8254)*q.x10+((-16508)*q.x14+((-16508)*q.x15+((-166652)*q.x17+((48569)*q.x18+((-182205)*q.x19+((-364800)*q.x4+((-364800)*q.x5)))))))))))))))))<=0
   dsimp only [q]
   linear_combination h
  exact ⟨⟨⟨⟨g5ofW77_g5D53 q w77,g5ofW77_g5D64 q w77⟩,⟨g5ofW77_g5D69 q w77,g5ofW77_g5D81 q w77⟩⟩,⟨⟨g5ofW77_g5D82 q w77,⟨g5ofW77_g5D99 q w77,g5ofW77_g5D102 q w77⟩⟩,⟨g5ofW77_g5D103 q w77,⟨hg3joint64_2,hg3joint64_3⟩⟩⟩⟩,⟨⟨⟨hg3smooth64_6,g5ofW77_gG2center10 q w77⟩,⟨g5ofW77_gG2center12 q w77,⟨g5ofW77_gG2center13 q w77,g5ofW77_gG2center14 q w77⟩⟩⟩,⟨⟨g5ofW77_gG2center6 q w77,⟨g5ofW77_gG2center8 q w77,g5ofG77_any_gG2evolvev1p1f1k50 q gate.g77⟩⟩,⟨g5ofG77_any_gG2evolvev8p1f1k60 q gate.g77,⟨g5ofG77_gG2tightgater35d45 q gate.g77,hj4g64x2⟩⟩⟩⟩⟩
 G1269:=g5NeedG1269_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,z,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77
 G398:=by
  intro bad
  let q:wb9:=⟨0,0,0,0,0,db,dt,0,0,ix,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,0,(x 4),(x 5),(x 6),0,0,0⟩
  exact (uga.Frame.g3badspan q bad).2
 G414:=by
  intro j l g jn jt jo ln lm gn gm w77
  let q:wb9:=⟨0,back,boost,0,0,db,dt,du,g,ix,j,0,l,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,0,(x 4),(x 5),(x 6),0,0,0⟩
  exact ⟨⟨g5ofW77_g5D90 q w77,⟨g5ofW77_g5D91 q w77,g5ofW77_g5D93 q w77⟩⟩,⟨⟨g5ofW77_gG2phi1110 q w77,g5ofW77_gG2phi1410 q w77⟩,⟨g5ofW77_gG2phi1710 q w77,g5ofW77_gG2phi2010 q w77⟩⟩⟩
end ProximityPrize.SubmissionBinaryLower.Extra77Bridge

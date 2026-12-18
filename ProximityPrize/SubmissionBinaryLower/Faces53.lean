import ProximityPrize.SubmissionBinaryLower.Base53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 8000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
structure Alone53 (x:ℕ→ℚ) (db dt du ix back:ℚ) : Prop where
 f4:1000000000*x 1+16366398*back+3902825765*db≤298638707906423+4109276388*x 4+4002858066*x 5+1206446230*x 6+9050828661*dt+1016804552*du+7902825766*ix
structure Bulk53 (x:ℕ→ℚ) (db dt du ix back:ℚ) : Prop where
 f3:1000000000*x 1+5194116*back+2101050800*x 4+1275832892*x 5≤302014539168095+1202565291*x 6+1419570611*db+1846569027*dt+322697810*du+1377633286*ix
structure Both53 (x:ℕ→ℚ) (db dt du ix back:ℚ) : Prop where
 f4:1000000000*x 1+5194116*back+2101050800*x 4+1275832892*x 5≤302030189224883+1202565291*x 6+1419570611*db+1846569027*dt+322697810*du+1377633286*ix
 f13:1000000000*x 1+6549220*back+2292089254*x 4+1268663561*x 5≤301605079222987+1203052853*x 6+2166232813*db+3407631414*dt+409898364*du+2197392504*ix
structure Soft53 (x:ℕ→ℚ) (db dt du ix back:ℚ) : Prop where
 f27:1000000000*x 1+4870588*back+2055440782*x 4+1276465712*x 5+1161468506*db≤302158257503445+1202522255*x 6+1766680526*dt+315000815*du+1305275005*ix
structure Faces53 (x:ℕ→ℚ) (db dt du ix back:ℚ) : Prop where
 f0:1000000000*x 1+16366398*back≤298638707906423+4109276388*x 4+4002858066*x 5+1206446230*x 6+7575497787*db+9050828661*dt+1016804552*du+7902825766*ix
 f1:1000000000*x 1+16366398*back+1218765815*x 5≤298638707906423+4109276388*x 4+1206446230*x 6+7575497787*db+14272452542*dt+1016804552*du+7902825766*ix
 f9:1000000000*x 1+4757012*back+2039429175*x 4+1278065583*x 5≤302126044189423+1202413453*x 6+2201873166*db+1644156093*dt+295541590*du+1240092673*ix
 f13:1000000000*x 1+6549220*back+2292089254*x 4+462818886*x 5≤301605079222987+1203052853*x 6+2166232813*db+2787566933*dt+409898364*du+2268657278*ix
 f15:1000000000*x 1+6502964*back+2285568269*x 4+483859849*x 5≤301601578649856+1203056310*x 6+2185042342*db+2758056276*dt+410516611*du+2242110725*ix
 f21:1000000000*x 1+4757662*back+2039520935*x 4+1277769504*x 5≤302146418456368+1202433589*x 6+1179084867*db+1644571354*dt+299142799*du+1240466225*ix
 f22:1000000000*x 1+6549220*back+2292089254*x 4+1268663561*x 5≤301605079222987+1203052853*x 6+2166232813*db+3593411608*dt+409898364*du+2268657278*ix
 f24:1000000000*x 1+4758411*back+2039626403*x 4+1277429195*x 5≤302125623940753+1202456732*x 6+1231628226*db+1645048649*dt+303281983*du+1240895580*ix
 f25:1000000000*x 1+4761091*back+2040004272*x 4+1277406173*x 5≤302124818789210+1202458298*x 6+1218472492*db+1647954923*dt+303561993*du+1242433863*ix
 f26:1000000000*x 1+6501655*back+2285383713*x 4+1268611292*x 5≤301601971897503+1203056408*x 6+2171899112*db+3541377009*dt+410534108*du+2241359405*ix
structure Regular53 (x:ℕ→ℚ) (db dt du ix back:ℚ) : Prop where
 h128:2270131*x 1+24870*back+9552922*x 4+4196010*x 5+472902*x 8+558193*x 11+224*x 14+1116386*x 17≤1333608699134+5313217*x 6+279694*x 12+1116386*x 16+7331451*db+10000000*dt+1559657*du+1862320*ix
 h64:225030333*x 1+2473013*back+949006931*x 4+419306879*x 5+44549306*x 8+56342446*x 11+19943*x 14+112684892*x 17≤132405649610345+527530408*x 6+28223574*x 12+112684892*x 16+731791788*db+1000000000*dt+155287854*du+190578623*ix
 h256:224878*x 1+2476*back+950626*x 4+420742*x 5+46302*x 8+56108*x 11+22*x 14+112216*x 17≤132678492548+528609*x 6+28114*x 12+112216*x 16+730320*db+1000000*dt+155272*du+185206*ix
 tiny:Alone53 x db dt du ix back ∨ (Both53 x db dt du ix back ∧
  2272726202*x 1+25047874*back+6351453930*x 4+5272395550*x 5+470632785*x 8+567167774*x 11+180905*x 14+1134335548*x 17≤1341884068774510+5345918112*x 6+283629202*x 12+1134335548*x 16+7381472181*db+10000000000*dt+1556163504*du+1416035967*ix)
 mid:Bulk53 x db dt du ix back ∨ Soft53 x db dt du ix back
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
theorem facesFull53 (b:Base53 x z ee db dt du ix sl back)
  {j:ℚ} (jn:0≤ j) (jt:j≤ dt) (jo:j≤ x 5)
  {loss:ℚ} (ln:0≤ loss) (lm:loss≤ x 4)
  (gate:Move48.limitCold51 x dt j (6224*loss) 0 0 ix)
  (lost:17766125*back+5100000000000+12460000000*db≤
   325223020740072-1085524375*x 1-3997480318*x 4-1330000000*x 5+
   1302626789*x 6+7000000*(x 4+x 5+x 6)+8451200000*480+
   8223387500*db+9665000000*dt+8578710000*ix+1086000000*du+8451200000*loss+5668200000*j+17766125*(du+9*dt)):
  Faces53 x db dt du ix back ∧ Alone53 x db dt du ix back ∧ Soft53 x db dt du ix back:=by
 unfold Move48.limitCold51 at gate
 refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_⟩,⟨?_⟩⟩
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,lost]
theorem facesFold53 (b:Base53 x z ee db dt du ix sl back)
  {j:ℚ} (jn:0≤ j) (jt:j≤ dt) (jo:j≤ x 5)
  {loss:ℚ} (ln:0≤ loss) (lm:loss≤ x 4) {gap:ℚ} (gn:0≤ gap) (ge:36≤ db)
  (gate:Move48.limit51 x dt j (6224*loss+6640*db-5312*gap) 1 db ix)
  (lost:17766125*back+5100000000000+12460000000*gap≤
   325223020740072-1085524375*x 1-3997480318*x 4-1330000000*x 5+
   1302626789*x 6+7000000*(x 4+x 5+x 6)+8451200000*480+
   8223387500*db+9665000000*dt+8578710000*ix+1086000000*du+8451200000*loss+5668200000*j+17766125*(du+9*dt)):
  Faces53 x db dt du ix back ∧ Bulk53 x db dt du ix back ∧ Both53 x db dt du ix back:=by
 unfold Move48.limit51 at gate
 refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_⟩,⟨?_,?_⟩⟩
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,gn,ge,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,gn,ge,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,gn,ge,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,gn,ge,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,gn,ge,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,gn,ge,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,gn,ge,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,gn,ge,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,gn,ge,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,gn,ge,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,gn,ge,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,gn,ge,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,gn,ge,lost]
theorem facesTrim53 (b:Base53 x z ee db dt du ix sl back)
  {j:ℚ} (jn:0≤ j) (jt:j≤ dt) (jo:j≤ x 5)
  {loss:ℚ} (ln:0≤ loss) (lm:loss≤ x 4) (sm:db≤36)
  (gate:Move48.limit51 x dt j (6224*loss) 0 0 ix)
  (lost:17766125*back+5100000000000≤
   325223020740072-1085524375*x 1-3997480318*x 4-1330000000*x 5+
   1302626789*x 6+7000000*(x 4+x 5+x 6)+8451200000*480+
   8223387500*db+9665000000*dt+8578710000*ix+1086000000*du+8451200000*loss+5668200000*j+17766125*(du+9*dt)):
  Faces53 x db dt du ix back ∧ Both53 x db dt du ix back ∧ Soft53 x db dt du ix back:=by
 unfold Move48.limit51 at gate
 refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩,⟨?_⟩⟩
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,sm,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,sm,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,sm,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,sm,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,sm,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,sm,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,sm,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,sm,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,sm,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,sm,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,sm,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,sm,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.bn,b.dn,b.tn,b.un,b.ixn,jn,jt,jo,ln,lm,gate,sm,lost]
theorem main53 (b:Base53 x z ee db dt du ix sl back) (bad:Miss53 x db dt du ix back):Faces53 x db dt du ix back:=by
 cases bad with
 | full jn jt jo ln lm gate lost=>exact (facesFull53 b jn jt jo ln lm gate lost).1
 | fold jn jt jo ln lm gn ge gate lost=>exact (facesFold53 b jn jt jo ln lm gn ge gate lost).1
 | trim jn jt jo ln lm sm gate lost=>exact (facesTrim53 b jn jt jo ln lm sm gate lost).1
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

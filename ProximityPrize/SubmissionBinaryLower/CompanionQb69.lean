import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree69qb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}
 (b0:0≤ i)
 (b1:0≤ -i+e)
 (d4:0≤ 1-e)
 (y:0≤ H)
 (t:0≤ 1-i-H)
 (P:0≤ a)
 (a8:0≤ a-z)
 (E:0≤ z)
 (b8:0≤ m)
 (b2:0≤ 2*o+4*g-m)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (B:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (q:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (G:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -a+o+yy-R+g-zz)
 (d2:0≤ 1+yy+v-g)
 (F:0≤ 1+yy+v-g+zz)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (rowX63:0≤ 7*k-4*l-2*s+2*a+4*d-3*o+25*i-3*b+4*yy+2*v)
 (d3:0≤ -2-k∨0≤ k)
 (W:0≤ -R+T∨0≤ -2+R-T)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug35:0≤ -m∨0≤ k+2*i-m-b)
 (plusaug93:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R):
 0≤3*k-1*l-3*s+3*d+1*o+16*i-8*b+5*yy-1*R+3*H+2*v:=by
 by_contra! bad62
 exact IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 22 (.leaf zz) (.branch 23 (.leaf rB) (.leaf rC))))))
  (.branch 25 (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 15)))))) (.branch 4 (.leaf (.le (.num 0) (.var 11))) (.branch 5 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.leaf (.le (.num 0) (.var 3)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.branch 8 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.var 16))))) (.branch 10 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.branch 11 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.branch 14 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.leaf (.le (.num 0) (.var 14))))) (.branch 16 (.leaf (.le (.num 0) (.var 9))) (.branch 17 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12))))))) (.branch 21 (.branch 19 (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))) (.branch 20 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))))) (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.add (.neg (.num 1)) (.var 3))) (.le (.num 0) (.sub (.add (.add (.neg (.num 1)) (.var 0)) (.mulL 2 (.var 7))) (.var 16)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 9)) (.var 10))) (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 12)) (.var 14))))))) (.branch 24 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19)))))))))) (.branch 37 (.branch 31 (.branch 28 (.branch 26 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))) (.branch 27 (.leaf (.le (.num 0) (.sub (.add (.add (.num 1) (.var 9)) (.var 13)) (.var 14)))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.num 1) (.var 9)) (.var 13)) (.var 14)) (.var 21)))))) (.branch 29 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.add (.num 1) (.var 9)) (.var 13)) (.var 14)) (.var 18)) (.var 19)) (.var 21)))) (.branch 30 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.var 0) (.mulL 2 (.var 2))) (.var 3)) (.mulL 2 (.var 4))) (.var 6)) (.mulL 6 (.var 7))) (.mulL 2 (.var 8))) (.mulL 4 (.var 9))) (.mulL 2 (.var 13)))))))) (.branch 34 (.branch 32 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mulL 7 (.var 0)) (.mulL 4 (.var 1))) (.mulL 2 (.var 2))) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 3 (.var 5))) (.mulL 25 (.var 7))) (.mulL 3 (.var 8))) (.mulL 4 (.var 9))) (.mulL 2 (.var 13))))) (.branch 33 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.var 0))) (.le (.num 0) (.var 0)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.var 12))) (.le (.num 0) (.sub (.add (.neg (.num 2)) (.var 10)) (.var 12))))))) (.branch 35 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mulL 2 (.var 0)) (.mulL 2 (.var 1))) (.var 3)) (.mulL 2 (.var 5))) (.mulL 10 (.var 7))) (.mulL 3 (.var 8))) (.mulL 4 (.var 9))) (.mulL 2 (.var 10))) (.mulL 2 (.var 13))))) (.branch 36 (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 15)) (.var 7)) (.var 16))) (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)))))))) (.leaf (.le (.num 0) (.add (.num 1) (.var 5)))))))) (.branch 43 (.branch 40 (.branch 38 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.add (.neg (.var 5)) (.mulL 2 (.var 4)))) (.le (.num 0) (.sub (.var 14) (.num 1)))))) (.branch 39 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 5)) (.mulL 2 (.var 4)))) (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))))) (.branch 41 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.branch 42 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1))))) (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 17)) (.mulL 3 (.var 7))) (.var 3))) (.alt (.le (.num 0) (.sub (.add (.add (.neg (.var 17)) (.mulL 4 (.var 16))) (.mulL 4 (.var 7))) (.var 15))) (.le (.num 0) (.add (.add (.add (.add (.neg (.var 17)) (.mulL 2 (.var 16))) (.var 3)) (.mulL 2 (.var 7))) (.var 7))))))))) (.branch 46 (.branch 44 (.leaf (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 8))))) (.branch 45 (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 3) (.var 6))) (.num 2))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 4))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.var 4)) (.num 1))) (.le (.num 0) (.var 4)))))) (.branch 48 (.branch 47 (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.sub (.var 4) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.add (.var 0) (.num 1))) (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.num 3))) (.le (.num 0) (.var 10)))))))))) (.branch 49 (.leaf (.alt (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.mulL 3 (.var 16)))) (.both (.le (.num 0) (.sub (.sub (.sub (.sub (.add (.var 5) (.mulL 2 (.var 14))) (.var 16)) (.var 7)) (.var 3)) (.mulL 2 (.var 10)))) (.le (.num 0) (.add (.add (.add (.add (.sub (.neg (.var 5)) (.mulL 2 (.var 14))) (.var 16)) (.var 7)) (.var 3)) (.mulL 2 (.var 10))))))) (.leaf (.lt (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mulL 3 (.var 0)) (.mulL 1 (.var 1))) (.mulL 3 (.var 2))) (.mulL 3 (.var 4))) (.mulL 1 (.var 5))) (.mulL 16 (.var 7))) (.mulL 8 (.var 8))) (.mulL 5 (.var 9))) (.mulL 1 (.var 10))) (.mulL 3 (.var 11))) (.mulL 2 (.var 13))) (.num 0)))))))))
  (.step 41 (.step 45 (.sum 18 12 0xd0382c3c37028541e030eae418151882c446a14b705a3d068f406) (.step 44 (.sum 17 12 0xe070b0f0a83cf400061d05060a8c42c44d42906160a0b4f406) (.step 46 (.sum 18 12 0x430382c3c150780c3ab906054620b111a85236163705c3d068f406) (.step 48 (.sum 20 17 0xac0e1443602c3e2d41e75c0003c3a09c1819462144341443202c44b2052070581905c05060054264b406) (.sum 20 15 0x2c0e00c3e3241e5d4000441202c3a0341811462214340a414818521c05c0886007c2633406))))) (.step 32 (.step 21 (.sum 20 19 0xc682a13c0e02430044380fc3c0242e2541e014120443a23418254620604000c1401c280443213c445d0520741a67406) (.step 21 (.step 46 (.step 22 (.sum 17 18 0xb0542430221c090b8483c141226081706048c444140614110c888410450b429380b048102c1a) (.step 22 (.step 47 (.sum 12 2 0xc5085e) (.step 47 (.sum 20 19 0x1202a0440e14430284381442e0cc3e2341e0a4120443a07c1021418234624384002c282843202c44e305e11c1a19406) (.step 47 (.step 38 (.sum 14 5 0x184c313a05c2178c1a) (.step 37 (.sum 12 3 0xc0284a852) (.step 37 (.sum 12 2 0x84a84c) (.step 45 (.sum 14 5 0x1c18313a05a2178c1a) (.sum 19 19 0xf0385218144381485c290781e1d0a462460800b050161414432288405012868260f44e928a08c168242f0a408))))) (.step 47 (.sum 12 2 0x82a85e) (.step 47 (.sum 12 2 0x84085e) (.step 47 (.sum 13 4 0x608305289c85e) (.sum 17 18 0xd0542430221c090ba083c14122a081706048c4441422191108208a17852802f380b048102c1a))))))) (.step 45 (.sum 14 5 0x82a7060c4e8168c1a) (.step 47 (.sum 12 2 0xc5085e) (.step 47 (.sum 20 19 0x1202a0440e14430284381442e0cc3e2341e0a4120443a07c1021418234624384002c282843202c44e305e11c1a19406) (.step 47 (.step 37 (.sum 12 3 0xc0284a852) (.step 37 (.sum 14 5 0x184a313a05c2178c1a) (.sum 19 19 0x1390884a18124381285c4907862310643469080070500e14124322a84198129c22760450680b45c17a70160841a))) (.step 47 (.sum 12 2 0x82a85e) (.step 47 (.sum 12 2 0x84085e) (.step 47 (.sum 13 4 0x608305289c85e) (.step 33 (.sum 15 19 0x40a86181438185ce10960e0c1e18247040631141428645082228685230b50179c160c08) (.step 37 (.sum 12 3 0xc0284a852) (.step 37 (.sum 18 19 0x18422200a82430110e0242e18108c41c190782c120b040646240100443211110904a4113a4450480b0a406) (.sum 18 18 0x9d088c82a130c09438130b860421907864627210094321f0801c44a812a644eaf141605a840b0241a))))))))))))) (.sum 18 19 0x140e150c0a438150b8b4160d0f8a41c21078143a211891840030500c28290c81420d51401052701704406)) (.sum 13 4 0x415304108144e))) (.step 33 (.step 37 (.sum 12 3 0xc0284a852) (.step 37 (.step 45 (.sum 14 5 0xc0a6128c4e8168c1a) (.step 22 (.sum 16 15 0xc0e14360c3c0c0a1416141e14622840143214207450d052405a402c3406) (.step 22 (.step 43 (.sum 16 16 0xc0e14360c3c341e146228400c281432184a745098522056202c0c260c1a3406) (.sum 17 15 0x11071c83c2462221a0c1003850142030253514240a4305640160309868346406)) (.sum 18 16 0x9089204271070c41e1118884341a1003c140f0a044203412a045094149402c1d068c406)))) (.step 22 (.sum 17 15 0x50d82814241e0e0c05188286830400a19050805890104a422840148a0583406) (.step 22 (.step 43 (.sum 17 15 0x3029883c5c181231110d0c0801428202541142f0a4405630160509858346406) (.sum 17 15 0x39078c8302462221a0c1003850142020253514240a4305640160309868346406)) (.sum 18 16 0x9089204231078d4181118884341a1003c140f0a044207012a045094149402c1d068c406))))) (.step 37 (.sum 12 3 0xc0284a852) (.step 37 (.step 45 (.sum 14 5 0xc0a6128c4e8168c1a) (.step 22 (.sum 16 15 0xc0e14360c3c0c0a1416141e14622840143214207450d052405a402c3406) (.step 22 (.sum 18 15 0xc42230109e41e090484462210d00c280d082045060148e05a480b00c2605068c406) (.step 48 (.step 42 (.sum 18 18 0x1d0d83c0a18108c41c190781c1219188d0401909074320b110904aa3143305218151202c030992406) (.step 42 (.sum 17 16 0x1211090384878441e0e011118880801c2412221012ac8a158520c2a081810058c406) (.sum 18 19 0x140e150d8143c08108441c110784462281004c24150c8342003110504a731427852121503060400b0c406))) (.step 42 (.sum 18 18 0x1d0d83c0a18108c41c190781c1219188d0401909074320b110904aa3143305218151202c030992406) (.step 42 (.step 43 (.sum 17 17 0x740a602119078b8042462221a18100b8482420182541142d0a45854782b1c18140586406) (.step 35 (.sum 16 17 0x4042641e1412246244340c042c243046304aa450c052285460563060602c14266406) (.step 35 (.sum 17 17 0x740a602119078b8042462221a18100b848242078230c12a08a168522c2a1c18140586406) (.step 35 (.sum 16 16 0x243c241e24621c040c242046204aa4508052085420561060202c1426141a6406) (.sum 15 15 0x1303861e141e98043048a310c2418890118825385210a961590163406))))) (.sum 17 16 0xe0530108c83c2462221a0810088285c2412100c12a08a0e8522c2a1c18140586406))))))) (.step 22 (.sum 17 15 0x50d82814241e0e0c05188286830400a19050805890104a422840148a0583406) (.step 22 (.step 21 (.sum 17 16 0x2211420a8381c1c3c20212507888303462060a030a0388814484829180b028349406) (.step 21 (.sum 18 16 0x41088682a4010b041e4f0606462310d02414090a064203012b045076149e02c2b0692406) (.sum 18 16 0x9088382a0810a041e350604462210d068400f0a044202012a045094149402c1d068c406))) (.step 42 (.sum 16 17 0x24360c0a1042141e1c18146230401c24243214201c48504a8450b8521854502c3406) (.step 42 (.step 48 (.step 43 (.sum 17 19 0x110d8b8142042120f0d0089830246230200d09088642420502541142b0a43054602b280b038346406) (.sum 16 17 0x140a441e1c0234182462243428401c241444204abc50e852185418561860602c6406)) (.step 43 (.sum 17 19 0x110d8b8142042120f0d0089830246230200d09088642420502541142b0a43054602b280b038346406) (.step 35 (.sum 16 18 0x4042641e5418246244341c043c2424205046804aa450c052385460563060a02c241a6406) (.step 35 (.sum 17 21 0x1c301a1c070b94814f0421a0f1d008683024620a1a12100e84834321e10541186095045090291c150e0c0d02c) (.step 35 (.step 44 (.step 45 (.sum 16 17 0x243c241e240c841824623c040c244046c45080520854805a1060202c1426341a6406) (.sum 17 17 0x643c320f1918858081c2420237114300a41854402b0816100b4306030160d09828352406)) (.sum 16 17 0x641e0c0224123418246244341c241046b450c8521854505610581060602c14266406)) (.sum 15 15 0x1303861e141e98043048a0c146218483112023385210a961590163406)))))) (.step 48 (.sum 20 18 0x1a43603c0a0a0421641e1841810462064343004016c241a432104201a04a80450bc852168540f0605002c30406) (.sum 17 16 0xe0530108c83c34181231110d0408044142e120908208a0e8522c2a1c18140586406)))))))))))
  ⟨⟨⟨⟨⟨b0,⟨b1,d4⟩⟩,⟨y,⟨t,P⟩⟩⟩,⟨⟨a8,⟨E,b8⟩⟩,⟨b2,⟨d6,Q⟩⟩⟩⟩,⟨⟨⟨b9,⟨u,a3⟩⟩,⟨a5,⟨j,A⟩⟩⟩,⟨⟨d8,⟨r,e5⟩⟩,⟨⟨B,q⟩,⟨K,G⟩⟩⟩⟩⟩,⟨⟨⟨⟨h,⟨d2,F⟩⟩,⟨I,⟨b4,J⟩⟩⟩,⟨⟨rowX63,⟨d3,W⟩⟩,⟨old62,⟨plusadv12,plusaug14⟩⟩⟩⟩,⟨⟨⟨plusaug2,⟨plusaug24,plusaug26⟩⟩,⟨plusaug29,⟨plusaug30,plusaug33⟩⟩⟩,⟨⟨plusaug35,⟨plusaug93,plusintD⟩⟩,⟨⟨plusintD2,plusone62⟩,⟨pluspolar62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r69qb (r:Cell .qb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qb k l s a d o i b yy P R H T v):
 0≤3*k-1*l-3*s+3*d+1*o+16*i-8*b+5*yy-1*R+3*H+2*v:=by
 have old62:=row_d r pr
 simp only[grade] at old62
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have r15:=r.data.second_source
 have r17:=r.data.denominator
 have r18:=r.data.second_factor
 have r19:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have r30:=r.par
 have r31:=r.s0
 have r32:=r.ke
 have r33:=r.boost
 have r34:=r.h0
 have r35:=r.hc
 have r38:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 subst zd
 refine tree69qb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33 r5;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - ex ey je op we;omega
 ·clear * - nc;omega
 ·clear * - nd;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pb;omega
 ·clear * - r32;omega
 ·clear * - ex ey je op we;omega
 ·clear * - old62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r23 r6;omega
 ·clear * - r33 r3 r0 r11;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r40;omega
 ·clear * - r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60

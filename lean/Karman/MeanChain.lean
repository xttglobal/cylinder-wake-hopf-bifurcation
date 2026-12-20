import Karman.SignedTests
import Karman.MeanMap
import Karman.MeanRates
import Karman.CylinderIncident
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.NormNum.NatSqrt

/-! # The mean chain on the verified records

Witnesses of the mean, changed-mean and tail premises of `cylinder_wake`, defined as the
exact numbers that the verified programs of `../karman` (commit fb00dd7) compare.
Paths below are relative to `../karman/rigour/certificates/`:

* `meanscalar.py`, `incscalar.py` = `linear/tools/meanscalar.py`, `linear/tools/incscalar.py`,
  run by `linear/runs/verified/mean-gate.py:72–76` on the blocks of
  `linear/runs/verified/mean-{primal,real,imag}.log` that `mean-gate.py:21–50` extracts
  (record `mean-gate.txt`);
* `tight.py`, `meanoutput.py`, `patchbound.py` = `oscillation/tools/*.py`, run with the products
  of `oscillation/proof/chain.py:141–145` (record `oscillation/proof/chain.txt:89–93`).

Every program reads its decimal strings with `Fraction(str)` (exact), and rounds square roots up as
`isqrt(int(x*10**72))+1` over `10**36` (`meanscalar.py:8–10` = `incRoot`) or at `10**60`/`10**30`
(`patchbound.py:23–24` = `meanRound`). The tables below are generated from the logs by the script
in `notes/lean/mean-chain.md`.

`MeanChainCertified` is the conjunction of the comparisons those programs assert on these numbers.
`mean_chain` derives from it the premises of `cylinder_wake` with the free binders replaced by the
witnesses. `mean_chain_certified` proves it in Lean: every rounded root is evaluated exactly by
`norm_num` (extensions for `Nat.floor`, `Nat.sqrt`), so no comparison is taken from the programs.
`mean_premises` states the seven premises exactly as Main.lean has them, on the witnesses. -/

namespace Karman.Wake

open Incident

noncomputable section

/-- The nine rows after `adj 0 count` of runs/verified/mean-primal.log, leading index dropped (mean-gate.py:21–50, meanscalar.py:15–31). -/
def meanPrimalRaw : Fin 9 → Fin 20 → ℝ := ![
  ![1.890138047128601e-13, 1.2716441e-18, 8.707427533737921e-08, 1.7920234e-10, 5.171601762368024e-09, 1.3668948e-10, 2.032742154054431e-04, 4.1472785e-22, 6.079702390021864e-06, 4.4510786e-15, 8.159262254333636e-07, 9.2993663e-17, 1.038629542710162e-12, 1.5682737e-22, -2.234013762204353e-07, 5.4500294e-16, 4.522873019487591e-13, 1.0997752e-25, 9.200777165952989e-23, 3.2745809e-34],
  ![1.242608452093431e-14, 4.1648381e-19, 3.171886783474139e-08, 1.1228183e-10, 4.848086673792817e-10, 6.5155768e-11, 1.033852716745970e-04, 9.0933029e-23, 1.513977401391428e-06, 1.7200134e-15, 3.240392863417737e-07, 5.3229641e-17, 1.615874150949864e-12, 2.2357015e-22, -4.865417273861309e-08, 3.2232038e-16, 5.342491091473987e-13, 6.5948601e-26, 5.836952241778935e-23, 1.8170772e-34],
  ![2.493045102360552e-13, 5.5565130e-18, 8.793518791781146e-08, 8.6727632e-10, 7.454924457026219e-10, 3.8539092e-10, 3.708805247200545e-04, 8.1953276e-22, 1.017010564746897e-05, 1.8639880e-14, 1.297343780527901e-06, 1.7980142e-16, 8.877002531348901e-11, 9.8537380e-21, 2.007580184513922e-06, 1.6517731e-15, 1.134127129943467e-11, 1.2833176e-24, 1.668200001781689e-22, 2.0516649e-34],
  ![4.323812916998887e-12, 5.0565257e-17, 1.696165703721397e-07, 2.7510564e-08, 6.425049832130844e-09, 4.1362315e-09, 1.702034059040467e-04, 5.9948749e-22, 8.866814403309093e-04, 1.0403627e-12, 3.773098164613041e-06, 2.5584645e-16, 7.025254609212690e-08, 4.2126870e-18, 3.624577917538081e-08, 1.1704209e-15, 1.249216304096063e-09, 7.1356283e-24, 1.059840730141272e-21, 2.1091573e-34],
  ![9.452118832752420e-10, 1.3946952e-15, 1.887781719136174e-05, 3.7564291e-06, 3.808984143560603e-09, 2.5688859e-07, 2.805796932126720e-04, 7.7030964e-22, 1.447766220759790e-02, 8.8066094e-12, 9.444189312424558e-06, 3.6165798e-16, 4.292614114937273e-06, 1.4713807e-16, -4.946065510058965e-08, 6.9777398e-16, 1.667944553274570e-07, 9.2033484e-22, 3.784854355988302e-21, 4.2308789e-34],
  ![9.918990992207210e-10, 5.5709409e-16, 1.879838459929033e-05, 4.3416093e-06, 3.695741835785920e-09, 2.4580643e-07, 2.466993806891118e-04, 1.8401899e-21, 5.019623978912125e-03, 1.9700619e-12, 1.188597320019396e-06, 3.3584816e-17, 9.136474542617759e-07, 2.2432857e-17, 5.683303027274835e-09, 3.4043911e-17, 2.510285890049983e-07, 2.4843138e-21, 4.384407227295344e-22, 3.2362233e-35],
  ![9.827229479651736e-10, 1.3783079e-12, 5.868447028073148e-06, 2.4793701e-06, 2.009773276332582e-09, 3.0584605e-07, 2.514602750784209e-04, 1.6247095e-21, 5.641601976429140e-05, 1.8968831e-10, 4.920606770000414e-09, 3.3171779e-15, 1.598329278652156e-10, 4.8611061e-17, 1.901228354751262e-11, 8.9558134e-17, 9.101955541828066e-07, 1.2301375e-20, 2.896895787512275e-15, 4.0116684e-29],
  ![2.608320174283240e-10, 2.2785255e-12, 1.231009728389628e-05, 1.6061154e-05, 1.272139269715426e-07, 4.0230945e-06, 1.404038781784168e-04, 9.3848679e-22, 4.323878217602268e-06, 3.1849743e-10, 1.589257750072942e-10, 5.8879698e-15, 1.074765912238880e-12, 5.5674497e-17, 1.356914992265336e-14, 1.9959303e-17, 1.110911231415330e-05, 1.7081174e-19, 1.452945373093538e-14, 2.4107606e-28],
  ![0.000000000000000e00, 0.0000000e00, 0.000000000000000e00, 0.0000000e00, 0.000000000000000e00, 0.0000000e00, 0.000000000000000e00, 0.0000000e00, 0.000000000000000e00, 0.0000000e00, 0.000000000000000e00, 0.0000000e00, 0.000000000000000e00, 0.0000000e00, 0.000000000000000e00, 0.0000000e00, 0.000000000000000e00, 0.0000000e00, 0.000000000000000e00, 0.0000000e00]]

/-- The nine rows after `adj 1 count` of runs/verified/mean-real.log, leading index dropped (mean-gate.py:21–50, meanscalar.py:15–31). -/
def meanRealRaw : Fin 9 → Fin 20 → ℝ := ![
  ![8.738866639427984e-16, 4.1717187e-16, 5.362615611835645e-14, 9.1518101e-14, 5.497610584406450e-15, 3.9233206e-14, 1.071127043729686e-07, 1.9539540e-25, 5.985757340322041e-07, 1.6398413e-16, 2.529260248962153e-08, 5.8499524e-19, 1.081928258131393e-15, 2.8359623e-26, 1.126847802370199e-08, 1.0423777e-13, 1.596860059136989e-15, 2.1714484e-28, 1.968939912078186e-17, 5.2509598e-31],
  ![1.096325060211728e-15, 7.1585718e-17, 1.165031666563519e-13, 3.4749157e-14, 5.319773974276241e-16, 1.0484858e-14, 5.461007419111516e-08, 4.7460318e-26, 8.815468587274632e-08, 3.9951112e-17, 2.536564918654726e-09, 9.3653032e-20, 4.819303779591861e-16, 1.2798685e-26, 2.500487865439463e-08, 1.6989132e-13, 8.232893977416046e-16, 7.9390464e-29, 3.835774826632466e-18, 1.0935479e-31],
  ![1.700587351306829e-14, 7.9432628e-16, 2.130515829814455e-12, 1.3917643e-13, 1.245971101203284e-15, 2.0963817e-14, 2.244478992040627e-07, 4.4456708e-25, 1.262904846344659e-07, 8.6036610e-17, 2.063298384047684e-09, 1.2401271e-19, 4.761987026060143e-16, 1.2916887e-26, 9.582219496679363e-07, 2.7854172e-12, 1.779309705772226e-15, 4.3249833e-29, 1.278174059670962e-17, 2.4435761e-31],
  ![4.234834555000425e-16, 8.6836287e-17, 3.201279152345138e-14, 3.3235177e-15, 5.308803744919006e-16, 1.4869892e-15, 2.552169482039191e-07, 6.6749758e-25, 1.927933778973584e-09, 6.7537608e-17, 4.204367922253293e-11, 5.5145069e-20, 7.947118127007547e-19, 3.9908571e-27, 6.903900684990084e-07, 3.2402630e-12, 1.829983823007264e-16, 4.6243041e-30, 4.743218617513924e-18, 6.2908141e-32],
  ![1.229314769012463e-15, 5.5166247e-17, 1.783853415684923e-13, 1.2717537e-15, 1.380404770354985e-14, 4.1046891e-16, 1.847061569926725e-07, 5.7962409e-25, 1.615858727816772e-09, 7.0908274e-17, 7.887182978033839e-12, 2.1767892e-20, 1.015527815876243e-18, 6.9936337e-27, 5.437411083350121e-08, 5.8891719e-13, 1.587928385389002e-18, 3.5570497e-32, 1.318221283839325e-18, 1.8353372e-32],
  ![2.853277566334414e-15, 2.6525881e-17, 2.289381825385880e-14, 3.3314030e-16, 1.181945861453589e-15, 8.6930905e-17, 1.376864670803195e-07, 1.4140545e-24, 1.224142060515083e-09, 7.9718632e-17, 1.501529795653132e-12, 6.6292076e-21, 8.306415663998231e-19, 8.4523296e-27, 2.848977117643910e-09, 7.3184967e-14, 1.458108987192224e-18, 3.8518736e-32, 8.486534689848844e-19, 1.5751296e-32],
  ![7.829515887568625e-15, 1.4086681e-17, 2.688318093890823e-12, 7.6930129e-16, 3.489426159359310e-14, 1.4140344e-16, 1.708188348391607e-07, 1.4113089e-24, 6.768866409455109e-10, 6.2616551e-16, 2.719764941933936e-13, 2.4614808e-20, 4.607929148542376e-19, 1.0514189e-25, 3.674931145403949e-11, 7.6240529e-16, 1.026179101341031e-18, 3.2888750e-32, 6.409224676074353e-19, 3.2708007e-32],
  ![1.669229966978099e-14, 1.1261802e-16, 6.556256451508172e-14, 3.4578584e-16, 8.609317062033485e-15, 7.2585919e-16, 4.892027639784650e-08, 3.6197544e-25, 3.467544368789751e-10, 1.2178722e-14, 6.366953571542411e-14, 4.1151064e-19, 2.357044165721226e-19, 2.5801340e-24, 6.325512580023102e-15, 1.0084548e-19, 2.108803441411063e-18, 8.8638666e-32, 1.391776439579901e-18, 8.3257106e-31],
  ![7.295497958618384e-13, 1.2667688e-16, 7.963719089007945e-11, 2.4576552e-15, 2.717559065775122e-14, 4.6198732e-16, 2.746257063783789e-08, 9.5703347e-26, 1.044908204824811e-10, 3.4063631e-15, 1.229146279811515e-14, 1.0836752e-19, 7.103295014023542e-20, 1.0200968e-24, 6.957749251701904e-19, 1.6765632e-23, 1.169071701104833e-18, 4.6774929e-32, 7.810762061058009e-19, 2.9827015e-31]]

/-- The ten rows after `incident 1 rows` of runs/verified/mean-real.log, leading index dropped (incscalar.py:21–30). -/
def incRealRows : Fin 10 → Fin 12 → ℝ := ![
  ![1.251740984713e-02, 8.408635259084e-03, 8.037511771616e-03, 1.817991907341e-02, 7.332002544867e-02, 4.821754166922e-02, 2.189738356137e-06, 8.414431705998e-04, 1.610054092412e00, 1.168003235748e00, 4.309682590127e00, 6.378968866607e00],
  ![1.874094552657e-02, 1.296557813357e-02, 1.135044382878e-02, 1.697714297036e-02, 1.562021675169e-01, 1.054194760990e-01, 2.859165884042e-06, 3.064196016096e-04, 1.286053952797e00, 1.157446791929e00, 1.387476132176e00, 7.049295085214e00],
  ![1.223130431940e-01, 5.364685339471e-02, 3.282943748675e-02, 4.780935302734e-02, 1.478888145885e00, 1.021760439603e00, 6.956042813152e-06, 4.148374563982e-04, 1.792747717097e00, 1.138800616362e00, 2.510928850291e00, 1.369670401218e01],
  ![6.159255464233e-01, 1.826712605710e-01, 7.798371951653e-02, 8.755464080840e-02, 1.017641181131e01, 9.375667043970e00, 1.128775992458e-06, 5.726991325476e-05, 1.580894633497e00, 8.527569379680e-01, 2.258676243866e00, 2.006985675023e01],
  ![1.846229098288e00, 3.586325458212e-01, 1.023934125990e-01, 8.437103507319e-02, 2.706995341930e01, 4.237053556117e01, 5.191458597945e-08, 4.443279311716e-05, 1.164611713539e00, 4.351096720456e-01, 1.615594515805e00, 2.430743093202e01],
  ![1.504080312121e00, 2.535514459773e-01, 7.912753335079e-02, 4.487953526452e-02, 2.679444615654e01, 4.724154159286e01, 1.944192525319e-09, 3.770694962328e-05, 8.928604438940e-01, 2.137316748037e-01, 1.078900531548e00, 2.794905549594e01],
  ![1.921674028296e-01, 3.145357645263e-02, 8.925289165027e-03, 4.551501222335e-03, 9.680589211184e00, 1.898319999865e01, 6.433822550686e-11, 2.674788818926e-05, 7.129204958501e-01, 1.172759136836e-01, 7.203263442910e-01, 3.121121069334e01],
  ![4.983077015014e-03, 7.604794743997e-04, 1.913598718346e-04, 8.817293541603e-05, 4.827716980489e-01, 1.024378813260e00, 1.430785280549e-12, 1.927822220827e-05, 5.867338171976e-01, 7.542765199789e-02, 4.972703040916e-01, 3.332236089211e01],
  ![4.642070304939e-05, 6.765802570495e-06, 1.629384114581e-06, 7.422380321133e-07, 7.751112699761e-03, 1.709058480152e-02, 5.861680513837e-14, 1.063986904201e-05, 4.314287058292e-01, 5.522135129225e-02, 2.710893882860e-01, 3.414419049589e01],
  ![1.466925823788e-05, 6.461609060665e-07, 1.364580087520e-07, 5.783304077611e-08, 7.832206141388e-04, 1.833862937875e-03, 1.000000000001e-60, 1.000000000001e-60, 1.000000000001e-60, 1.000000000000e-60, 1.000000000001e-60, 1.000000000000e-60]]

/-- The nine rows after `adj 2 count` of runs/verified/mean-imag.log, leading index dropped (mean-gate.py:21–50, meanscalar.py:15–31). -/
def meanImagRaw : Fin 9 → Fin 20 → ℝ := ![
  ![1.121931994617013e-15, 8.1896202e-16, 6.103377644717567e-13, 2.1189048e-13, 9.879582221523342e-14, 1.9458412e-13, 5.200771232478396e-07, 9.4656166e-25, 8.301690978313321e-07, 4.4268222e-16, 6.311684290897919e-08, 2.4239245e-18, 2.993792273014886e-15, 1.6859250e-25, -2.394092033322085e-08, 1.4307397e-13, 8.525843783359937e-15, 7.0245812e-27, 9.157713973540058e-17, 2.7448267e-30],
  ![1.477816781756311e-15, 1.5142579e-16, 3.267493235293432e-13, 9.1365675e-14, 8.468864353176198e-15, 4.0332457e-14, 2.712670386054796e-07, 2.4093626e-25, 5.191596395584081e-08, 8.8681873e-17, 4.724346888594329e-09, 5.2899035e-19, 4.433524828159026e-16, 3.2664507e-26, -4.656591321968077e-08, 2.5613730e-13, 3.267208933993012e-15, 1.4793952e-27, 1.666433534780194e-17, 5.3159762e-31],
  ![1.376536238252551e-14, 1.6557750e-15, 2.774374787450991e-12, 4.2040601e-13, 8.860506433234165e-15, 1.1368872e-13, 1.151362411636978e-06, 2.2593793e-24, 8.684075737465543e-08, 2.5585683e-16, 5.862389809355117e-09, 7.3699777e-19, 9.613322426527911e-16, 7.9034530e-26, -1.507028117942497e-06, 5.9127198e-12, 1.285463137867399e-14, 2.8659406e-28, 6.819203314305844e-17, 1.3243890e-30],
  ![1.339898690682574e-14, 9.4397461e-16, 1.110716101602812e-11, 4.5667787e-14, 7.899308513035312e-13, 7.2135373e-14, 4.486536471122087e-06, 7.6430352e-24, 1.304787554538165e-08, 1.9869897e-16, 6.520630202376276e-10, 4.0530194e-19, 1.033008760272187e-16, 1.9682012e-25, -3.690435075476730e-06, 2.2864785e-11, 5.487532537492917e-15, 1.2635440e-28, 6.556284066363187e-17, 9.5832005e-31],
  ![9.026804500028907e-14, 1.9871635e-15, 1.209034563810967e-10, 3.0126100e-14, 4.755423181474338e-12, 3.8703657e-14, 2.125318990161495e-05, 7.5074735e-23, 1.212512742417797e-08, 4.3559313e-16, 9.718888170372577e-11, 2.2337812e-19, 1.165355582587262e-16, 7.1812935e-25, -1.021601446881863e-06, 1.3014827e-11, 4.420803269272585e-16, 7.6948921e-30, 2.203099785484015e-17, 2.3543930e-31],
  ![2.395133000115012e-13, 1.2511146e-15, 4.967806792833644e-11, 6.4113035e-15, 1.565911799720979e-12, 4.0195917e-15, 1.357280720864739e-05, 1.3354326e-22, 1.226021691372357e-08, 8.5805132e-16, 1.954673545458009e-11, 8.3352213e-20, 1.267676777964378e-16, 1.2780714e-24, 7.234864140017804e-09, 5.5718868e-13, 6.868512852219168e-17, 1.7005713e-30, 1.410457909614001e-17, 2.1281768e-31],
  ![5.175656925510112e-13, 5.0820418e-16, 1.681697768008909e-11, 6.3614389e-15, 1.162626638533358e-12, 3.4693151e-15, 4.864350586127705e-06, 4.4742697e-23, 7.948531295194336e-09, 1.1328689e-14, 3.874953953495261e-12, 4.5819714e-19, 8.654439309103562e-17, 2.6615536e-23, 1.802085076580761e-10, 4.1947709e-15, 2.277329723087145e-17, 6.1215792e-31, 1.071741807634064e-17, 6.2292754e-31],
  ![1.218518429630588e-12, 5.0972338e-15, 6.638802382705233e-12, 1.3396870e-14, 5.942746444274163e-13, 2.0329795e-14, 1.933147476113589e-06, 1.6620835e-23, 4.533091339104705e-09, 2.3029041e-13, 9.637774669455605e-13, 7.7849383e-18, 5.065871289725977e-17, 6.7909523e-22, 2.330955151869564e-14, 5.2399249e-19, 3.682666662013648e-17, 1.4981078e-30, 2.866551363305753e-17, 2.0831409e-29],
  ![2.354516157215690e-12, 5.2449067e-15, 1.762476082484664e-09, 5.4595601e-14, 9.710374658928051e-13, 9.7097526e-15, 5.813464244174173e-07, 2.1246178e-24, 1.442411538232899e-09, 6.4149543e-14, 1.915989231981716e-13, 2.0118951e-18, 1.626483565559537e-17, 2.7168697e-22, 1.289285676289150e-18, 7.0184855e-23, 1.975587941819556e-17, 7.8730952e-31, 1.479501550521931e-17, 7.2524982e-30]]

/-- The ten rows after `incident 2 rows` of runs/verified/mean-imag.log, leading index dropped (incscalar.py:21–30). -/
def incImagRows : Fin 10 → Fin 12 → ℝ := ![
  ![1.251740984713e-02, 8.408635259084e-03, 8.037511771616e-03, 1.817991907341e-02, 7.332002544867e-02, 4.821754166922e-02, 1.484331021499e-06, 9.798771850371e-04, 1.610054092412e00, 1.168003235748e00, 4.309682590127e00, 6.378968866607e00],
  ![1.874094552657e-02, 1.296557813357e-02, 1.135044382878e-02, 1.697714297036e-02, 1.562021675169e-01, 1.054194760990e-01, 1.452236217445e-06, 2.340652230876e-04, 1.286053952797e00, 1.157446791929e00, 1.387476132176e00, 7.049295085214e00],
  ![1.223130431940e-01, 5.364685339471e-02, 3.282943748675e-02, 4.780935302734e-02, 1.478888145885e00, 1.021760439603e00, 4.724293630843e-06, 3.348379100761e-04, 1.792747717097e00, 1.138800616362e00, 2.510928850291e00, 1.369670401218e01],
  ![6.159255464233e-01, 1.826712605710e-01, 7.798371951653e-02, 8.755464080840e-02, 1.017641181131e01, 9.375667043970e00, 3.800721865453e-06, 1.576536990052e-04, 1.580894633497e00, 8.527569379680e-01, 2.258676243866e00, 2.006985675023e01],
  ![1.846229098288e00, 3.586325458212e-01, 1.023934125990e-01, 8.437103507319e-02, 2.706995341930e01, 4.237053556117e01, 4.382855174094e-07, 1.242042193951e-04, 1.164611713539e00, 4.351096720456e-01, 1.615594515805e00, 2.430743093202e01],
  ![1.504080312121e00, 2.535514459773e-01, 7.912753335079e-02, 4.487953526452e-02, 2.679444615654e01, 4.724154159286e01, 2.123680780847e-08, 1.192194625961e-04, 8.928604438940e-01, 2.137316748037e-01, 1.078900531548e00, 2.794905549594e01],
  ![1.921674028296e-01, 3.145357645263e-02, 8.925289165027e-03, 4.551501222335e-03, 9.680589211184e00, 1.898319999865e01, 2.635173479441e-10, 9.157872856606e-05, 7.129204958501e-01, 1.172759136836e-01, 7.203263442910e-01, 3.121121069334e01],
  ![4.983077015014e-03, 7.604794743997e-04, 1.913598718346e-04, 8.817293541603e-05, 4.827716980489e-01, 1.024378813260e00, 2.420547318267e-12, 6.960680346339e-05, 5.867338171976e-01, 7.542765199789e-02, 4.972703040916e-01, 3.332236089211e01],
  ![4.642070304939e-05, 6.765802570495e-06, 1.629384114581e-06, 7.422380321133e-07, 7.751112699761e-03, 1.709058480152e-02, 1.473271906723e-13, 3.945646353560e-05, 4.314287058292e-01, 5.522135129225e-02, 2.710893882860e-01, 3.414419049589e01],
  ![1.466925823788e-05, 6.461609060665e-07, 1.364580087520e-07, 5.783304077611e-08, 7.832206141388e-04, 1.833862937875e-03, 1.000000000001e-60, 1.000000000001e-60, 1.000000000001e-60, 1.000000000000e-60, 1.000000000001e-60, 1.000000000000e-60]]


/-! ### Loading a traversal block, `meanscalar.py:15–31` -/

/-- The value column `row[1::2]` of an adjoint row. -/
def meanMid (raw : Fin 9 → Fin 20 → ℝ) (j : Fin 9) (i : Fin 10) : ℝ :=
  raw j ⟨2 * i.val, by have := i.isLt; omega⟩

/-- The inflated error `e` of `meanscalar.py:25`. -/
def meanErr (raw : Fin 9 → Fin 20 → ℝ) (j : Fin 9) (i : Fin 10) : ℝ :=
  raw j ⟨2 * i.val + 1, by have := i.isLt; omega⟩ * 1.0000002 + |meanMid raw j i| * 2e-15 + 1e-200

/-- The loaded entry `a+b` of `meanscalar.py:29`. -/
def meanLoad (raw : Fin 9 → Fin 20 → ℝ) (j : Fin 9) (i : Fin 10) : ℝ :=
  meanMid raw j i + meanErr raw j i

/-- `norm(a,i)`, `meanscalar.py:33–34` (the entries are already squares). -/
def meanNorm (a : Fin 9 → Fin 10 → ℝ) (i : Fin 10) : ℝ := incRoot (∑ j, a j i)

/-- `dual(a,local)`, `meanscalar.py:36–37`; `hypot(x,y) = root(x*x+y*y)`, `:12–13`. -/
def meanDual (a : Fin 9 → Fin 10 → ℝ) (loc : Bool) : ℝ :=
  meanNorm a 0 * (if loc then incRoot 2 else 1) + incRoot ((meanNorm a 2)^2 + (∑ j, a j 3)^2)

/-- The primal block `b` of `meanscalar.py:61`. -/
def meanB : Fin 9 → Fin 10 → ℝ := meanLoad meanPrimalRaw

/-- `b` after the collar entries of `meanscalar.py:110`. -/
def meanCollar (j : Fin 9) (i : Fin 10) : ℝ :=
  if j = 8 ∧ i = 4 then 0.00110^2 else if j = 8 ∧ i = 5 then (6.48e-6)^2
  else if j = 8 ∧ i = 6 then (8.89e-7)^2 else meanB j i

/-- `y` of `meanscalar.py:94` and the first eight entries of `incscalar.py:107`. -/
def meanY : Fin 8 → ℝ := ![2.1, 2.4, 3.31, 4.41, 5.61, 6.71, 7.56, 8.16]

/-- `r` of `meanscalar.py:89` = `left` of `incscalar.py:106`. -/
def meanR : Fin 9 → ℝ := ![1, 3, 4, 10, 30, 100, 300, 700, 1280]

/-! ### The ring quantities, `meanscalar.py:83–114` (ring case; both calls of `mean-gate.py:75–76`
use the same primal block, `mean-gate.txt:13` = `:18`) -/

/-- ρ₀ = `rho`, `meanscalar.py:86`. -/
def meanRho0 : ℝ :=
  meanNorm meanB 0 + incRoot ((incRoot ((meanNorm meanB 2)^2 + 0.00067799^2))^2 +
    (∑ j, meanB j 3 + 0.00047093)^2)

/-- rw₀ = `rw`, `meanscalar.py:87,101,108`. -/
def meanRw0 : ℝ := incRoot (0.1443^2 + ∑ i : Fin 8, 4 * meanY i ^ 2 * meanB i.castSucc 1)

/-- The `i`-th collar term of `meanscalar.py:91,103,106–107` (ring `fac`). -/
def meanCollarTerm (i : Fin 8) : ℝ :=
  let R := meanR i.succ + 0.00001
  let d := 0.99999 * min (min (meanR i.castSucc - 2) (1600 - meanR i.succ)) (0.6 * meanR i.succ)
  0.36 * (4/d + incRoot (4/d^2 + 2*23.49/d)) * (R+d) * (meanY i + 0.48) *
    incRoot (meanB i.castSucc 0)

/-- oc₀ = `oc`, `meanscalar.py:88,102–107` (terms `i = 1,…,7`). -/
def meanOc0 : ℝ := 0.18*0.000014 + ∑ i : Fin 7, meanCollarTerm i.succ

/-- nMean = `nc`, `meanscalar.py:112`; `meanTrialGrad nMean` is `nm`, `:113`. -/
def meanNMean : ℝ := meanNorm meanCollar 4

/-- mMean = `L4m`, `meanscalar.py:114`. -/
def meanMMean : ℝ := incRoot (meanNorm meanCollar 6)

/-! ### The two phase records -/

/-- A phase: `val, err` (`meanscalar.py:27–28`), `trial` (`:130`), `dual(h,True)` (`:131,141`),
`L4h` (`:114`) from the adjoint block, and the columns 6, 7 of incident rows 0–8 and entries
`b[9][0]`, `b[9][2]` (`incscalar.py:150–151,153,159`). -/
def meanPhase (raw : Fin 9 → Fin 20 → ℝ) (rows : Fin 10 → Fin 12 → ℝ) : PhasePrices where
  mid := ∑ j, meanMid raw j 7
  rad := ∑ j, meanErr raw j 7
  trial := ∑ j, (incRoot (meanLoad raw j 0 * meanCollar j 4) + incRoot (meanLoad raw j 1 * meanCollar j 5))
  dual := meanDual (meanLoad raw) true
  fourth := incRoot (meanNorm (meanLoad raw) 6)
  product j := rows j.castSucc 6
  strain j := rows j.castSucc 7
  tailMass := rows 9 0
  tailSup := rows 9 2

/-- rPhase: `adj 1` and `incident 1` blocks of `mean-real.log`. -/
def phaseReal : PhasePrices := meanPhase meanRealRaw incRealRows

/-- iPhase: `adj 2` and `incident 2` blocks of `mean-imag.log`. -/
def phaseImag : PhasePrices := meanPhase meanImagRaw incImagRows

/-! ### The changed mean, `incscalar.py:95–147` on the real incident rows -/

/-- `largest`, `incscalar.py:33`. -/
def rowMax {n : ℕ} [NeZero n] (f : Fin n → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty f

/-- Rows `0,…,7` (`b[:8]`) and `0,…,8` (`b[:9]`) of the ten incident rows. -/
def row8 (j : Fin 8) : Fin 10 := Fin.castLE (by norm_num) j
def row9 (j : Fin 9) : Fin 10 := Fin.castLE (by norm_num) j

/-- ρ₁ = `rho`, `incscalar.py:96–103`, with `A,G = amax,gmax = 2.5e-7, 3.2e-7` (`:87,93`). -/
def meanRho1 : ℝ :=
  let b := incRealRows
  let A : ℝ := 2.5e-7
  let G : ℝ := 3.2e-7
  let C := 4.75*A
  let F := G + 16.4*A
  let p := rowMax fun j : Fin 8 => b (row8 j) 2
  let sw := rowMax fun j : Fin 9 => b (row9 j) 9
  let v4 := incRoot ((A+C)*(G+F)*0.565)
  23.49/2*p*incD + F + 23.49*C + 23.49*(sw*(A+C) + 0.053*A + 1.631*40*4.2e-9*v4)

/-- oc₁ = `oc`, `incscalar.py:109–130`, with `weighted = 35` (the default `--curl-limit`,
`:190`; `mean-gate.py:77` passes none). -/
def meanOc1 : ℝ :=
  let b := incRealRows
  let A : ℝ := 2.5e-7
  let G : ℝ := 3.2e-7
  let C := 4.75*A
  let F := G + 16.4*A
  let sw := rowMax fun j : Fin 9 => b (row9 j) 9
  let v4 := incRoot ((A+C)*(G+F)*0.565)
  let h := 0.99999 * min (min (700 - 2) (1600 - 1280)) (0.6*1280)
  let L := (1280 + 0.00001 + h)*(8.16 + 0.48)
  let fac := 0.36*L*(6/h + incRoot (4/h^2 + 2*23.49/h))*b 7 2
  let reg := 1.875*(2*G+G+G+23.49*A) + (8+2*23.49)*A + 12*A + (68+6*23.49)*2*A
  let aa := incRoot (0.565*A*G)
  let weight := max (rowMax fun i : Fin 8 => b (row8 i) 9 * (meanR i.succ + 0.00001) * meanY i)
    (b 8 9 * 1600 * 8.38)
  let term := 0.36*(weight*G + 3.4*sw*F) + 0.36*35*(A+C) +
    805.6*4.2e-9*(1.631*40*(G+F) + incRoot 2*v4) + 0.36*1600*8.38*0.053*G + 805.6*2*aa
  0.36*23.49/2*((rowMax fun j : Fin 8 => b (row8 j) 4)*incD +
      (rowMax fun j : Fin 8 => b (row8 j) 5)*0.00003467 + 2*8.16*b 7 2*incD) +
    incRoot 2*23.49/2*incD*incRoot (fac^2) +
    0.36*3.4*reg + 805.6*23.49/2*incD4*0.00003467 + 23.49*term

/-! ### The incident inputs, `incscalar.py:75–76` on rows 8–9 of `mean-real.log:76–77` -/

/-- `p2 = norm(b[8:],0)` on the verified rows. -/
def meanP2 : ℝ := incRoot ((4.642070304939e-05)^2 + (1.466925823788e-05)^2)

/-- `p4 = root(root(sum(x[1]**4 …)))` on the verified rows. -/
def meanP4 : ℝ := incRoot (incRoot ((6.765802570495e-06)^4 + (6.461609060665e-07)^4))

/-! ### The tail products, `chain.py:141–144` and `meanoutput.py:34–36` -/

/-- mp: the first enclosed product plus `tail*.000018`. -/
def meanMp : ℝ := 0.0113400177 + 0.001*0.000018

/-- mz: `sqrt(mz*mz+(cz/K)**2)` of `meanoutput.py:36` (`patchbound.sqrt` = `meanRound`). -/
def meanMz : ℝ :=
  meanRound ((0.00023143135 + 0.001*0.000230)^2 + ((0.00025471970 + 0.001*0.000230)/0.186)^2)

/-- The literals of `meanP2`, `meanP4` are rows 8–9, columns 0–1 of the real incident block. -/
theorem meanP_rows :
    meanP2 = incRoot (incRealRows 8 0 ^ 2 + incRealRows 9 0 ^ 2) ∧
    meanP4 = incRoot (incRoot (incRealRows 8 1 ^ 4 + incRealRows 9 1 ^ 4)) := by
  constructor <;> rfl

/-! ### The certified comparisons -/

/-- The comparisons the verified programs assert on the witnesses above. Each conjunct is the
program's expression term for term (the identifications are in the docstrings of `meanMap`,
`signedPrice`, `changedPrice`, `meanTrialRate`, `incA1`, `incS1`, `incS2` and above).
Proved in Lean below (`mean_chain_certified`). -/
def MeanChainCertified : Prop :=
  -- meanscalar.py:128, `assert En<E and Mn<M` (E,M = .019, 1.85, `:120`)
  ((meanMap 0.0051 0.00534 meanRho0 meanRw0 meanOc0 (meanTrialGrad meanNMean) 0.019 1.85).1 < 0.019 ∧
    (meanMap 0.0051 0.00534 meanRho0 meanRw0 meanOc0 (meanTrialGrad meanNMean) 0.019 1.85).2 < 1.85) ∧
  -- meanscalar.py:145
  ((meanMap 0.0051 0.00534 meanRho0 meanRw0 meanOc0 (meanTrialGrad meanNMean) 0.019 1.85).1 < 0.018439913 ∧
    (meanMap 0.0051 0.00534 meanRho0 meanRw0 meanOc0 (meanTrialGrad meanNMean) 0.019 1.85).2 < 1.827681) ∧
  -- meanscalar.py:143
  (meanRho0 < 0.003290 ∧ meanRw0 < 0.19373 ∧ meanOc0 < 0.10585 ∧ meanTrialGrad meanNMean < 0.14381) ∧
  -- meanscalar.py:140–141, both calls
  (meanMMean < 0.04793 ∧ phaseReal.fourth < 0.000265 ∧ phaseImag.fourth < 0.000265 ∧
    phaseReal.dual < 2.527e-6 ∧ phaseImag.dual < 5.174e-5) ∧
  -- meanscalar.py:133–137 `bound`, asserted at :144 and :146 (limits 1.2e-7, 1.36e-6 from
  -- mean-gate.py:75–76); transport 2.969e-8 (real) and 1.251e-7 (imag), :133
  (signedPrice phaseReal meanNMean meanMMean 2.969e-8 3.1e-16 1.74215e-6 < 1.19703e-7 ∧
    signedPrice phaseReal meanNMean meanMMean 2.969e-8 3.1e-16 1.74215e-6 < 1.2e-7 ∧
    signedPrice phaseImag meanNMean meanMMean 1.251e-7 1.21e-15 (-6.2822e-6) < 1.354697e-6 ∧
    signedPrice phaseImag meanNMean meanMMean 1.251e-7 1.21e-15 (-6.2822e-6) < 1.36e-6) ∧
  -- incscalar.py:88 `A<amax` and :92 `G0test<3.19474e-7`, on the verified rows
  (incRoot ((incA1 (incS1 meanP2) (incS2 meanP4))^2 + (incA2 (incS1 meanP2) (incS2 meanP4))^2) < 2.5e-7 ∧
    incS2 meanP4 * incRoot 2/2 + 23.49*incRoot (0.052^2+0.00016^2)*2.5e-7 < 3.19474e-7) ∧
  -- incscalar.py:142 `x<E and y<M` (E,M = .00259, .44, :139) and :144–145
  ((meanMap 0 0 meanRho1 0 meanOc1 0 0.00259 0.44).1 < 0.00259 ∧
    (meanMap 0 0 meanRho1 0 meanOc1 0 0.00259 0.44).2 < 0.44 ∧
    meanRho1 < 0.00029624 ∧ meanOc1 < 0.04231 ∧
    (meanMap 0 0 meanRho1 0 meanOc1 0 0.00259 0.44).1 < 0.002500 ∧
    (meanMap 0 0 meanRho1 0 meanOc1 0 0.00259 0.44).2 < 0.35432) ∧
  -- incscalar.py:172 and :176 (`price` with E = .0026, M = .44 from `box`, :139,147)
  (changedPrice phaseReal 2.527e-6 3e-8 < 0.04125 ∧ changedPrice phaseImag 5.174e-5 1.26e-7 < 0.20818 ∧
    changedPrice phaseReal 2.527e-6 3e-8 < 0.042 ∧ changedPrice phaseImag 5.174e-5 1.26e-7 < 0.21) ∧
  -- oscillation/tools/tight.py:127 and :129
  (meanTrialRate meanMp meanMz + meanInnerRate*0.019 + meanOuterRate*0.35*1.85 < 0.000000416094 ∧
    1000000*1.006057*meanInnerRate < 16.40676 ∧
    1000000*1.006057*meanOuterRate < 0.00627786 ∧ meanPlaneRate < 0.00820960)

/-! ### Comparisons proved in Lean

A rounded root is evaluated by exhibiting its integer square root `s` and checking
`s^2 ≤ x*10^k < (s+1)^2` by `norm_num`; the integers were computed with Python's `isqrt`
and are checked here, not trusted. This proves the tail test of `tight.py:127,129` and the
two incident tests of `incscalar.py:88,92` outright. -/

theorem incRoot_of {x : ℝ} (s : ℕ) (h1 : (s:ℝ)^2 ≤ x*10^72) (h2 : x*10^72 < ((s:ℝ)+1)^2) :
    incRoot x = (1+s)/10^36 := by
  have h0 : 0 ≤ x*10^72 := le_trans (by positivity) h1
  have hf1 : s*s ≤ ⌊x*10^72⌋₊ := Nat.le_floor (by push_cast; nlinarith)
  have hf2 : ⌊x*10^72⌋₊ < (s+1)*(s+1) := (Nat.floor_lt h0).2 (by push_cast; nlinarith)
  have : Nat.sqrt ⌊x*10^72⌋₊ = s := (Nat.eq_sqrt.2 ⟨hf1, hf2⟩).symm
  unfold incRoot
  rw [this]

theorem incRoot_two : incRoot 2 = (1+1414213562373095048801688724209698078)/10^36 :=
  incRoot_of _ (by norm_num) (by norm_num)

theorem incD4_eq : incD4 = 0.00003467*((1+1231674976309252919289303485891702190)/10^36) := by
  unfold incD4
  rw [incRoot_of (x := 1 / (12.56 * 0.186^2)) 1517023247266398739982802984173713722 (by norm_num) (by norm_num)]
  rw [incRoot_of 1231674976309252919289303485891702190 (by norm_num) (by norm_num)]
  norm_num

theorem meanP2_eq : meanP2 = (1+48683352481615892589856985452391)/10^36 :=
  incRoot_of _ (by norm_num) (by norm_num)

theorem meanP4_eq : meanP4 = (1+6765943282520179822695953169539)/10^36 := by
  unfold meanP4
  rw [incRoot_of (x := (6.765802570495e-06)^4 + (6.461609060665e-07)^4) 45777988502279945877873857 (by norm_num) (by norm_num)]
  rw [incRoot_of 6765943282520179822695953169539 (by norm_num) (by norm_num)]
  norm_num

theorem incVW_eq : incRoot (0.052^2+0.00016^2) = (1+52000246153263543950448677644225822)/10^36 :=
  incRoot_of _ (by norm_num) (by norm_num)

theorem inc_verified :
    incRoot ((incA1 (incS1 meanP2) (incS2 meanP4))^2 + (incA2 (incS1 meanP2) (incS2 meanP4))^2) < 2.5e-7 ∧
    incS2 meanP4 * incRoot 2/2 + 23.49*incRoot (0.052^2+0.00016^2)*2.5e-7 < 3.19474e-7 := by
  constructor
  · rw [incRoot_of 241649760766240308939832686502 ?_ ?_]
    · norm_num
    all_goals
      unfold incA2
      unfold incA1 incS1 incS2 incK incU incT
      rw [incRoot_two, incD4_eq, meanP2_eq, meanP4_eq]
      norm_num
  · unfold incS2
    rw [incRoot_two, incD4_eq, meanP4_eq, incVW_eq]
    norm_num

theorem meanRound_of {x : ℝ} (s : ℕ) (h1 : (s:ℝ)^2 ≤ x*10^60) (h2 : x*10^60 < ((s:ℝ)+1)^2) :
    meanRound x = (1+s)/10^30 := by
  have h0 : 0 ≤ x*10^60 := le_trans (by positivity) h1
  have hf1 : s*s ≤ ⌊x*10^60⌋₊ := Nat.le_floor (by push_cast; nlinarith)
  have hf2 : ⌊x*10^60⌋₊ < (s+1)*(s+1) := (Nat.floor_lt h0).2 (by push_cast; nlinarith)
  have : Nat.sqrt ⌊x*10^60⌋₊ = s := (Nat.eq_sqrt.2 ⟨hf1, hf2⟩).symm
  unfold meanRound
  rw [this]

theorem meanC_eq : meanC = (1+1231674976309252919289303485891)/10^30 := by
  unfold meanC
  rw [meanRound_of (x := 1 / (12.56 * 0.186^2)) 1517023247266398739982802984173 (by norm_num) (by norm_num)]
  rw [meanRound_of 1231674976309252919289303485891 (by norm_num) (by norm_num)]
  norm_num


theorem meanZ_eq : meanZ = 8*0.00003157*((1+395284707521047416499861693054)/10^30) := by
  unfold meanZ
  rw [meanRound_of 395284707521047416499861693054 (by norm_num) (by norm_num)]
  norm_num

theorem meanP_eq : meanP = (1+11927290598826800095958376)/10^30 := by
  unfold meanP
  rw [meanRound_of (x := 1/(0.003*0.004)) 288675134594812882254574390250978 (by norm_num) (by norm_num)]
  rw [meanRound_of 11927290598826800095958376 (by norm_num) (by norm_num)]
  norm_num

theorem meanMz_eq : meanMz = (1+1390136001165429158692811395)/10^30 := by
  unfold meanMz
  rw [meanRound_of 1390136001165429158692811395 (by norm_num) (by norm_num)]
  norm_num

theorem mean_chain_tail :
    meanTrialRate meanMp meanMz + meanInnerRate*0.019 + meanOuterRate*0.35*1.85 < 0.000000416094 ∧
      1000000*1.006057*meanInnerRate < 16.40676 ∧
      1000000*1.006057*meanOuterRate < 0.00627786 ∧ meanPlaneRate < 0.00820960 := by
  unfold meanTrialRate meanMp meanInnerRate meanOuterRate meanPlaneRate meanH meanE
  rw [meanC_eq, meanZ_eq, meanP_eq, meanMz_eq]
  norm_num

/-! ### The premises of `cylinder_wake` on the witnesses -/

/-- hSigned, hPrices, hFixed, hChanged and hTail of `cylinder_wake` (Main.lean:153–177 in the working tree of 18 Dec) with
ρ₀ rw₀ oc₀ nMean mMean ρ₁ oc₁ rPhase iPhase mp mz replaced by the witnesses, and the incident
premises hIncA, hIncG with `incP2 incP4` replaced by the verified rows.
hSigned is the program's comparison: its transport constants are 2.969e-8 and 1.251e-7
(meanscalar.py:133); Main.lean has 3e-8 and 1.26e-7, which the asserted comparisons do not give
(the imaginary total at 1.26e-7 exceeds the program's cap 1.354697e-6); `mean_premises` proves
Main's version by evaluation instead. The incident and tail parts do not use `h`. -/
theorem mean_chain (h : MeanChainCertified) :
    (signedPrice phaseReal meanNMean meanMMean 2.969e-8 3.1e-16 1.74215e-6 < 1.2e-7 ∧
      signedPrice phaseImag meanNMean meanMMean 1.251e-7 1.21e-15 (-6.2822e-6) < 1.36e-6) ∧
    (changedPrice phaseReal 2.527e-6 3e-8 < 0.042 ∧
      changedPrice phaseImag 5.174e-5 1.26e-7 < 0.21) ∧
    ((meanMap 0.0051 0.00534 meanRho0 meanRw0 meanOc0 (meanTrialGrad meanNMean) 0.019 1.85).1 < 0.019 ∧
      (meanMap 0.0051 0.00534 meanRho0 meanRw0 meanOc0 (meanTrialGrad meanNMean) 0.019 1.85).2 < 1.85) ∧
    (incRoot ((incA1 (incS1 meanP2) (incS2 meanP4))^2 +
      (incA2 (incS1 meanP2) (incS2 meanP4))^2) < 2.5e-7) ∧
    (incS2 meanP4 * incRoot 2/2 + 23.49*incRoot (0.052^2+0.00016^2)*2.5e-7 < 3.2e-7) ∧
    ((meanMap 0 0 meanRho1 0 meanOc1 0 0.00259 0.44).1 < 0.00259 ∧
      (meanMap 0 0 meanRho1 0 meanOc1 0 0.00259 0.44).2 < 0.44) ∧
    (meanTrialRate meanMp meanMz + meanInnerRate*0.019 + meanOuterRate*0.35*1.85 < 0.000000416094 ∧
      1000000*1.006057*meanInnerRate < 16.40676 ∧
      1000000*1.006057*meanOuterRate < 0.00627786 ∧ meanPlaneRate < 0.00820960) := by
  obtain ⟨hF, -, -, -, ⟨-, hS, -, hS'⟩, -, ⟨hC, hC', -⟩, ⟨-, -, hP, hP'⟩, -⟩ := h
  obtain ⟨hA, hG⟩ := inc_verified
  exact ⟨⟨hS, hS'⟩, ⟨hP, hP'⟩, hF, hA, hG.trans (by norm_num), ⟨hC, hC'⟩, mean_chain_tail⟩

/-! ### The current incident premises from the verified rows

`CylinderIncident.lean:21–22` fixes `incP2 incP4` at the old `minc` rows. Every old entry is
below the verified one, and the tests are monotone, so the program's comparisons on the verified
rows, proved in `inc_verified`, give hIncA and hIncG of `cylinder_wake` as stated. -/

theorem incRoot_nonneg' (x : ℝ) : 0 ≤ incRoot x := by unfold incRoot; positivity

theorem incP2_le : incP2 ≤ meanP2 := incRoot_mono (by norm_num)

theorem incP4_le : incP4 ≤ meanP4 := incRoot_mono (incRoot_mono (by norm_num))

theorem incS1_mono {p q : ℝ} (h : p ≤ q) : incS1 p ≤ incS1 q := by
  have := incRoot_nonneg' 2
  unfold incS1
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem incS2_mono {p q : ℝ} (h : p ≤ q) : incS2 p ≤ incS2 q := by
  have := incRoot_nonneg' 2
  have hd : 0 ≤ incD4 := by unfold incD4; have := incRoot_nonneg' (incRoot (1 / (12.56 * 0.186^2))); positivity
  unfold incS2
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

theorem incA_mono {R₁ R₂ S₁ S₂ : ℝ} (h₀ : 0 ≤ R₁) (h₀' : 0 ≤ R₂) (h₁ : R₁ ≤ S₁) (h₂ : R₂ ≤ S₂) :
    0 ≤ incA1 R₁ R₂ ∧ incA1 R₁ R₂ ≤ incA1 S₁ S₂ ∧ 0 ≤ incA2 R₁ R₂ ∧ incA2 R₁ R₂ ≤ incA2 S₁ S₂ := by
  have hT : 0 < 1 - incT := by norm_num [incT]
  have hT' : 0 ≤ incT := by norm_num [incT]
  have hK : 0 < 1 - incK := by norm_num [incK, incT, incU]
  have hU : 0 ≤ incU := by norm_num [incU]
  have a0 : 0 ≤ incA1 R₁ R₂ := by unfold incA1; positivity
  have a1 : incA1 R₁ R₂ ≤ incA1 S₁ S₂ := by
    unfold incA1
    gcongr
  refine ⟨a0, a1, by unfold incA2; positivity, ?_⟩
  unfold incA2
  gcongr

/-- Main's hIncA and hIncG: `incP2`, `incP4` are now the verified rows (`meanP2`, `meanP4`). -/
theorem inc_current :
    incRoot ((incA1 (incS1 incP2) (incS2 incP4))^2 +
      (incA2 (incS1 incP2) (incS2 incP4))^2) < 2.5e-7 ∧
    incS2 incP4 * incRoot 2/2 + 23.49*incRoot (0.052^2+0.00016^2)*2.5e-7 < 3.2e-7 :=
  ⟨inc_verified.1, inc_verified.2.trans (by norm_num)⟩

/-! ### Every comparison evaluated in Lean

With the `norm_num` extensions for `Nat.floor` and `Nat.sqrt`, `norm_num [incRoot]` evaluates each
rounded root exactly. The table entries are read by `simp` from the literals above. So every
comparison of `MeanChainCertified` is a Lean theorem, and so are the premises of `cylinder_wake`
as Main.lean states them, transport constants 3e-8, 1.26e-7 and old incident rows included. -/

theorem rowMax_eq {n : ℕ} [NeZero n] (f : Fin n → ℝ) (j : Fin n) (h : ∀ i, f i ≤ f j) :
    rowMax f = f j :=
  le_antisymm (Finset.sup'_le _ _ fun i _ => h i) (Finset.le_sup' f (Finset.mem_univ j))

/-- The five `largest` of `incscalar.py:99,100,109,124` on the real incident rows. -/
theorem changed_max :
    rowMax (fun j : Fin 8 => incRealRows (row8 j) 2) = incRealRows 4 2 ∧
    rowMax (fun j : Fin 9 => incRealRows (row9 j) 9) = incRealRows 0 9 ∧
    rowMax (fun j : Fin 8 => incRealRows (row8 j) 4) = incRealRows 4 4 ∧
    rowMax (fun j : Fin 8 => incRealRows (row8 j) 5) = incRealRows 5 5 ∧
    rowMax (fun i : Fin 8 => incRealRows (row8 i) 9 * (meanR i.succ + 0.00001) * meanY i) =
      incRealRows 7 9 * (1280 + 0.00001) * 8.16 := by
  refine ⟨rowMax_eq _ 4 ?_, rowMax_eq _ 0 ?_, rowMax_eq _ 4 ?_, rowMax_eq _ 5 ?_, ?_⟩
  all_goals try (intro i; fin_cases i <;> simp [incRealRows, row8, row9] <;> norm_num)
  rw [rowMax_eq _ 7 (by intro i; fin_cases i <;> simp [incRealRows, row8, meanR, meanY] <;> norm_num)]
  simp [incRealRows, row8, meanR, meanY]

/-- `incscalar.py:144–145` (whence `:142`). -/
theorem changed_tests : meanRho1 < 0.00029624 ∧ meanOc1 < 0.04231 ∧
    (meanMap 0 0 meanRho1 0 meanOc1 0 0.00259 0.44).1 < 0.002500 ∧
    (meanMap 0 0 meanRho1 0 meanOc1 0 0.00259 0.44).2 < 0.35432 := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := changed_max
  simp only [meanRho1, meanOc1, m1, m2, m3, m4, m5]
  simp [incRealRows, incD, incD4]
  norm_num [meanMap, incRoot]

/-- `incscalar.py:172` for the real phase. -/
theorem price_real : changedPrice phaseReal 2.527e-6 3e-8 < 0.04125 := by
  unfold changedPrice PhasePrices.fixed PhasePrices.incident changedRate
  simp [phaseReal, meanPhase, incRealRows, Fin.sum_univ_succ, incD, incD4]
  norm_num [incRoot]

/-- `incscalar.py:172` for the imaginary phase. -/
theorem price_imag : changedPrice phaseImag 5.174e-5 1.26e-7 < 0.20818 := by
  unfold changedPrice PhasePrices.fixed PhasePrices.incident changedRate
  simp [phaseImag, meanPhase, incImagRows, Fin.sum_univ_succ, incD, incD4]
  norm_num [incRoot]

/-- `meanscalar.py:145`. -/
theorem ring_fixed :
    (meanMap 0.0051 0.00534 meanRho0 meanRw0 meanOc0 (meanTrialGrad meanNMean) 0.019 1.85).1 < 0.018439913 ∧
    (meanMap 0.0051 0.00534 meanRho0 meanRw0 meanOc0 (meanTrialGrad meanNMean) 0.019 1.85).2 < 1.827681 := by
  simp only [meanMap, meanRho0, meanRw0, meanOc0, meanCollarTerm, meanTrialGrad, meanNMean, meanNorm,
    meanCollar, meanB, meanLoad, meanMid, meanErr, Fin.sum_univ_succ]
  simp [meanPrimalRaw, meanR, meanY]
  norm_num [incRoot]

/-- `meanscalar.py:143`. -/
theorem ring_bounds :
    meanRho0 < 0.003290 ∧ meanRw0 < 0.19373 ∧ meanOc0 < 0.10585 ∧ meanTrialGrad meanNMean < 0.14381 := by
  simp only [meanRho0, meanRw0, meanOc0, meanCollarTerm, meanTrialGrad, meanNMean, meanNorm,
    meanCollar, meanB, meanLoad, meanMid, meanErr, Fin.sum_univ_succ]
  simp [meanPrimalRaw, meanR, meanY]
  norm_num [incRoot]

/-- `meanscalar.py:140–141`, both calls. -/
theorem ring_aux : meanMMean < 0.04793 ∧ phaseReal.fourth < 0.000265 ∧ phaseImag.fourth < 0.000265 ∧
    phaseReal.dual < 2.527e-6 ∧ phaseImag.dual < 5.174e-5 := by
  simp only [meanMMean, phaseReal, phaseImag, meanPhase, meanDual, meanNorm, meanCollar, meanB, meanLoad,
    meanMid, meanErr, Fin.sum_univ_succ]
  simp [meanPrimalRaw, meanRealRaw, meanImagRaw]
  norm_num [incRoot]

/-- Raising the transport constant raises `signedPrice` by the difference times 1.8633. -/
theorem signedPrice_tr {p : PhasePrices} {n m tr tr' e c : ℝ} (h : tr ≤ tr') :
    signedPrice p n m tr e c ≤ signedPrice p n m tr' e c := by
  unfold signedPrice
  linarith

/-- The real ring total with Main's transport constant 3e-8 is below even the program's cap
1.19703e-7 of `meanscalar.py:144`. -/
theorem signed_real : signedPrice phaseReal meanNMean meanMMean 3e-8 3.1e-16 1.74215e-6 < 1.19703e-7 := by
  simp only [signedPrice, signedRate, meanNMean, meanMMean, meanNorm, phaseReal, meanPhase, meanDual,
    meanCollar, meanB, meanLoad, meanMid, meanErr, Fin.sum_univ_succ]
  simp [meanPrimalRaw, meanRealRaw]
  norm_num [incRoot]

/-- The imaginary ring total with the program's transport constant 1.251e-7, `meanscalar.py:144`. -/
theorem signed_imag :
    signedPrice phaseImag meanNMean meanMMean 1.251e-7 1.21e-15 (-6.2822e-6) < 1.354697e-6 := by
  simp only [signedPrice, signedRate, meanNMean, meanMMean, meanNorm, phaseImag, meanPhase, meanDual,
    meanCollar, meanB, meanLoad, meanMid, meanErr, Fin.sum_univ_succ]
  simp [meanPrimalRaw, meanImagRaw]
  norm_num [incRoot]

/-- The imaginary ring total with Main's transport constant 1.26e-7 (1.354697036e-6, above the
program's cap 1.354697e-6 but below the limit 1.36e-6). -/
theorem signed_imag_main :
    signedPrice phaseImag meanNMean meanMMean 1.26e-7 1.21e-15 (-6.2822e-6) < 1.36e-6 := by
  simp only [signedPrice, signedRate, meanNMean, meanMMean, meanNorm, phaseImag, meanPhase, meanDual,
    meanCollar, meanB, meanLoad, meanMid, meanErr, Fin.sum_univ_succ]
  simp [meanPrimalRaw, meanImagRaw]
  norm_num [incRoot]

/-- The certified comparisons hold: each is proved above in Lean. -/
theorem mean_chain_certified : MeanChainCertified := by
  obtain ⟨f1, f2⟩ := ring_fixed
  obtain ⟨c1, c2, c3, c4⟩ := changed_tests
  have sr := (signedPrice_tr (p := phaseReal) (n := meanNMean) (m := meanMMean)
    (e := 3.1e-16) (c := 1.74215e-6) (show (2.969e-8 : ℝ) ≤ 3e-8 by norm_num)).trans_lt signed_real
  refine ⟨⟨f1.trans (by norm_num), f2.trans (by norm_num)⟩, ⟨f1, f2⟩, ring_bounds, ring_aux,
    ⟨sr, sr.trans (by norm_num), signed_imag, signed_imag.trans (by norm_num)⟩, inc_verified,
    ⟨c3.trans (by norm_num), c4.trans (by norm_num), c1, c2, c3, c4⟩,
    ⟨price_real, price_imag, price_real.trans (by norm_num), price_imag.trans (by norm_num)⟩, mean_chain_tail⟩

/-- hSigned, hPrices, hFixed, hIncA, hIncG, hChanged and hTail of `cylinder_wake` exactly as
Main.lean states them (transport constants 3e-8 and 1.26e-7, `incP2 incP4` of
CylinderIncident.lean:21–22), with ρ₀ rw₀ oc₀ nMean mMean ρ₁ oc₁ rPhase iPhase mp mz replaced by
the witnesses. No hypothesis. -/
theorem mean_premises :
    (signedPrice phaseReal meanNMean meanMMean 3e-8 3.1e-16 1.74215e-6 < 1.2e-7 ∧
      signedPrice phaseImag meanNMean meanMMean 1.26e-7 1.21e-15 (-6.2822e-6) < 1.36e-6) ∧
    (changedPrice phaseReal 2.527e-6 3e-8 < 0.042 ∧
      changedPrice phaseImag 5.174e-5 1.26e-7 < 0.21) ∧
    ((meanMap 0.0051 0.00534 meanRho0 meanRw0 meanOc0 (meanTrialGrad meanNMean) 0.019 1.85).1 < 0.019 ∧
      (meanMap 0.0051 0.00534 meanRho0 meanRw0 meanOc0 (meanTrialGrad meanNMean) 0.019 1.85).2 < 1.85) ∧
    (incRoot ((incA1 (incS1 incP2) (incS2 incP4))^2 +
      (incA2 (incS1 incP2) (incS2 incP4))^2) < 2.5e-7) ∧
    (incS2 incP4 * incRoot 2/2 + 23.49*incRoot (0.052^2+0.00016^2)*2.5e-7 < 3.2e-7) ∧
    ((meanMap 0 0 meanRho1 0 meanOc1 0 0.00259 0.44).1 < 0.00259 ∧
      (meanMap 0 0 meanRho1 0 meanOc1 0 0.00259 0.44).2 < 0.44) ∧
    (meanTrialRate meanMp meanMz + meanInnerRate*0.019 + meanOuterRate*0.35*1.85 < 0.000000416094 ∧
      1000000*1.006057*meanInnerRate < 16.40676 ∧
      1000000*1.006057*meanOuterRate < 0.00627786 ∧ meanPlaneRate < 0.00820960) := by
  obtain ⟨-, hP, hF, -, -, hC, hT⟩ := mean_chain mean_chain_certified
  exact ⟨⟨signed_real.trans (by norm_num), signed_imag_main⟩, hP, hF, inc_current.1,
    inc_current.2, hC, hT⟩

#print axioms mean_chain
#print axioms inc_current
#print axioms inc_verified
#print axioms mean_chain_tail
#print axioms mean_chain_certified
#print axioms mean_premises


end

end Karman.Wake

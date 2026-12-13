import Cert97
import Fourier97
open R93 R95 R96
noncomputable section
namespace R97

theorem mass97 : Mass := oldMass (by linarith only [cert4])

theorem low97 (e : PathBound high 408) :
    Low (high+408+22) high 408 (route (high+408)) (actual high 408) :=
  low _ _ depths.1 rfl mass97 e

theorem boost97 (e : PathBound high 408) :
    Guarantee (high+408+22) high 408 (route (high+408)) :=
  boosted _ _ depths.1 rfl (by linarith only [cert7]) e

theorem done97 (e : PathBound high 408) : Goal high 408 := onlyLow (low97 e)
#print axioms mass97
#print axioms low97
#print axioms boost97
#print axioms done97

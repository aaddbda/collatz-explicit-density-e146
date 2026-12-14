module
public import Offers123
@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay.Optimized
open Gauss
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
def profile127 : ℕ := 0x883580e1065ea787d
def offer127 : ℕ := 0x10310046c5c518d2351dab87f400c418066b28d18d2352d60c918014520466b28d18d2352d14ea04016518866b28d18d2352cca0af2018618c66b28d18d2352c92abd44
def chart127 : Chart :=
  { data := unpackData 1 profile127 15325 packedLower packedUpper,
    turns := 0, base := 0, seed := 90 }
theorem normal127 : NormalBounds chart127.data :=
  fun _ h => Gauss.Mesh.normal_table h

theorem geometry127 (i : ℕ) (hi : i < chart127.data.profiles) :
    Geometry (chart127.data.profile i) := by
  have h : i < 1 := hi
  have e : i = 0 := by omega
  subst i
  exact Cover.test_sound (w:=profile127) (t:=offer127) (by decide +kernel)

theorem allocated127 : AllocationData chart127.data := by
  apply Prepared.allocations
  apply prepared_of_schedules Pair.pair_interval geometry127
  intro a ha x y e hx he u hu
  have h := (geometry127 a ha).regular
  exact ⟨low_shape h x y e hx he hu, fun j hj => high_shape h x y e j hx he hj hu⟩

theorem law127 (G : Finset ℕ) {q : ℕ} (hq : 600 ≤ q) : Laws chart127 G q := by
  apply LocalLaws.laws _ _ hq
  exact allocated127.localLaws normal127 (fun a _ => unpack_mass 1 profile127 15325
    packedLower packedUpper a)

#print axioms geometry127
#print axioms law127
end CollatzLocal.Narrow.LiftReplay.Optimized
end

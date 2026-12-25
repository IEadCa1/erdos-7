module

public import Odd45.Joint.Final
public import Odd45.Core.Transfer
public import Odd45.Core.Adjoint
public import Odd45.Unlimited.Forced
public import Odd45.Wide.Capped
public import Odd45.Wide.FirstPrimes

@[expose] public section

/- The arithmetic theorems have the actual integer covering
   formulation. The last statements check reusable comparison lemmas. -/
#check Odd45.omega_ge_40
#check Odd45.omega_ge_52
#check Odd45.omega_ge_62
#check Odd45.three_mem
#check Odd45.fortyfive_dvd
#check Odd45.capped_profile
#check Odd45.primes_through_19
#print axioms Odd45.omega_ge_40
#print axioms Odd45.omega_ge_52
#print axioms Odd45.omega_ge_62
#print axioms Odd45.three_mem
#print axioms Odd45.fortyfive_dvd
#print axioms Odd45.capped_profile
#print axioms Odd45.primes_through_19
#print axioms Odd45.price_bound
#print axioms Odd45.compare
#print axioms Odd45.Stage.stage_dcx
#print axioms Odd45.rebate
#print axioms Odd45.transfer_bound
#check Odd45.Forward.forward_stage
#print axioms Odd45.Forward.clipped_increment
#print axioms Odd45.Forward.adjoint_step
#print axioms Odd45.Forward.forward_stage

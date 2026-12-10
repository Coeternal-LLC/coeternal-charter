import Charter.Signing
namespace Charter.Signing.Checks
open Legislation Charter Charter.Signing

/- Clause 11.3 and the signing certificates. The records are fictional; real
certificates come from record-op sign-source, built from the company record. -/
def key := "ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIPmBGo32iulZOezRgtmqFFne+kJYyORNEB/MKjixoBU0"
def receipts (designated : Bool) : List (Entry Q Unit) := [
  receipt 100 (.designation "rachel" .foundingMember) designated "designation schedule",
  receipt 100 (.operatorKey "rachel" key .registered) true "registry",
  receipt 100 (.instrument (.agreement .holding .current) .executedText) true "holding agreement",
  receipt 100 (.instrument (.agreement .operating .current) .executedText) true "operating agreement",
  receipt 100 (.instrument .agentCompanyAgreement .executedText) true "administrative agent agreement"]

theorem holdingCertificate : Established (records (receipts true)) (viewAt 200)
    (signingAuthority .holding 0 "rachel" key) := by unfold Established; decide +kernel
theorem operatingCertificate : Established (records (receipts true)) (viewAt 200)
    (signingAuthority .operating 0 "rachel" key) := by unfold Established; decide +kernel
theorem agentCertificate : Established (records (receipts true)) (viewAt 200)
    (signingAuthority .agentCompany 0 "rachel" key) := by unfold Established; decide +kernel

-- Another key, or an operator the schedule does not name, gets no certificate.
example : ¬ Established (records (receipts true)) (viewAt 200) (signingAuthority .holding 0 "rachel" "ssh-ed25519 OTHER") := by
  unfold Established; decide +kernel
example : ¬ Established (records (receipts false)) (viewAt 200) (signingAuthority .holding 0 "rachel" key) := by
  unfold Established; decide +kernel
-- Without the Holding Company's agreement, nothing binds the Operating Company either.
example : ¬ Established (records ((receipts true).filter (·.question != Q.instrument (.agreement .holding .current) .executedText)))
    (viewAt 200) (signingAuthority .operating 0 "rachel" key) := by
  unfold Established; decide +kernel

end Charter.Signing.Checks

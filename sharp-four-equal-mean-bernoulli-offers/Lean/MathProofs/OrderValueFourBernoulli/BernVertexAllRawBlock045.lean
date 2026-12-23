import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r011001100 : BernAllVtxCert := (.splitP (.splitQ (.vertex 376697855) (.splitZ (.vertex 309588991) (.vertex 443806719))) (.splitQ (.splitZ (.vertex 343143423) (.vertex 477361151)) (.vertex 410252287)))
theorem AllVertexPart_r011001100 : eq4AllCover ⟨⟨0,35184372088832⟩,⟨211106232532992,281474976710656⟩,⟨211106232532992,281474976710656⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001100 _ (by decide +kernel)
#print axioms AllVertexPart_r011001100
private def cert_AllVertexPart_r011001101 : BernAllVtxCert := (.splitP (.splitQ (.vertex 376697855) (.splitZ (.vertex 309588991) (.vertex 443806719))) (.splitQ (.splitZ (.vertex 343143423) (.vertex 477361151)) (.vertex 410252287)))
theorem AllVertexPart_r011001101 : eq4AllCover ⟨⟨35184372088832,70368744177664⟩,⟨211106232532992,281474976710656⟩,⟨211106232532992,281474976710656⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001101 _ (by decide +kernel)
#print axioms AllVertexPart_r011001101
end FourBernoulliIntervals

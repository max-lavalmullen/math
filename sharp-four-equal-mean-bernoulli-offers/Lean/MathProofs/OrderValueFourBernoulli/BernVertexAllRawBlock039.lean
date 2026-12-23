import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r0110010001100101 : BernAllVtxCert := (.splitE (.splitP (.vertex 343145471) .sym) (.splitP (.splitQ (.vertex 351534079) (.vertex 343143423)) .sym))
theorem AllVertexPart_r0110010001100101 : eq4AllCover ⟨⟨0,17592186044416⟩,⟨263882790666240,281474976710656⟩,⟨175921860444160,193514046488576⟩,⟨17592186044416,35184372088832⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110010001100101 _ (by decide +kernel)
#print axioms AllVertexPart_r0110010001100101
private def cert_AllVertexPart_r011001000110011 : BernAllVtxCert := (.vertex 343143423)
theorem AllVertexPart_r011001000110011 : eq4AllCover ⟨⟨0,17592186044416⟩,⟨263882790666240,281474976710656⟩,⟨193514046488576,211106232532992⟩,⟨0,35184372088832⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001000110011 _ (by decide +kernel)
#print axioms AllVertexPart_r011001000110011
private def cert_AllVertexPart_r011001000110100 : BernAllVtxCert := (.splitZ (.splitE (.splitP (.splitQ (.vertex 351534079) (.vertex 351532031)) (.splitQ (.vertex 351534079) (.vertex 351532031))) (.splitP (.splitQ (.vertex 351534079) (.vertex 351532031)) (.vertex 351534079))) (.vertex 351534079))
theorem AllVertexPart_r011001000110100 : eq4AllCover ⟨⟨17592186044416,35184372088832⟩,⟨246290604621824,263882790666240⟩,⟨175921860444160,193514046488576⟩,⟨0,35184372088832⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001000110100 _ (by decide +kernel)
#print axioms AllVertexPart_r011001000110100
private def cert_AllVertexPart_r011001000110101 : BernAllVtxCert := (.vertex 343143423)
theorem AllVertexPart_r011001000110101 : eq4AllCover ⟨⟨17592186044416,35184372088832⟩,⟨246290604621824,263882790666240⟩,⟨193514046488576,211106232532992⟩,⟨0,35184372088832⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001000110101 _ (by decide +kernel)
#print axioms AllVertexPart_r011001000110101
end FourBernoulliIntervals
